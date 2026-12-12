import LanternReference.HasEth1WithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternReference.HasExecutionWithdrawalCredential
import LanternReference.GetMaxEffectiveBalance
import LanternReference.IsPartiallyWithdrawableValidator
import LanternModels.X86_64.lantern_has_eth1_withdrawal_credentialImage
import LanternModels.X86_64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.X86_64.lantern_has_compounding_withdrawal_credentialImage
import LanternModels.X86_64.lantern_has_execution_withdrawal_credentialImage
import LanternModels.X86_64.lantern_get_max_effective_balanceImage
import LanternModels.X86_64.lantern_is_partially_withdrawable_validatorImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_has_eth1_withdrawal_credential.Equal
import LanternProofs.X86_64.lantern_get_max_effective_balance.Equal
import LanternProofs.X86_64.lantern_has_execution_withdrawal_credential.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_is_partially_withdrawable_validator` (`<fork>.o`, capella..gloas × 2 presets).

Covers both built-code images:
- `bytes0` (98B, capella..deneb): calls `lantern_has_eth1_withdrawal_credential` and uses `MAX_EFFECTIVE_BALANCE`.
- `bytes1` (93B, electra..gloas): calls `lantern_get_max_effective_balance` and `lantern_has_execution_withdrawal_credential`.
-/
namespace Lantern.Proofs.X86_64.lantern_is_partially_withdrawable_validator

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_partially_withdrawable_validator
open Lantern.Reference
open Lantern.Reference.IsPartiallyWithdrawableValidator
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IsPartiallyWithdrawableValidator.spec

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 71

/-! ### Decoded Instructions & Linked Images -/

private abbrev i_sub56 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 56#64), 4⟩
private abbrev i_st_rdi0 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdi false), 4⟩
private abbrev i_st_rsi8 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.reg .rsi false), 5⟩
private abbrev i_st_rdx16 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 16#64 }) (.reg .rdx false), 5⟩
private abbrev i_mov_max : Instr := ⟨.mov .q (.reg .rax false) (.imm 0x773594000#64), 10⟩
private abbrev i_st_rax24 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 24#64 }) (.reg .rax false), 5⟩
private abbrev i_ld_rdi0 : Instr := ⟨.mov .q (.reg .rdi false) (.mem { base := some .rsp }), 4⟩
private abbrev i_lea_rsi24 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 24#64 }, 5⟩
private abbrev i_lea_rsi32 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 32#64 }, 5⟩
private abbrev i_call (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i_ld_rsi8 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private abbrev i_ld_rax32 : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .rsp, disp := 32#64 }), 5⟩
private abbrev i_ld_rdx24 : Instr := ⟨.mov .q (.reg .rdx false) (.mem { base := some .rsp, disp := 24#64 }), 5⟩
private abbrev i_xor_ecx : Instr := ⟨.bin .xor .d (.reg .rcx false) (.reg .rcx false), 2⟩
private abbrev i_cmp_eff : Instr := ⟨.bin .cmp .q (.mem { base := some .rdi, disp := 0x50#64 }) (.reg .rdx false), 4⟩
private abbrev i_cmovne : Instr := ⟨.cmov .ne .q .rax (.reg .rcx false), 4⟩
private abbrev i_cmp_bal : Instr := ⟨.bin .cmp .q (.mem { base := some .rsi }) (.reg .rdx false), 3⟩
private abbrev i_cmovbe : Instr := ⟨.cmov .be .q .rax (.reg .rcx false), 4⟩
private abbrev i_ld_rdx16 : Instr := ⟨.mov .q (.reg .rdx false) (.mem { base := some .rsp, disp := 16#64 }), 5⟩
private abbrev i_st_out : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax false), 3⟩
private abbrev i_xor_eax : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i_add56 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 56#64), 4⟩
private abbrev i_ret : Instr := ⟨.ret, 1⟩

def instrAt0 (disp1 : Val) : Nat → Option Instr
  | 0x00 => some i_sub56
  | 0x04 => some i_st_rdi0
  | 0x08 => some i_st_rsi8
  | 0x0d => some i_st_rdx16
  | 0x12 => some i_mov_max
  | 0x1c => some i_st_rax24
  | 0x21 => some i_ld_rdi0
  | 0x25 => some i_lea_rsi32
  | 0x2a => some (i_call disp1)
  | 0x2f => some i_ld_rdi0
  | 0x33 => some i_ld_rsi8
  | 0x38 => some i_ld_rax32
  | 0x3d => some i_ld_rdx24
  | 0x42 => some i_xor_ecx
  | 0x44 => some i_cmp_eff
  | 0x48 => some i_cmovne
  | 0x4c => some i_cmp_bal
  | 0x4f => some i_cmovbe
  | 0x53 => some i_ld_rdx16
  | 0x58 => some i_st_out
  | 0x5b => some i_xor_eax
  | 0x5d => some i_add56
  | 0x61 => some i_ret
  | _    => none

def instrAt1 (disp1 disp2 : Val) : Nat → Option Instr
  | 0x00 => some i_sub56
  | 0x04 => some i_st_rdi0
  | 0x08 => some i_st_rsi8
  | 0x0d => some i_st_rdx16
  | 0x12 => some i_lea_rsi24
  | 0x17 => some (i_call disp1)
  | 0x1c => some i_ld_rdi0
  | 0x20 => some i_lea_rsi32
  | 0x25 => some (i_call disp2)
  | 0x2a => some i_ld_rdi0
  | 0x2e => some i_ld_rsi8
  | 0x33 => some i_ld_rax32
  | 0x38 => some i_ld_rdx24
  | 0x3d => some i_xor_ecx
  | 0x3f => some i_cmp_eff
  | 0x43 => some i_cmovne
  | 0x47 => some i_cmp_bal
  | 0x4a => some i_cmovbe
  | 0x4e => some i_ld_rdx16
  | 0x53 => some i_st_out
  | 0x56 => some i_xor_eax
  | 0x58 => some i_add56
  | 0x5c => some i_ret
  | _    => none

def linkedBytes0 (disp1 : Val) : ByteArray :=
  ByteArray.mk #[
    0x48, 0x83, 0xec, 0x38, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0x74, 0x24, 0x08, 0x48, 0x89, 0x54,
    0x24, 0x10, 0x48, 0xb8, 0x00, 0x40, 0x59, 0x73, 0x07, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24,
    0x18, 0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8d, 0x74, 0x24, 0x20, 0xe8] ++
  ByteArray.mk #[
    UInt8.ofNat disp1.toNat, UInt8.ofNat (disp1.toNat >>> 8),
    UInt8.ofNat (disp1.toNat >>> 16), UInt8.ofNat (disp1.toNat >>> 24)] ++
  ByteArray.mk #[
    0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x74, 0x24, 0x08, 0x48, 0x8b, 0x44, 0x24, 0x20, 0x48, 0x8b,
    0x54, 0x24, 0x18, 0x31, 0xc9, 0x48, 0x39, 0x57, 0x50, 0x48, 0x0f, 0x45, 0xc1, 0x48, 0x39, 0x16,
    0x48, 0x0f, 0x46, 0xc1, 0x48, 0x8b, 0x54, 0x24, 0x10, 0x48, 0x89, 0x02, 0x31, 0xc0, 0x48, 0x83,
    0xc4, 0x38, 0xc3]

def linkedBytes1 (disp1 disp2 : Val) : ByteArray :=
  ByteArray.mk #[
    0x48, 0x83, 0xec, 0x38, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0x74, 0x24, 0x08, 0x48, 0x89, 0x54,
    0x24, 0x10, 0x48, 0x8d, 0x74, 0x24, 0x18, 0xe8] ++
  ByteArray.mk #[
    UInt8.ofNat disp1.toNat, UInt8.ofNat (disp1.toNat >>> 8),
    UInt8.ofNat (disp1.toNat >>> 16), UInt8.ofNat (disp1.toNat >>> 24)] ++
  ByteArray.mk #[
    0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8d, 0x74, 0x24, 0x20, 0xe8] ++
  ByteArray.mk #[
    UInt8.ofNat disp2.toNat, UInt8.ofNat (disp2.toNat >>> 8),
    UInt8.ofNat (disp2.toNat >>> 16), UInt8.ofNat (disp2.toNat >>> 24)] ++
  ByteArray.mk #[
    0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x74, 0x24, 0x08, 0x48, 0x8b, 0x44, 0x24, 0x20, 0x48, 0x8b,
    0x54, 0x24, 0x18, 0x31, 0xc9, 0x48, 0x39, 0x57, 0x50, 0x48, 0x0f, 0x45, 0xc1, 0x48, 0x39, 0x16,
    0x48, 0x0f, 0x46, 0xc1, 0x48, 0x8b, 0x54, 0x24, 0x10, 0x48, 0x89, 0x02, 0x31, 0xc0, 0x48, 0x83,
    0xc4, 0x38, 0xc3]

abbrev c1Bytes := Lantern.Models.X86_64.lantern_has_eth1_withdrawal_credential.bytes0
abbrev c1InstrAt := Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.instrAt
abbrev c2Bytes0 := Lantern.Models.X86_64.lantern_has_compounding_withdrawal_credential.bytes0
abbrev c2InstrAt0 := Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.instrAt0
abbrev c2Bytes1 := Lantern.Models.X86_64.lantern_has_compounding_withdrawal_credential.bytes1
abbrev c2LinkedBytes1 := Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.linkedBytes1
abbrev c2InstrAt1 := Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.instrAt1
abbrev c2CombinedFetch := Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch
abbrev c3Bytes := Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
abbrev c3InstrAt := Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt
abbrev gmbBytes := Lantern.Models.X86_64.lantern_get_max_effective_balance.bytes0
abbrev gmbLinkedBytes := Lantern.X86_64.lantern_get_max_effective_balance.linkedBytes
abbrev gmbInstrAt := Lantern.X86_64.lantern_get_max_effective_balance.instrAt
abbrev gmbCombinedFetch := Lantern.X86_64.lantern_get_max_effective_balance.combinedFetch
abbrev execBytes := Lantern.Models.X86_64.lantern_has_execution_withdrawal_credential.bytes0
abbrev execLinkedBytes := Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.linkedBytes
abbrev execInstrAt := Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.instrAt
abbrev execCombinedFetch := Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.combinedFetch

def combinedFetch0 (callerBytes : ByteArray) (callerInstrAt : Nat → Option Instr)
    (callerBase c1Base : Val) (s : Cpu) : Option Instr :=
  match fetchAt callerBytes callerInstrAt callerBase s with
  | some i => some i
  | none => fetchAt c1Bytes c1InstrAt c1Base s

def combinedFetch1 (callerBytes : ByteArray) (callerInstrAt : Nat → Option Instr)
    (callerBase : Val) (gmbFetch execFetch : Cpu → Option Instr) (s : Cpu) : Option Instr :=
  match fetchAt callerBytes callerInstrAt callerBase s with
  | some i => some i
  | none =>
    match gmbFetch s with
    | some i => some i
    | none => execFetch s

def HasImage0 (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  ∃ c1Base : Val,
    let disp1 := c1Base - (e.base + 47#64)
    disp1 = (disp1.setWidth 32).signExtend 64 ∧
    e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential" ∧
    (∀ p, (p - c1Base).toNat < c1Bytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
    (∀ p, code e p → ¬((p - c1Base).toNat < c1Bytes.size)) ∧
    e.fetch = combinedFetch0 (linkedBytes0 disp1) (instrAt0 disp1) e.base c1Base ∧
    e.loaded = (fun mem => bytesLoaded (linkedBytes0 disp1) e.base mem ∧ bytesLoaded c1Bytes c1Base mem)

def HasImage1 (e : Env) : Prop :=
  e.textSize = bytes1.size ∧
  ∃ gmbBase execBase : Val,
  ∃ gmbFetch execFetch : Cpu → Option Instr,
  ∃ gmbLoaded execLoaded : Mem → Prop,
    let disp1 := gmbBase - (e.base + 28#64)
    let disp2 := execBase - (e.base + 42#64)
    disp1 = (disp1.setWidth 32).signExtend 64 ∧
    disp2 = (disp2.setWidth 32).signExtend 64 ∧
    e.calleeName gmbBase = "lantern_get_max_effective_balance" ∧
    e.calleeName execBase = "lantern_has_execution_withdrawal_credential" ∧
    let gmbEnv0 : Env :=
      { base := gmbBase, textSize := gmbBytes.size, fetch := gmbFetch, loaded := gmbLoaded,
        valid := True, calleeName := e.calleeName, cpu := default, authority := e.authority,
        bound := 40, entryOffset := 0 }
    let execEnv0 : Env :=
      { base := execBase, textSize := execBytes.size, fetch := execFetch, loaded := execLoaded,
        valid := True, calleeName := e.calleeName, cpu := default, authority := e.authority,
        bound := 56, entryOffset := 0 }
    Lantern.X86_64.lantern_get_max_effective_balance.fixEnv gmbEnv0 ∧
    Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.fixEnv execEnv0 ∧
    (∀ p, (p - gmbBase).toNat < gmbBytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
    (∀ p, (p - execBase).toNat < execBytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
    (∀ p, code e p → ¬((p - gmbBase).toNat < gmbBytes.size)) ∧
    (∀ p, code e p → ¬((p - execBase).toNat < execBytes.size)) ∧
    (∀ s ins, gmbFetch s = some ins → ¬code e s.rip) ∧
    (∀ s ins, execFetch s = some ins → ¬code e s.rip ∧ (gmbFetch s = none ∨ gmbFetch s = some ins)) ∧
    e.fetch = combinedFetch1 (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base gmbFetch execFetch ∧
    e.loaded = (fun mem =>
      bytesLoaded (linkedBytes1 disp1 disp2) e.base mem ∧ gmbLoaded mem ∧ execLoaded mem)

def HasImage (e : Env) (v : Variant) : Prop :=
  e.entryOffset = 0 ∧
  e.valid = True ∧
  (if v.imageIdx = 0 then HasImage0 e else HasImage1 e)

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

/-! ### Size & Trace Helpers -/

private theorem bytes0_size : bytes0.size = 98 := rfl
private theorem bytes1_size : bytes1.size = 93 := rfl
private theorem linkedBytes0_size (d : Val) : (linkedBytes0 d).size = 98 := by simp [linkedBytes0, ByteArray.size]
private theorem linkedBytes1_size (d1 d2 : Val) : (linkedBytes1 d1 d2).size = 93 := by simp [linkedBytes1, ByteArray.size]
private theorem c1Bytes_size : c1Bytes.size = 15 := rfl
private theorem c2Bytes0_size : c2Bytes0.size = 6 := rfl
private theorem c2Bytes1_size : c2Bytes1.size = 9 := rfl
private theorem c2LinkedBytes1_size (d : Val) : (c2LinkedBytes1 d).size = 9 := rfl
private theorem c3Bytes_size : c3Bytes.size = 14 := rfl
private theorem gmbBytes_size : gmbBytes.size = 60 := rfl
private theorem gmbLinkedBytes_size (d : Val) : (gmbLinkedBytes d).size = 60 := by dsimp only [gmbLinkedBytes, Lantern.X86_64.lantern_get_max_effective_balance.linkedBytes]; simp only [ByteArray.size_append]; rfl
private theorem execBytes_size : execBytes.size = 67 := rfl
private theorem execLinkedBytes_size (d1 d2 : Val) : (execLinkedBytes d1 d2).size = 67 := by dsimp only [execLinkedBytes, Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.linkedBytes]; simp only [ByteArray.size_append]; rfl

private theorem variant_imageIdx_eq {v : Variant} (hv : v ∈ variants) {fk : Fork}
    (hfk : v.fork = some fk) :
    (v.imageIdx = 0) ↔ ¬(5 ≤ fk.number) := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hfk <;> decide

private theorem c2InstrAt0_lt {n : Nat} {i : Instr} (h : c2InstrAt0 n = some i) :
    n < c2Bytes0.size := by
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

private theorem c3InstrAt_lt {n : Nat} {i : Instr} (h : c3InstrAt n = some i) :
    n < c3Bytes.size := by
  by_cases hlt : n < 14
  · rw [c3Bytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [c3InstrAt, Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt] at h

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

private theorem run_step_det {f : Cpu → Option Instr} {d : Nat} {s f_end : Cpu}
    {tr : List (Val × Instr)} {ins : Instr}
    (hf : f s = some ins) (hret : isReturn ins = false) (hcall : isCall ins = false)
    (hrun : Run f s tr f_end) (hcl : closes d tr = true) :
    ∃ rest, tr = (s.rip, ins) :: rest ∧ Run f (X86.step ins s) rest f_end ∧ closes d rest = true := by
  cases hrun with
  | nil => simp [closes] at hcl
  | @step _ i rest _ hlive hfi hrest =>
    rw [hf] at hfi; cases hfi
    simp only [closes, hret, hcall, Bool.false_eq_true, ↓reduceIte] at hcl
    exact ⟨rest, rfl, hrest, hcl⟩

private theorem run_step_ret0 {f : Cpu → Option Instr} {s f_end : Cpu}
    {tr : List (Val × Instr)} {ins : Instr}
    (hf : f s = some ins) (hret : isReturn ins = true)
    (hrun : Run f s tr f_end) (hcl : closes 0 tr = true) :
    tr = [(s.rip, ins)] ∧ f_end = X86.step ins s := by
  cases hrun with
  | nil => simp [closes] at hcl
  | @step _ i rest _ hlive hfi hrest =>
    rw [hf] at hfi; cases hfi
    simp only [closes, hret, ↓reduceIte, List.isEmpty_iff] at hcl
    subst hcl
    cases hrest
    exact ⟨rfl, rfl⟩

private theorem closes_prefix_noncall_nonret {d : Nat} {p : Val × Instr} {tr : List (Val × Instr)}
    (hnc : isCall p.2 = false) (hnr : isReturn p.2 = false) :
    closes d (p :: tr) = closes d tr := by
  simp [closes, hnr, hnc]

private theorem callName_eq_none_of_isCall_false (e : Env) (s : Cpu) (i : Instr)
    (h : isCall i = false) : callName e s i = none := by
  cases hi : i.op <;> simp_all [isCall, callName]

private theorem closes_append_of_closed {tr1 tr2 : List (Val × Instr)} :
    ∀ {d1 d2 : Nat},
      closes d1 tr1 = true →
      closes d2 tr2 = true →
      closes (d1 + d2 + 1) (tr1 ++ tr2) = true := by
  induction tr1 with
  | nil => intro _ _ h1 _; simp [closes] at h1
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

private theorem step_mov_store_mem (s : Cpu) (base : GPR) (disp : Val) (src : GPR) (len : Nat)
    (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some base, disp := disp }) (.reg src false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem.writeN (s.regs.get base + disp) (s.regs.get src) 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some base, disp := disp }) (.reg src false), len⟩ s =
      (s.writeMem .q (s.regs.get base + disp) (s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_mov_load_mem (s : Cpu) (dst base : GPR) (disp : Val) (len : Nat)
    (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst false) (.mem { base := some base, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get base + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst false) (.mem { base := some base, disp := disp }), len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get base + disp))).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_lea_rsp (s : Cpu) (dst : GPR) (disp : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.lea .q dst { base := some .rsp, disp := disp }, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get .rsp + disp ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.lea .q dst { base := some .rsp, disp := disp }, len⟩ s =
      (s.setReg .q dst (s.regs.get .rsp + disp)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_imm_rax (s : Cpu) (imm : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg .rax false) (.imm imm), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = imm ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q imm = imm := trunc_q imm
  have heq : X86.step ⟨.mov .q (.reg .rax false) (.imm imm), len⟩ s =
      (s.setReg .q .rax imm).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, htr]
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

private theorem step_xor_d_self (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r false) (.reg r false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = 0#64 ∧ (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .xor .d (.reg r false) (.reg r false), len⟩ s =
      let res := Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d r res).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs]; simp only [Cpu.setReg, Bool.false_eq_true, ↓reduceIte, Regs.get_set_same, BitVec.xor_self]; simp [Value.trunc, Value.writeView]
  · intro g hg; rw [Cpu.setRip_regs]; simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r g _ hg.symm

private theorem step_cmp_q_mem_reg (s : Cpu) (base : GPR) (disp : Val) (rhs : GPR) (len : Nat)
    (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .cmp .q (.mem { base := some base, disp := disp }) (.reg rhs false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.flags = Flags.sub .q (s.mem.readSize .q (s.regs.get base + disp)) (s.regs.get rhs) s.flags ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.mem { base := some base, disp := disp }) (.reg rhs false), len⟩ s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get base + disp)) (s.regs.get rhs) s.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset,
      Cpu.readOperand, Cpu.readMem, getReg_q]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_cmov_q (s : Cpu) (cc : Cc) (dst src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.cmov cc .q dst (.reg src false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = (if Cc.eval cc s.flags then s.regs.get src else s.regs.get dst) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.cmov cc .q dst (.reg src false), len⟩ s =
      (s.setReg .q dst (if Cc.eval cc s.flags then s.regs.get src else s.regs.get dst)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem cc_ne_cmp_q (a b : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q a b f) = decide (a ≠ b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
  constructor <;> intro hne heq <;> apply hne <;> bv_omega

private theorem cc_be_cmp_q (a b : Val) (f : Flags) :
    Cc.eval .be (Flags.sub .q a b f) = decide (a.toNat ≤ b.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Value.isZero, Flags.subResult,
    trunc_q, uval_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro (hlt | h0) <;> bv_omega
  · intro hle
    by_cases hlt : a.toNat < b.toNat
    · exact Or.inl hlt
    · right; bv_omega

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i_ret s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i_ret s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, hcanon, Cpu.readMem, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

/-! ### BitVec & Memory Helpers -/

private theorem addr_self (v : Val) : addr v.toNat = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

private theorem val_sub_stack_fits (rsp : Val) (k : Nat) (hk8 : 8 ≤ k) (hk : k ≤ 112) (hge : 112 ≤ rsp.toNat) :
    (rsp - BitVec.ofNat 64 k).toNat + 8 ≤ 2 ^ 64 := by
  have hle : BitVec.ofNat 64 k ≤ rsp := BitVec.le_def.mpr (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have := rsp.isLt; omega

private theorem within_of_rsp_sub (rsp p : Val) (k : Nat) (hk : k ≤ 112) (hk8 : 8 ≤ k)
    (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hw : Within (rsp - BitVec.ofNat 64 k).toNat 8 p) :
    (p - (rsp + 8 - BitVec.ofNat 64 120)).toNat < 120 := by
  unfold Within at hw; bv_omega

private theorem writeN_preserves_bytesLoaded {bs : ByteArray} {base v : Val} {mem : Mem}
    {a n : Nat} (hfit : Fits a n)
    (hload : bytesLoaded bs base mem)
    (hdisj : ∀ k < bs.size, ¬Within a n (base + BitVec.ofNat 64 k)) :
    bytesLoaded bs base (mem.writeN (addr a) v n) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  rw [writeN_read_outside_within _ _ n a hfit _ (hdisj k.val k.isLt)]
  exact (hload.2 k).2

private theorem readSize_q_writeN_self (mem : Mem) (a v : Val) (hfit : a.toNat + 8 ≤ 2 ^ 64) :
    (mem.writeN a v 8).readSize .q a = v := by
  have h1 := readLE_write8 mem a.toNat v hfit
  rw [addr_self] at h1
  apply BitVec.eq_of_toNat_eq
  change ((mem.writeN a v 8).readN a 8).toNat = v.toNat
  have hm := readN_toNat_eq_readLE (mem.writeN a v 8) (mem.writeN a v 8).read a.toNat 8 (fun _ => rfl) hfit (by decide)
  rw [addr_self] at hm
  rw [hm, h1]

private theorem readSize_q_eq_of_bytes (m1 m2 : Mem) (base : Val)
    (h : ∀ j < 8, m1.read (base + BitVec.ofNat 64 j) = m2.read (base + BitVec.ofNat 64 j)) :
    m1.readSize .q base = m2.readSize .q base := by
  have hN : ∀ n, n ≤ 8 → ∀ off, off + n ≤ 8 →
      m1.readN (base + BitVec.ofNat 64 off) n = m2.readN (base + BitVec.ofNat 64 off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; simp [Mem.readN]
    | succ n ih =>
      intro hn off hoff
      simp only [Mem.readN]
      have hadd : base + BitVec.ofNat 64 off + 1 = base + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [hadd, ih (by omega) (off + 1) (by omega), h off (by omega)]
  have := hN 8 (Nat.le_refl 8) 0 (by omega)
  simpa [Mem.readSize, Size.bytes] using this

private theorem readN_writeN_outside_eq (mem : Mem) (v : Val) (a : Nat) (hfit : Fits a 8) (p : Val)
    (hdisj : ∀ j < 8, ¬Within a 8 (p + BitVec.ofNat 64 j)) :
    (mem.writeN (addr a) v 8).readSize .q p = mem.readSize .q p := by
  apply readSize_q_eq_of_bytes
  intro j hj
  exact writeN_read_outside_within mem v 8 a hfit _ (hdisj j hj)

private theorem u64At_eq_readSize_q (mem : Mem) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read p = m p) (a : Nat) (hfit : Fits a 8) :
    (mem.readSize .q (addr a)).toNat = u64At m a := by
  exact readSize_q_u64At mem m a hm hfit

private theorem bytesLoaded_mono {bs : ByteArray} {base : Val} {m1 m2 : Mem}
    (hload : bytesLoaded bs base m1)
    (hagree : ∀ k : Fin bs.size, m2.read (base + BitVec.ofNat 64 k.val) = m1.read (base + BitVec.ofNat 64 k.val)) :
    bytesLoaded bs base m2 :=
  ⟨hload.1, fun k => ⟨(hload.2 k).1, (hagree k).trans (hload.2 k).2⟩⟩

private theorem offset_lt_of_lt {base : Val} {k n : Nat} (hk : k < n) (hn : n < 2 ^ 64) :
    (base + BitVec.ofNat 64 k - base).toNat < n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hk

private theorem gmb_loaded_mono {eG : Env}
    (hfix : Lantern.X86_64.lantern_get_max_effective_balance.fixEnv eG)
    (hGAuth : ∀ p, code eG p → eG.authority.readable p ∧ eG.authority.executable p ∧ ¬eG.authority.writable p)
    {m1 m2 : Mem} (hload : eG.loaded m1)
    (hagree : ∀ p, ¬eG.authority.writable p → m2.read p = m1.read p) :
    eG.loaded m2 := by
  rcases hfix with ⟨_, _, hts, c2Base, c3Base, _, _, hC3Auth, _, hVar⟩
  have hgmb_nw : ∀ (bs : ByteArray), bs.size = 60 →
      ∀ k : Fin bs.size, ¬eG.authority.writable (eG.base + BitVec.ofNat 64 k.val) := by
    intro bs hbs k
    refine (hGAuth _ ?_).2.2
    change ((eG.base + BitVec.ofNat 64 k.val) - eG.base).toNat < eG.textSize
    have hk : k.val < gmbBytes.size := Nat.lt_of_lt_of_eq k.isLt (hbs.trans gmbBytes_size.symm)
    rw [hts]
    exact offset_lt_of_lt hk (by rw [gmbBytes_size]; omega)
  have hc3_nw : ∀ k : Fin c3Bytes.size, ¬eG.authority.writable (c3Base + BitVec.ofNat 64 k.val) := by
    intro k
    refine (hC3Auth _ ?_).2.2
    exact offset_lt_of_lt k.isLt (by rw [c3Bytes_size]; omega)
  rcases hVar with ⟨_, hC2Auth, _, _, _, hld⟩ | ⟨_, hC2Auth, _, _, _, hld⟩
  · rw [hld] at hload ⊢
    refine ⟨bytesLoaded_mono hload.1 fun k => hagree _ (hgmb_nw _ (gmbLinkedBytes_size _) k),
            bytesLoaded_mono hload.2.1 fun k => hagree _ (hC2Auth _ (offset_lt_of_lt k.isLt (by rw [c2Bytes0_size]; omega))).2.2,
            bytesLoaded_mono hload.2.2 fun k => hagree _ (hc3_nw k)⟩
  · rw [hld] at hload ⊢
    refine ⟨bytesLoaded_mono hload.1 fun k => hagree _ (hgmb_nw _ (gmbLinkedBytes_size _) k),
            bytesLoaded_mono hload.2.1 fun k => hagree _ (hC2Auth _ ?_).2.2,
            bytesLoaded_mono hload.2.2 fun k => hagree _ (hc3_nw k)⟩
    have hk : k.val < c2Bytes1.size := Nat.lt_of_lt_of_eq k.isLt ((c2LinkedBytes1_size _).trans c2Bytes1_size.symm)
    exact offset_lt_of_lt hk (by rw [c2Bytes1_size]; omega)

private theorem exec_loaded_mono {eX : Env}
    (hfix : Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.fixEnv eX)
    (hXAuth : ∀ p, code eX p → eX.authority.readable p ∧ eX.authority.executable p ∧ ¬eX.authority.writable p)
    {m1 m2 : Mem} (hload : eX.loaded m1)
    (hagree : ∀ p, ¬eX.authority.writable p → m2.read p = m1.read p) :
    eX.loaded m2 := by
  rcases hfix with ⟨_, _, hts, c1Base, c2Base, c3Base, _, _, _, _, hC1Auth, hC3Auth, _, _, _, hVar⟩
  have hexec_nw : ∀ (bs : ByteArray), bs.size = 67 →
      ∀ k : Fin bs.size, ¬eX.authority.writable (eX.base + BitVec.ofNat 64 k.val) := by
    intro bs hbs k
    refine (hXAuth _ ?_).2.2
    change ((eX.base + BitVec.ofNat 64 k.val) - eX.base).toNat < eX.textSize
    have hk : k.val < execBytes.size := Nat.lt_of_lt_of_eq k.isLt (hbs.trans execBytes_size.symm)
    rw [hts]
    exact offset_lt_of_lt hk (by rw [execBytes_size]; omega)
  have hc1_nw : ∀ k : Fin c1Bytes.size, ¬eX.authority.writable (c1Base + BitVec.ofNat 64 k.val) := by
    intro k
    refine (hC1Auth _ ?_).2.2
    exact offset_lt_of_lt k.isLt (by rw [c1Bytes_size]; omega)
  have hc3_nw : ∀ k : Fin c3Bytes.size, ¬eX.authority.writable (c3Base + BitVec.ofNat 64 k.val) := by
    intro k
    refine (hC3Auth _ ?_).2.2
    exact offset_lt_of_lt k.isLt (by rw [c3Bytes_size]; omega)
  rcases hVar with ⟨_, hC2Auth, _, _, _, _, hld⟩ | ⟨_, hC2Auth, _, _, _, _, hld⟩
  · rw [hld] at hload ⊢
    refine ⟨bytesLoaded_mono hload.1 fun k => hagree _ (hexec_nw _ (execLinkedBytes_size _ _) k),
            bytesLoaded_mono hload.2.1 fun k => hagree _ (hc1_nw k),
            bytesLoaded_mono hload.2.2.1 fun k => hagree _ (hC2Auth _ (offset_lt_of_lt k.isLt (by rw [c2Bytes0_size]; omega))).2.2,
            bytesLoaded_mono hload.2.2.2 fun k => hagree _ (hc3_nw k)⟩
  · rw [hld] at hload ⊢
    refine ⟨bytesLoaded_mono hload.1 fun k => hagree _ (hexec_nw _ (execLinkedBytes_size _ _) k),
            bytesLoaded_mono hload.2.1 fun k => hagree _ (hc1_nw k),
            bytesLoaded_mono hload.2.2.1 fun k => hagree _ (hC2Auth _ ?_).2.2,
            bytesLoaded_mono hload.2.2.2 fun k => hagree _ (hc3_nw k)⟩
    have hk : k.val < c2Bytes1.size := Nat.lt_of_lt_of_eq k.isLt ((c2LinkedBytes1_size _).trans c2Bytes1_size.symm)
    exact offset_lt_of_lt hk (by rw [c2Bytes1_size]; omega)

/-! ### Callee Trace Extraction (`eth1`, `compounding`, `gmb`, `exec`) -/

private theorem eth1_trace_info {c1Base : Val} {outAddr : Nat}
    {s f : Cpu} {tr : List (Val × Instr)}
    (hload : bytesLoaded c1Bytes c1Base s.mem)
    (hlive : s.ms = none)
    (hpc : s.rip = c1Base)
    (hrsi : s.regs.get .rsi = addr outAddr)
    (hfitOut : Fits outAddr 8)
    (hdisjOut : ∀ k < 15, ¬Within outAddr 8 (c1Base + BitVec.ofNat 64 k))
    (hdisjStack : ∀ j < 8, ¬Within outAddr 8 (s.regs.get .rsp + BitVec.ofNat 64 j))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hrun : Run (fetchAt c1Bytes c1InstrAt c1Base) s tr f)
    (hcl : closes 0 tr = true) :
    f.ms = none ∧
    f.mem = s.mem.writeN (addr outAddr)
      (if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then 1#64 else 0#64) 8 ∧
    tr.length = 6 ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
      [⟨false, s.regs.get .rdi + 48#64, 1⟩, ⟨false, s.regs.get .rsp, 8⟩] ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) =
      [⟨true, s.regs.get .rsi, 8⟩] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  let e0 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
  let e2 := Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i2
  let e6 := Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i6
  let e9 : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 0#64 }) (.reg .rax false), 3⟩
  let e12 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
  let e14 : Instr := ⟨.ret, 1⟩
  have hpc0 : s.rip = c1Base + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : fetchAt c1Bytes c1InstrAt c1Base s = some e0 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s 0 e0 hload hpc0 rfl (by decide)
  obtain ⟨tr1, rfl, hrun1, hcl1⟩ := run_step_det hf0 (by rfl) (by rfl) hrun hcl
  let s1 := X86.step e0 s
  have hs1 := step_xor_d_self s .rax 2 hlive
  have hpc1 : s1.rip = c1Base + BitVec.ofNat 64 2 := by
    change (X86.step e0 s).rip = _; rw [hs1.2.2.1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload1 : bytesLoaded c1Bytes c1Base s1.mem := by
    change bytesLoaded c1Bytes c1Base (X86.step e0 s).mem; rw [hs1.2.1]; exact hload
  have hf1 : fetchAt c1Bytes c1InstrAt c1Base s1 = some e2 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s1 2 e2 hload1 hpc1 rfl (by decide)
  obtain ⟨tr2, rfl, hrun2, hcl2⟩ := run_step_det hf1 (by rfl) (by rfl) hrun1 hcl1
  let s2 := X86.step e2 s1
  have hstop1 : s1.stopped = false := by simp [Cpu.stopped]; exact hs1.1
  have hs2_eq : s2 =
      (s1.setFlags (Flags.sub .b (s1.mem.readSize .b (s1.regs.get .rdi + 0x30#64))
        (Value.trunc .b 1#64) s1.flags)).setRip (s1.rip + 4#64) := by
    dsimp only [s2, e2, Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i2]
    simp [X86.step, hstop1, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset,
      Cpu.readOperand, Cpu.readMem]
  have hlive2 : s2.ms = none := by rw [hs2_eq]; exact hs1.1
  have hmem2 : s2.mem = s.mem := by rw [hs2_eq]; exact hs1.2.1
  have hrdi2 : s2.regs.get .rdi = s.regs.get .rdi := by
    rw [hs2_eq, Cpu.setRip_regs, Cpu.setFlags_regs]; exact hs1.2.2.2.2.2 .rdi (by decide)
  have hrsi2 : s2.regs.get .rsi = s.regs.get .rsi := by
    rw [hs2_eq, Cpu.setRip_regs, Cpu.setFlags_regs]; exact hs1.2.2.2.2.2 .rsi (by decide)
  have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp := by
    rw [hs2_eq, Cpu.setRip_regs, Cpu.setFlags_regs]; exact hs1.2.2.2.2.2 .rsp (by decide)
  have hpc2 : s2.rip = c1Base + BitVec.ofNat 64 6 := by
    rw [hs2_eq]; simp only [Cpu.setRip_rip, hpc1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload2 : bytesLoaded c1Bytes c1Base s2.mem := by rw [hmem2]; exact hload
  have hf2 : fetchAt c1Bytes c1InstrAt c1Base s2 = some e6 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s2 6 e6 hload2 hpc2 rfl (by decide)
  obtain ⟨tr3, rfl, hrun3, hcl3⟩ := run_step_det hf2 (by rfl) (by rfl) hrun2 hcl2
  let s3 := X86.step e6 s2
  have hstop2 : s2.stopped = false := by simp [Cpu.stopped, hlive2]
  have hs3_eq : s3 =
      (s2.setReg .b .rax (if Cc.eval .e s2.flags then 1#64 else 0#64)).setRip (s2.rip + 3#64) := by
    dsimp only [s3, e6, Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i6]
    simp [X86.step, hstop2, Op.lockIllegal, Cpu.writeOperand]
  have hlive3 : s3.ms = none := by rw [hs3_eq]; exact hlive2
  have hmem3 : s3.mem = s.mem := by rw [hs3_eq]; exact hmem2
  have hrsi3 : s3.regs.get .rsi = s.regs.get .rsi := by
    rw [hs3_eq, Cpu.setRip_regs]; simp only [Cpu.setReg]; rw [Regs.get_set_ne _ .rax _ _ (by decide), hrsi2]
  have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by
    rw [hs3_eq, Cpu.setRip_regs]; simp only [Cpu.setReg]; rw [Regs.get_set_ne _ .rax _ _ (by decide), hrsp2]
  have hpc3 : s3.rip = c1Base + BitVec.ofNat 64 9 := by
    rw [hs3_eq]; simp only [Cpu.setRip_rip, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload3 : bytesLoaded c1Bytes c1Base s3.mem := by rw [hmem3]; exact hload
  have hf3 : fetchAt c1Bytes c1InstrAt c1Base s3 = some e9 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s3 9 e9 hload3 hpc3 rfl (by decide)
  obtain ⟨tr4, rfl, hrun4, hcl4⟩ := run_step_det hf3 (by rfl) (by rfl) hrun3 hcl3
  let s4 := X86.step e9 s3
  have hs4 := step_mov_store_mem s3 .rsi 0#64 .rax 3 hlive3
  have hlive4 : s4.ms = none := hs4.1
  have hmem4 : s4.mem = s.mem.writeN (s.regs.get .rsi) (s3.regs.get .rax) 8 := by
    have hs4m := hs4.2.1; dsimp only [s4, e9] at hs4m ⊢; rw [hs4m, hrsi3, BitVec.add_zero, hmem3]
  have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp := by
    have hs4r := hs4.2.2.2.2; dsimp only [s4, e9] at hs4r ⊢; rw [hs4r, hrsp3]
  have hpc4 : s4.rip = c1Base + BitVec.ofNat 64 12 := by
    have hs4p := hs4.2.2.1; dsimp only [s4, e9] at hs4p ⊢; rw [hs4p, hpc3, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload4 : bytesLoaded c1Bytes c1Base s4.mem := by
    rw [hmem4, hrsi]
    exact writeN_preserves_bytesLoaded hfitOut hload (fun k hk => hdisjOut k (by simpa [c1Bytes_size] using hk))
  have hf4 : fetchAt c1Bytes c1InstrAt c1Base s4 = some e12 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s4 12 e12 hload4 hpc4 rfl (by decide)
  obtain ⟨tr5, rfl, hrun5, hcl5⟩ := run_step_det hf4 (by rfl) (by rfl) hrun4 hcl4
  let s5 := X86.step e12 s4
  have hs5 := step_xor_d_self s4 .rax 2 hlive4
  have hlive5 : s5.ms = none := hs5.1
  have hmem5 : s5.mem = s4.mem := hs5.2.1
  have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp := by
    rw [hs5.2.2.2.2.2 .rsp (by decide), hrsp4]
  have hpc5 : s5.rip = c1Base + BitVec.ofNat 64 14 := by
    rw [hs5.2.2.1, hpc4, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload5 : bytesLoaded c1Bytes c1Base s5.mem := by rw [hmem5]; exact hload4
  have hcanon5 : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
    rw [hmem5, hmem4, hrsp5, hrsi, readN_writeN_outside_eq _ _ outAddr hfitOut _ hdisjStack]
    exact hcanonRet
  have hf5 : fetchAt c1Bytes c1InstrAt c1Base s5 = some e14 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s5 14 e14 hload5 hpc5 rfl (by decide)
  obtain ⟨rfl, rfl⟩ := run_step_ret0 hf5 (by rfl) hrun5 hcl5
  have hlivef : (X86.step e14 s5).ms = none := (step_ret s5 hlive5 hcanon5).1
  have hobs : observe s [e0, e2, e6, e9, e12, e14] =
      [(s, e0), (s1, e2), (s2, e6), (s3, e9), (s4, e12), (s5, e14)] := rfl
  have ha0 : accessOf e0 s = [] := rfl
  have ha1 : accessOf e2 s1 = [⟨false, s1.regs.get .rdi + 0x30#64, 1⟩] := by simp [accessOf, e2, Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i2, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have ha2 : accessOf e6 s2 = [] := rfl
  have ha3 : accessOf e9 s3 = [⟨true, s3.regs.get .rsi, 8⟩] := by simp [accessOf, e9, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have ha4 : accessOf e12 s4 = [] := rfl
  have ha5 : accessOf e14 s5 = [⟨false, s5.regs.get .rsp, 8⟩] := rfl
  have hrdi1 : s1.regs.get .rdi = s.regs.get .rdi := hs1.2.2.2.2.2 .rdi (by decide)
  have hrax3 : s3.regs.get .rax =
      if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then 1#64 else 0#64 := by
    have hrax2 : s2.regs.get .rax = 0#64 := by
      rw [hs2_eq, Cpu.setRip_regs, Cpu.setFlags_regs]; exact hs1.2.2.2.2.1
    rw [hs3_eq, Cpu.setRip_regs]
    simp only [Cpu.setReg, Bool.false_eq_true, ↓reduceIte, Regs.get_set_same, hrax2]
    have hreadb : s1.mem.readSize .b (s.regs.get .rdi + 48#64) =
        (s.mem.read (s.regs.get .rdi + 48#64)).zeroExtend 64 := by
      rw [hs1.2.1]; simp [Mem.readSize, Mem.readN]
    have hzf : Cc.eval .e s2.flags = (s.mem.read (s.regs.get .rdi + 48#64) == 1#8) := by
      rw [hs2_eq, Cpu.setRip_flags, Cpu.setFlags_flags]
      simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, hrdi1, hreadb]
      have htr : Value.trunc .b 1#64 = 1#64 := by decide
      rw [htr]
      have hsub : ∀ x : BitVec 8, (Value.trunc .b (Value.trunc .b (x.zeroExtend 64 - 1#64)) == 0#64) = (x == 1#8) := by decide
      exact hsub (s.mem.read (s.regs.get .rdi + 48#64))
    rw [hzf]
    by_cases hb : s.mem.read (s.regs.get .rdi + 48#64) == 1#8 <;> simp [hb] <;> decide
  have hmemf : (X86.step e14 s5).mem = s.mem.writeN (addr outAddr)
      (if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then 1#64 else 0#64) 8 := by
    rw [(step_ret s5 hlive5 hcanon5).2.1, hmem5, hmem4, hrsi, hrax3]
  refine ⟨hlivef, hmemf, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, hobs, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ha0, ha1, ha2, ha3, ha4, ha5, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, hrdi1, hrsp5]
    rfl
  · simp only [List.map_cons, List.map_nil, hobs, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ha0, ha1, ha2, ha3, ha4, ha5, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, hrsi3]
    rfl
  · intro x hx; simp only [List.map_cons, List.map_nil] at hx; rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro x hx; simp only [List.map_cons, List.map_nil] at hx; rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact hs1.2.2.2.2.2 .rsp (by decide)
    · exact hrsp2
    · exact hrsp3
    · exact hrsp4
    · exact hrsp5

private abbrev c3_0  : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev c3_2  : Instr := ⟨.bin .cmp .b (.mem { base := some .rdi }) (.imm 2#64), 3⟩
private abbrev c3_5  : Instr := ⟨.setcc .e (.reg .rax false), 3⟩
private abbrev c3_8  : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 0#64 }) (.reg .rax false), 3⟩
private abbrev c3_11 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev c3_13 : Instr := ⟨.ret, 1⟩

private theorem c3InstrAt_0 : c3InstrAt 0 = some c3_0 := rfl
private theorem c3InstrAt_2 : c3InstrAt 2 = some c3_2 := rfl
private theorem c3InstrAt_5 : c3InstrAt 5 = some c3_5 := rfl
private theorem c3InstrAt_8 : c3InstrAt 8 = some c3_8 := rfl
private theorem c3InstrAt_11 : c3InstrAt 11 = some c3_11 := rfl
private theorem c3InstrAt_13 : c3InstrAt 13 = some c3_13 := rfl

private theorem compounding_trace_info {c2Base c3Base : Val} {c2Bytes : ByteArray}
    {c2InstrAt : Nat → Option Instr} {j1 : Instr} {outAddr : Nat}
    {s f : Cpu} {tr : List (Val × Instr)}
    (hc2sz : c2Bytes.size = j1.len + 4)
    (hc2i0 : c2InstrAt 0 = some ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩)
    (hc2i4 : c2InstrAt 4 = some j1)
    (hc2lt : ∀ n i, c2InstrAt n = some i → n < c2Bytes.size)
    (hj1 : ∃ disp, j1 = ⟨.jmp (.rel disp), j1.len⟩ ∧
      c2Base + 4#64 + BitVec.ofNat 64 j1.len + disp = c3Base)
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
    f.mem = s.mem.writeN (addr outAddr)
      (if s.mem.read (s.regs.get .rdi + 48#64) == 2#8 then 1#64 else 0#64) 8 ∧
    tr.length = 8 ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
      [⟨false, s.regs.get .rdi + 48#64, 1⟩, ⟨false, s.regs.get .rsp, 8⟩] ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) =
      [⟨true, s.regs.get .rsi, 8⟩] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  let j0 : Instr := ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩
  rcases hj1 with ⟨disp, hj1_eq, htarget⟩
  have hAtC3 : ∀ (st : Cpu) (off : Nat), off < 14 → st.rip = c3Base + BitVec.ofNat 64 off →
      c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base st =
        fetchAt c3Bytes c3InstrAt c3Base st := by
    intro st off hoff hrip
    have hnone : fetchAt c2Bytes c2InstrAt c2Base st = none := by
      unfold fetchAt
      dsimp only
      cases hci : c2InstrAt (st.rip - c2Base).toNat with
      | none => simp
      | some ins =>
        exfalso
        apply hdisj23 st.rip (hc2lt _ _ hci)
        rw [hrip, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), c3Bytes_size]
        exact hoff
    unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch; rw [hnone]
  have hf0 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s = some j0 := by
    have hfa := fetchAt_of_loaded c2Bytes c2InstrAt c2Base s 0 j0 hload2 (by simpa using hpc) hc2i0 (by change 0 + 4 ≤ c2Bytes.size; omega)
    unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch; rw [hfa]
  obtain ⟨tr1, rfl, hrun1, hcl1⟩ := run_step_det hf0 (by rfl) (by rfl) hrun hcl
  let s1 := X86.step j0 s
  have hstop0 : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hs1_eq : s1 =
      ((s.setFlags (Flags.add .q (s.getReg .q .rdi) (Value.trunc .q 48#64) s.flags)).setReg .q .rdi
        (Value.trunc .q (s.getReg .q .rdi + Value.trunc .q 48#64))).setRip (s.rip + 4#64) := by
    simp [s1, j0, X86.step, hstop0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult]
  have hlive1 : s1.ms = none := by rw [hs1_eq]; exact hlive
  have hmem1 : s1.mem = s.mem := by rw [hs1_eq]; rfl
  have hpc1 : s1.rip = c2Base + BitVec.ofNat 64 4 := by rw [hs1_eq]; simp [hpc]
  have hrdi1 : s1.regs.get .rdi = s.regs.get .rdi + 48#64 := by
    rw [hs1_eq, Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q, trunc_q]
  have hrsi1 : s1.regs.get .rsi = s.regs.get .rsi := by
    rw [hs1_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide), Cpu.setFlags_regs]
  have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp := by
    rw [hs1_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide), Cpu.setFlags_regs]
  have hload2_1 : bytesLoaded c2Bytes c2Base s1.mem := by rw [hmem1]; exact hload2
  have hf1 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s1 = some j1 := by
    have hfa := fetchAt_of_loaded c2Bytes c2InstrAt c2Base s1 4 j1 hload2_1 hpc1 hc2i4 (by omega)
    unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch; rw [hfa]
  have hj1_nr : isReturn j1 = false := by rw [hj1_eq]; rfl
  have hj1_nc : isCall j1 = false := by rw [hj1_eq]; rfl
  obtain ⟨tr2, rfl, hrun2, hcl2⟩ := run_step_det hf1 hj1_nr hj1_nc hrun1 hcl1
  let s2 := X86.step j1 s1
  have hcanon3 : canonical c3Base = true := by simpa using bytesLoaded_canonical_at hload3 0 (by decide)
  have hstop1 : s1.stopped = false := by simp [Cpu.stopped, hlive1]
  have hcanonJ : canonical (s1.rip + BitVec.ofNat 64 j1.len + disp) = true := by
    rw [hpc1]; change canonical (c2Base + 4#64 + BitVec.ofNat 64 j1.len + disp) = true
    rw [htarget]; exact hcanon3
  have hs2_eq : s2 = s1.setRip (s1.rip + BitVec.ofNat 64 j1.len + disp) := by
    dsimp only [s2]; rw [hj1_eq]; simp only [X86.step, hstop1, Cpu.setRipChecked, hcanonJ, Cpu.setRip]
    rfl
  have hlive2 : s2.ms = none := by rw [hs2_eq]; exact hlive1
  have hmem2 : s2.mem = s.mem := by rw [hs2_eq]; exact hmem1
  have hrdi2 : s2.regs.get .rdi = s.regs.get .rdi + 48#64 := by rw [hs2_eq]; exact hrdi1
  have hrsi2 : s2.regs.get .rsi = s.regs.get .rsi := by rw [hs2_eq]; exact hrsi1
  have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp := by rw [hs2_eq]; exact hrsp1
  have hpc2 : s2.rip = c3Base + BitVec.ofNat 64 0 := by
    rw [hs2_eq, hpc1]; simpa [BitVec.add_zero] using htarget
  have hload3_2 : bytesLoaded c3Bytes c3Base s2.mem := by rw [hmem2]; exact hload3
  have hf2 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s2 = some c3_0 := by
    rw [hAtC3 s2 0 (by decide) hpc2]
    exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s2 0 c3_0 hload3_2 hpc2 c3InstrAt_0 (by decide)
  obtain ⟨tr3, rfl, hrun3, hcl3⟩ := run_step_det hf2 (by rfl) (by rfl) hrun2 hcl2
  let s3 := X86.step c3_0 s2
  have hs3 := step_xor_d_self s2 .rax 2 hlive2
  have hlive3 : s3.ms = none := hs3.1
  have hmem3 : s3.mem = s.mem := by change (X86.step c3_0 s2).mem = _; rw [hs3.2.1, hmem2]
  have hrdi3 : s3.regs.get .rdi = s.regs.get .rdi + 48#64 := by
    change (X86.step c3_0 s2).regs.get .rdi = _; rw [hs3.2.2.2.2.2 .rdi (by decide), hrdi2]
  have hrsi3 : s3.regs.get .rsi = s.regs.get .rsi := by
    change (X86.step c3_0 s2).regs.get .rsi = _; rw [hs3.2.2.2.2.2 .rsi (by decide), hrsi2]
  have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by
    change (X86.step c3_0 s2).regs.get .rsp = _; rw [hs3.2.2.2.2.2 .rsp (by decide), hrsp2]
  have hpc3 : s3.rip = c3Base + BitVec.ofNat 64 2 := by
    change (X86.step c3_0 s2).rip = _; rw [hs3.2.2.1, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload3_3 : bytesLoaded c3Bytes c3Base s3.mem := by rw [hmem3]; exact hload3
  have hf3 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s3 = some c3_2 := by
    rw [hAtC3 s3 2 (by decide) hpc3]
    exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s3 2 c3_2 hload3_3 hpc3 c3InstrAt_2 (by decide)
  obtain ⟨tr4, rfl, hrun4, hcl4⟩ := run_step_det hf3 (by rfl) (by rfl) hrun3 hcl3
  let s4 := X86.step c3_2 s3
  have hstop3 : s3.stopped = false := by simp [Cpu.stopped]; exact hlive3
  have hs4_eq : s4 =
      (s3.setFlags (Flags.sub .b (s3.mem.readSize .b (s3.regs.get .rdi))
        (Value.trunc .b 2#64) s3.flags)).setRip (s3.rip + 3#64) := by
    dsimp only [s4]; simp [X86.step, hstop3, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset,
      Cpu.readOperand, Cpu.readMem]
  have hlive4 : s4.ms = none := by rw [hs4_eq]; exact hlive3
  have hmem4 : s4.mem = s.mem := by rw [hs4_eq]; exact hmem3
  have hrsi4 : s4.regs.get .rsi = s.regs.get .rsi := by
    rw [hs4_eq, Cpu.setRip_regs, Cpu.setFlags_regs]; exact hrsi3
  have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp := by
    rw [hs4_eq, Cpu.setRip_regs, Cpu.setFlags_regs]; exact hrsp3
  have hpc4 : s4.rip = c3Base + BitVec.ofNat 64 5 := by
    rw [hs4_eq]; simp only [Cpu.setRip_rip, hpc3, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload3_4 : bytesLoaded c3Bytes c3Base s4.mem := by rw [hmem4]; exact hload3
  have hf4 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s4 = some c3_5 := by
    rw [hAtC3 s4 5 (by decide) hpc4]
    exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s4 5 c3_5 hload3_4 hpc4 c3InstrAt_5 (by decide)
  obtain ⟨tr5, rfl, hrun5, hcl5⟩ := run_step_det hf4 (by rfl) (by rfl) hrun4 hcl4
  let s5 := X86.step c3_5 s4
  have hstop4 : s4.stopped = false := by simp [Cpu.stopped, hlive4]
  have hs5_eq : s5 =
      (s4.setReg .b .rax (if Cc.eval .e s4.flags then 1#64 else 0#64)).setRip (s4.rip + 3#64) := by
    dsimp only [s5]; simp [X86.step, hstop4, Op.lockIllegal, Cpu.writeOperand]
  have hlive5 : s5.ms = none := by rw [hs5_eq]; exact hlive4
  have hmem5 : s5.mem = s.mem := by rw [hs5_eq]; exact hmem4
  have hrsi5 : s5.regs.get .rsi = s.regs.get .rsi := by
    rw [hs5_eq, Cpu.setRip_regs]; simp only [Cpu.setReg]; rw [Regs.get_set_ne _ .rax _ _ (by decide), hrsi4]
  have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp := by
    rw [hs5_eq, Cpu.setRip_regs]; simp only [Cpu.setReg]; rw [Regs.get_set_ne _ .rax _ _ (by decide), hrsp4]
  have hpc5 : s5.rip = c3Base + BitVec.ofNat 64 8 := by
    rw [hs5_eq]; simp only [Cpu.setRip_rip, hpc4, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload3_5 : bytesLoaded c3Bytes c3Base s5.mem := by rw [hmem5]; exact hload3
  have hf5 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s5 = some c3_8 := by
    rw [hAtC3 s5 8 (by decide) hpc5]
    exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s5 8 c3_8 hload3_5 hpc5 c3InstrAt_8 (by decide)
  obtain ⟨tr6, rfl, hrun6, hcl6⟩ := run_step_det hf5 (by rfl) (by rfl) hrun5 hcl5
  let s6 := X86.step c3_8 s5
  have hs6 := step_mov_store_mem s5 .rsi 0#64 .rax 3 hlive5
  have hlive6 : s6.ms = none := hs6.1
  have hmem6 : s6.mem = s.mem.writeN (s.regs.get .rsi) (s5.regs.get .rax) 8 := by
    have hs6m := hs6.2.1; dsimp only [s6] at hs6m ⊢; rw [hs6m, hrsi5, BitVec.add_zero, hmem5]
  have hrsp6 : s6.regs.get .rsp = s.regs.get .rsp := by
    have hs6r := hs6.2.2.2.2; dsimp only [s6] at hs6r ⊢; rw [hs6r, hrsp5]
  have hpc6 : s6.rip = c3Base + BitVec.ofNat 64 11 := by
    have hs6p := hs6.2.2.1; dsimp only [s6] at hs6p ⊢; rw [hs6p, hpc5, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload3_6 : bytesLoaded c3Bytes c3Base s6.mem := by
    rw [hmem6, hrsi]
    exact writeN_preserves_bytesLoaded hfitOut hload3 (fun k hk => hdisjOut k (by simpa [c3Bytes_size] using hk))
  have hf6 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s6 = some c3_11 := by
    rw [hAtC3 s6 11 (by decide) hpc6]
    exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s6 11 c3_11 hload3_6 hpc6 c3InstrAt_11 (by decide)
  obtain ⟨tr7, rfl, hrun7, hcl7⟩ := run_step_det hf6 (by rfl) (by rfl) hrun6 hcl6
  let s7 := X86.step c3_11 s6
  have hs7 := step_xor_d_self s6 .rax 2 hlive6
  have hlive7 : s7.ms = none := hs7.1
  have hmem7 : s7.mem = s6.mem := hs7.2.1
  have hrsp7 : s7.regs.get .rsp = s.regs.get .rsp := by
    rw [hs7.2.2.2.2.2 .rsp (by decide), hrsp6]
  have hpc7 : s7.rip = c3Base + BitVec.ofNat 64 13 := by
    rw [hs7.2.2.1, hpc6, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload3_7 : bytesLoaded c3Bytes c3Base s7.mem := by rw [hmem7]; exact hload3_6
  have hcanon7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
    rw [hmem7, hmem6, hrsp7, hrsi, readN_writeN_outside_eq _ _ outAddr hfitOut _ hdisjStack]
    exact hcanonRet
  have hf7 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s7 = some c3_13 := by
    rw [hAtC3 s7 13 (by decide) hpc7]
    exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s7 13 c3_13 hload3_7 hpc7 c3InstrAt_13 (by decide)
  obtain ⟨rfl, rfl⟩ := run_step_ret0 hf7 (by rfl) hrun7 hcl7
  have hlivef : (X86.step c3_13 s7).ms = none := (step_ret s7 hlive7 hcanon7).1
  have hobs : observe s [j0, j1, c3_0, c3_2, c3_5, c3_8, c3_11, c3_13] =
      [(s, j0), (s1, j1), (s2, c3_0), (s3, c3_2), (s4, c3_5), (s5, c3_8), (s6, c3_11), (s7, c3_13)] := rfl
  have ha0 : accessOf j0 s = [] := rfl
  have ha1 : accessOf j1 s1 = [] := by rw [hj1_eq]; rfl
  have ha2 : accessOf c3_0 s2 = [] := rfl
  have ha3 : accessOf c3_2 s3 = [⟨false, s3.regs.get .rdi, 1⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have ha4 : accessOf c3_5 s4 = [] := rfl
  have ha5 : accessOf c3_8 s5 = [⟨true, s5.regs.get .rsi, 8⟩] := by simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have ha6 : accessOf c3_11 s6 = [] := rfl
  have ha7 : accessOf c3_13 s7 = [⟨false, s7.regs.get .rsp, 8⟩] := rfl
  have hrax5 : s5.regs.get .rax =
      if s.mem.read (s.regs.get .rdi + 48#64) == 2#8 then 1#64 else 0#64 := by
    have hrax4 : s4.regs.get .rax = 0#64 := by
      rw [hs4_eq, Cpu.setRip_regs, Cpu.setFlags_regs]; exact hs3.2.2.2.2.1
    rw [hs5_eq, Cpu.setRip_regs]
    simp only [Cpu.setReg, Bool.false_eq_true, ↓reduceIte, Regs.get_set_same, hrax4]
    have hreadb : s3.mem.readSize .b (s.regs.get .rdi + 48#64) =
        (s.mem.read (s.regs.get .rdi + 48#64)).zeroExtend 64 := by
      rw [hmem3]; simp [Mem.readSize, Mem.readN]
    have hzf : Cc.eval .e s4.flags = (s.mem.read (s.regs.get .rdi + 48#64) == 2#8) := by
      rw [hs4_eq, Cpu.setRip_flags, Cpu.setFlags_flags]
      simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, hrdi3, hreadb]
      have htr : Value.trunc .b 2#64 = 2#64 := by decide
      rw [htr]
      have hsub : ∀ x : BitVec 8, (Value.trunc .b (Value.trunc .b (x.zeroExtend 64 - 2#64)) == 0#64) = (x == 2#8) := by decide
      exact hsub (s.mem.read (s.regs.get .rdi + 48#64))
    rw [hzf]
    by_cases hb : s.mem.read (s.regs.get .rdi + 48#64) == 2#8 <;> simp [hb] <;> decide
  have hmemf : (X86.step c3_13 s7).mem = s.mem.writeN (addr outAddr)
      (if s.mem.read (s.regs.get .rdi + 48#64) == 2#8 then 1#64 else 0#64) 8 := by
    rw [(step_ret s7 hlive7 hcanon7).2.1, hmem7, hmem6, hrsi, hrax5]
  refine ⟨hlivef, hmemf, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, hobs, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, hrdi3, hrsp7]
    rfl
  · simp only [List.map_cons, List.map_nil, hobs, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, hrsi5]
    rfl
  · intro x hx; simp only [List.map_cons, List.map_nil] at hx; rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [hj1_eq]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · intro x hx; simp only [List.map_cons, List.map_nil] at hx; rw [hobs] at hx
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



private theorem step_cmp_rsp8_zero (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .cmp .q (.mem { base := some .rsp, disp := 8#64 }) (.imm 0#64), 6⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 6#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.zf = (s.mem.readSize .q (s.regs.get .rsp + 8#64) == 0#64) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 0#64 = 0#64 := trunc_q 0#64
  have heq : X86.step ⟨.bin .cmp .q (.mem { base := some .rsp, disp := 8#64 }) (.imm 0#64), 6⟩ s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rsp + 8#64)) 0#64 s.flags)).setRip
        (s.rip + 6#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  have hsub : Flags.subResult .q (s.mem.readSize .q (s.regs.get .rsp + 8#64)) 0#64 =
      s.mem.readSize .q (s.regs.get .rsp + 8#64) := by simp [Flags.subResult]
  simp [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.sub, Flags.fromResult, Value.isZero, hsub]

private theorem step_jcc_e (s : Cpu) (imm : Val) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 2#64 + imm) = true) :
    let s' := X86.step ⟨.jcc .e imm, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.zf then s.rip + 2#64 + imm else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hzf : s.flags.zf = true
  · have heq : X86.step ⟨.jcc .e imm, 2⟩ s = s.setRip (s.rip + 2#64 + imm) := by
      simp [X86.step, hstop, Cc.eval, hzf, Cpu.setRipChecked, hcanon, Cpu.setRip]
    rw [heq]
    exact ⟨hlive, rfl, by simp [hzf], rfl, rfl⟩
  · have hzff : s.flags.zf = false := Bool.eq_false_iff.mpr hzf
    have heq : X86.step ⟨.jcc .e imm, 2⟩ s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Cc.eval, hzff, Cpu.setRip]
    rw [heq]
    exact ⟨hlive, rfl, by simp [hzff], rfl, rfl⟩

private theorem step_test_rax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .test .q (.reg .rax false) (.reg .rax false), 3⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.zf = (s.regs.get .rax == 0#64) ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .test .q (.reg .rax false) (.reg .rax false), 3⟩ s =
      let res := Value.trunc .q (s.getReg .q .rax &&& s.getReg .q .rax)
      (s.undefBit.2.setFlags (Flags.logic .q res s.undefBit.1 s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  have hand : Value.trunc .q (s.getReg .q .rax &&& s.getReg .q .rax) = s.regs.get .rax := by
    rw [getReg_q, BitVec.and_self, trunc_q]
  rw [hand]
  simp [Cpu.setRip, Cpu.setFlags, Flags.logic, Flags.fromResult, Value.isZero]

private theorem step_jcc_ne (s : Cpu) (imm : Val) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 2#64 + imm) = true) :
    let s' := X86.step ⟨.jcc .ne imm, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if !s.flags.zf then s.rip + 2#64 + imm else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hzf : s.flags.zf = true
  · have heq : X86.step ⟨.jcc .ne imm, 2⟩ s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Cc.eval, hzf, Cpu.setRip]
    rw [heq]
    exact ⟨hlive, rfl, by simp [hzf], rfl, rfl⟩
  · have hzff : s.flags.zf = false := Bool.eq_false_iff.mpr hzf
    have heq : X86.step ⟨.jcc .ne imm, 2⟩ s = s.setRip (s.rip + 2#64 + imm) := by
      simp [X86.step, hstop, Cc.eval, hzff, Cpu.setRipChecked, hcanon, Cpu.setRip]
    rw [heq]
    exact ⟨hlive, rfl, by simp [hzff], rfl, rfl⟩

private theorem run_c1_fwd {c1Base : Val} {outAddr : Nat} {s : Cpu}
    (hload : bytesLoaded c1Bytes c1Base s.mem)
    (hlive : s.ms = none)
    (hpc : s.rip = c1Base)
    (hrsi : s.regs.get .rsi = addr outAddr)
    (hfitOut : Fits outAddr 8)
    (hdisjOut : ∀ k < 15, ¬Within outAddr 8 (c1Base + BitVec.ofNat 64 k))
    (hdisjStack : ∀ j < 8, ¬Within outAddr 8 (s.regs.get .rsp + BitVec.ofNat 64 j))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    ∃ f tr, Run (fetchAt c1Bytes c1InstrAt c1Base) s tr f ∧ closes 0 tr = true ∧
      f.ms = none ∧
      f.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      f.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      (∀ g, g ≠ .rax → g ≠ .rsp → f.regs.get g = s.regs.get g) ∧
      f.mem = s.mem.writeN (addr outAddr)
        (if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then 1#64 else 0#64) 8 ∧
      tr.length = 6 ∧
      (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
        [⟨false, s.regs.get .rdi + 48#64, 1⟩, ⟨false, s.regs.get .rsp, 8⟩] ∧
      (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) =
        [⟨true, s.regs.get .rsi, 8⟩] ∧
      (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
      (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  let e0 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
  let e2 := Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i2
  let e6 := Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i6
  let e9 : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 0#64 }) (.reg .rax false), 3⟩
  let e12 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
  let e14 : Instr := ⟨.ret, 1⟩
  have hpc0 : s.rip = c1Base + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : fetchAt c1Bytes c1InstrAt c1Base s = some e0 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s 0 e0 hload hpc0 rfl (by decide)
  let s1 := X86.step e0 s
  have hs1 := step_xor_d_self s .rax 2 hlive
  have hpc1 : s1.rip = c1Base + BitVec.ofNat 64 2 := by
    change (X86.step e0 s).rip = _; rw [hs1.2.2.1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload1 : bytesLoaded c1Bytes c1Base s1.mem := by
    change bytesLoaded c1Bytes c1Base (X86.step e0 s).mem; rw [hs1.2.1]; exact hload
  have hf1 : fetchAt c1Bytes c1InstrAt c1Base s1 = some e2 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s1 2 e2 hload1 hpc1 rfl (by decide)
  let s2 := X86.step e2 s1
  have hstop1 : s1.stopped = false := by simp [Cpu.stopped]; exact hs1.1
  have hs2_eq : s2 =
      (s1.setFlags (Flags.sub .b (s1.mem.readSize .b (s1.regs.get .rdi + 0x30#64))
        (Value.trunc .b 1#64) s1.flags)).setRip (s1.rip + 4#64) := by
    dsimp only [s2, e2, Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i2]
    simp [X86.step, hstop1, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset,
      Cpu.readOperand, Cpu.readMem]
  have hlive2 : s2.ms = none := by rw [hs2_eq]; exact hs1.1
  have hmem2 : s2.mem = s.mem := by rw [hs2_eq]; exact hs1.2.1
  have hrdi1 : s1.regs.get .rdi = s.regs.get .rdi := hs1.2.2.2.2.2 .rdi (by decide)
  have hrsi2 : s2.regs.get .rsi = s.regs.get .rsi := by
    rw [hs2_eq, Cpu.setRip_regs, Cpu.setFlags_regs]; exact hs1.2.2.2.2.2 .rsi (by decide)
  have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp := by
    rw [hs2_eq, Cpu.setRip_regs, Cpu.setFlags_regs]; exact hs1.2.2.2.2.2 .rsp (by decide)
  have hpc2 : s2.rip = c1Base + BitVec.ofNat 64 6 := by
    rw [hs2_eq]; simp only [Cpu.setRip_rip, hpc1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload2 : bytesLoaded c1Bytes c1Base s2.mem := by rw [hmem2]; exact hload
  have hf2 : fetchAt c1Bytes c1InstrAt c1Base s2 = some e6 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s2 6 e6 hload2 hpc2 rfl (by decide)
  let s3 := X86.step e6 s2
  have hstop2 : s2.stopped = false := by simp [Cpu.stopped, hlive2]
  have hs3_eq : s3 =
      (s2.setReg .b .rax (if Cc.eval .e s2.flags then 1#64 else 0#64)).setRip (s2.rip + 3#64) := by
    dsimp only [s3, e6, Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i6]
    simp [X86.step, hstop2, Op.lockIllegal, Cpu.writeOperand]
  have hlive3 : s3.ms = none := by rw [hs3_eq]; exact hlive2
  have hmem3 : s3.mem = s.mem := by rw [hs3_eq]; exact hmem2
  have hrsi3 : s3.regs.get .rsi = s.regs.get .rsi := by
    rw [hs3_eq, Cpu.setRip_regs]; simp only [Cpu.setReg]; rw [Regs.get_set_ne _ .rax _ _ (by decide), hrsi2]
  have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by
    rw [hs3_eq, Cpu.setRip_regs]; simp only [Cpu.setReg]; rw [Regs.get_set_ne _ .rax _ _ (by decide), hrsp2]
  have hpc3 : s3.rip = c1Base + BitVec.ofNat 64 9 := by
    rw [hs3_eq]; simp only [Cpu.setRip_rip, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrax3 : s3.regs.get .rax =
      if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then 1#64 else 0#64 := by
    have hrax2 : s2.regs.get .rax = 0#64 := by
      rw [hs2_eq, Cpu.setRip_regs, Cpu.setFlags_regs]; exact hs1.2.2.2.2.1
    rw [hs3_eq, Cpu.setRip_regs]
    simp only [Cpu.setReg, Bool.false_eq_true, ↓reduceIte, Regs.get_set_same, hrax2]
    have hreadb : s1.mem.readSize .b (s.regs.get .rdi + 48#64) =
        (s.mem.read (s.regs.get .rdi + 48#64)).zeroExtend 64 := by
      rw [hs1.2.1]; simp [Mem.readSize, Mem.readN]
    have hzf : Cc.eval .e s2.flags = (s.mem.read (s.regs.get .rdi + 48#64) == 1#8) := by
      rw [hs2_eq, Cpu.setRip_flags, Cpu.setFlags_flags]
      simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, hrdi1, hreadb]
      have htr : Value.trunc .b 1#64 = 1#64 := by decide
      rw [htr]
      have hsub : ∀ x : BitVec 8, (Value.trunc .b (Value.trunc .b (x.zeroExtend 64 - 1#64)) == 0#64) = (x == 1#8) := by decide
      exact hsub (s.mem.read (s.regs.get .rdi + 48#64))
    rw [hzf]
    by_cases hb : s.mem.read (s.regs.get .rdi + 48#64) == 1#8 <;> simp [hb] <;> decide
  have hload3 : bytesLoaded c1Bytes c1Base s3.mem := by rw [hmem3]; exact hload
  have hf3 : fetchAt c1Bytes c1InstrAt c1Base s3 = some e9 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s3 9 e9 hload3 hpc3 rfl (by decide)
  let s4 := X86.step e9 s3
  have hs4 := step_mov_store_mem s3 .rsi 0#64 .rax 3 hlive3
  have hlive4 : s4.ms = none := hs4.1
  have hmem4 : s4.mem = s.mem.writeN (addr outAddr) (s3.regs.get .rax) 8 := by
    have hs4m := hs4.2.1; dsimp only [s4, e9] at hs4m ⊢; rw [hs4m, hrsi3, hrsi, BitVec.add_zero, hmem3]
  have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp := by
    have hs4r := hs4.2.2.2.2; dsimp only [s4, e9] at hs4r ⊢; rw [hs4r, hrsp3]
  have hpc4 : s4.rip = c1Base + BitVec.ofNat 64 12 := by
    have hs4p := hs4.2.2.1; dsimp only [s4, e9] at hs4p ⊢; rw [hs4p, hpc3, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload4 : bytesLoaded c1Bytes c1Base s4.mem := by
    rw [hmem4]
    exact writeN_preserves_bytesLoaded hfitOut hload (fun k hk => hdisjOut k (by simpa [c1Bytes_size] using hk))
  have hf4 : fetchAt c1Bytes c1InstrAt c1Base s4 = some e12 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s4 12 e12 hload4 hpc4 rfl (by decide)
  let s5 := X86.step e12 s4
  have hs5 := step_xor_d_self s4 .rax 2 hlive4
  have hlive5 : s5.ms = none := hs5.1
  have hmem5 : s5.mem = s4.mem := hs5.2.1
  have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp := by
    rw [hs5.2.2.2.2.2 .rsp (by decide), hrsp4]
  have hpc5 : s5.rip = c1Base + BitVec.ofNat 64 14 := by
    rw [hs5.2.2.1, hpc4, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload5 : bytesLoaded c1Bytes c1Base s5.mem := by rw [hmem5]; exact hload4
  have hcanon5 : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
    rw [hmem5, hmem4, hrsp5, readN_writeN_outside_eq _ _ outAddr hfitOut _ hdisjStack]
    exact hcanonRet
  have hf5 : fetchAt c1Bytes c1InstrAt c1Base s5 = some e14 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s5 14 e14 hload5 hpc5 rfl (by decide)
  let f := X86.step e14 s5
  have hsf := step_ret s5 hlive5 hcanon5
  have hrun : Run (fetchAt c1Bytes c1InstrAt c1Base) s
      [(s.rip, e0), (s1.rip, e2), (s2.rip, e6), (s3.rip, e9), (s4.rip, e12), (s5.rip, e14)] f :=
    .step hlive hf0 (.step hs1.1 hf1 (.step hlive2 hf2 (.step hlive3 hf3 (.step hlive4 hf4 (.step hlive5 hf5 (.nil f))))))
  have hobs : observe s [e0, e2, e6, e9, e12, e14] =
      [(s, e0), (s1, e2), (s2, e6), (s3, e9), (s4, e12), (s5, e14)] := rfl
  have ha0 : accessOf e0 s = [] := rfl
  have ha1 : accessOf e2 s1 = [⟨false, s1.regs.get .rdi + 0x30#64, 1⟩] := by
    simp [accessOf, e2, Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i2, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have ha2 : accessOf e6 s2 = [] := rfl
  have ha3 : accessOf e9 s3 = [⟨true, s3.regs.get .rsi, 8⟩] := by
    simp [accessOf, e9, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have ha4 : accessOf e12 s4 = [] := rfl
  have ha5 : accessOf e14 s5 = [⟨false, s5.regs.get .rsp, 8⟩] := rfl
  refine ⟨f, _, hrun, rfl, hsf.1, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hsf.2.2.1, hmem5, hmem4, hrsp5, readN_writeN_outside_eq _ _ outAddr hfitOut _ hdisjStack]
  · rw [hsf.2.2.2.2.1, hrsp5]
  · intro g hga hgr
    have h1 : f.regs.get g = s5.regs.get g := hsf.2.2.2.2.2 g hgr
    have h2 : s5.regs.get g = s4.regs.get g := hs5.2.2.2.2.2 g hga
    have h3 : s4.regs.get g = s3.regs.get g := by have hs4r := hs4.2.2.2.2; dsimp only [s4, e9] at hs4r ⊢; rw [hs4r]
    have h4 : s3.regs.get g = s2.regs.get g := by
      rw [hs3_eq, Cpu.setRip_regs]; simp [Cpu.setReg]; exact Regs.get_set_ne _ _ _ _ hga.symm
    have h5 : s2.regs.get g = s1.regs.get g := by rw [hs2_eq, Cpu.setRip_regs, Cpu.setFlags_regs]
    have h6 : s1.regs.get g = s.regs.get g := hs1.2.2.2.2.2 g hga
    rw [h1, h2, h3, h4, h5, h6]
  · rw [hsf.2.1, hmem5, hmem4, hrax3]
  · simp only [List.map_cons, List.map_nil, hobs, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ha0, ha1, ha2, ha3, ha4, ha5, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, hrdi1, hrsp5]
    rfl
  · simp only [List.map_cons, List.map_nil, hobs, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ha0, ha1, ha2, ha3, ha4, ha5, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, hrsi3]
    rfl
  · intro x hx; simp only [List.map_cons, List.map_nil] at hx; rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro x hx; simp only [List.map_cons, List.map_nil] at hx; rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact hs1.2.2.2.2.2 .rsp (by decide)
    · exact hrsp2
    · exact hrsp3
    · exact hrsp4
    · exact hrsp5

private theorem run_c2_fwd {c2Base c3Base : Val} {c2Bytes : ByteArray}
    {c2InstrAt : Nat → Option Instr} {j1 : Instr} {outAddr : Nat} {s : Cpu}
    (hc2sz : c2Bytes.size = j1.len + 4)
    (hc2i0 : c2InstrAt 0 = some ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩)
    (hc2i4 : c2InstrAt 4 = some j1)
    (hc2lt : ∀ n i, c2InstrAt n = some i → n < c2Bytes.size)
    (hj1 : ∃ disp, j1 = ⟨.jmp (.rel disp), j1.len⟩ ∧
      c2Base + 4#64 + BitVec.ofNat 64 j1.len + disp = c3Base)
    (hdisj23 : ∀ p, (p - c2Base).toNat < c2Bytes.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (hload2 : bytesLoaded c2Bytes c2Base s.mem)
    (hload3 : bytesLoaded c3Bytes c3Base s.mem)
    (hlive : s.ms = none)
    (hpc : s.rip = c2Base)
    (hrsi : s.regs.get .rsi = addr outAddr)
    (hfitOut : Fits outAddr 8)
    (hdisjOut : ∀ k < 14, ¬Within outAddr 8 (c3Base + BitVec.ofNat 64 k))
    (hdisjStack : ∀ j < 8, ¬Within outAddr 8 (s.regs.get .rsp + BitVec.ofNat 64 j))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    ∃ f tr, Run (c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base) s tr f ∧ closes 0 tr = true ∧
      f.ms = none ∧
      f.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      f.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      (∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsp → f.regs.get g = s.regs.get g) ∧
      f.mem = s.mem.writeN (addr outAddr)
        (if s.mem.read (s.regs.get .rdi + 48#64) == 2#8 then 1#64 else 0#64) 8 ∧
      tr.length = 8 ∧
      (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
        [⟨false, s.regs.get .rdi + 48#64, 1⟩, ⟨false, s.regs.get .rsp, 8⟩] ∧
      (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) =
        [⟨true, s.regs.get .rsi, 8⟩] ∧
      (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
      (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  let j0 : Instr := ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩
  rcases hj1 with ⟨disp, hj1_eq, htarget⟩
  have hAtC3 : ∀ (st : Cpu) (off : Nat), off < 14 → st.rip = c3Base + BitVec.ofNat 64 off →
      c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base st =
        fetchAt c3Bytes c3InstrAt c3Base st := by
    intro st off hoff hrip
    have hnone : fetchAt c2Bytes c2InstrAt c2Base st = none := by
      unfold fetchAt; dsimp only
      cases hci : c2InstrAt (st.rip - c2Base).toNat with
      | none => simp
      | some ins =>
        exfalso; apply hdisj23 st.rip (hc2lt _ _ hci)
        rw [hrip, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), c3Bytes_size]; exact hoff
    unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch; rw [hnone]
  have hf0 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s = some j0 := by
    have hfa := fetchAt_of_loaded c2Bytes c2InstrAt c2Base s 0 j0 hload2 (by simpa using hpc) hc2i0 (by change 0 + 4 ≤ c2Bytes.size; omega)
    unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch; rw [hfa]
  let s1 := X86.step j0 s
  have hstop0 : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hs1_eq : s1 =
      ((s.setFlags (Flags.add .q (s.getReg .q .rdi) (Value.trunc .q 48#64) s.flags)).setReg .q .rdi
        (Value.trunc .q (s.getReg .q .rdi + Value.trunc .q 48#64))).setRip (s.rip + 4#64) := by
    simp [s1, j0, X86.step, hstop0, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Flags.addResult]
  have hlive1 : s1.ms = none := by rw [hs1_eq]; exact hlive
  have hmem1 : s1.mem = s.mem := by rw [hs1_eq]; rfl
  have hpc1 : s1.rip = c2Base + BitVec.ofNat 64 4 := by rw [hs1_eq]; simp [hpc]
  have hrdi1 : s1.regs.get .rdi = s.regs.get .rdi + 48#64 := by
    rw [hs1_eq, Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q, trunc_q]
  have hrsi1 : s1.regs.get .rsi = s.regs.get .rsi := by
    rw [hs1_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide), Cpu.setFlags_regs]
  have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp := by
    rw [hs1_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide), Cpu.setFlags_regs]
  have hload2_1 : bytesLoaded c2Bytes c2Base s1.mem := by rw [hmem1]; exact hload2
  have hf1 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s1 = some j1 := by
    have hfa := fetchAt_of_loaded c2Bytes c2InstrAt c2Base s1 4 j1 hload2_1 hpc1 hc2i4 (by omega)
    unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch; rw [hfa]
  let s2 := X86.step j1 s1
  have hcanon3 : canonical c3Base = true := by simpa using bytesLoaded_canonical_at hload3 0 (by decide)
  have hstop1 : s1.stopped = false := by simp [Cpu.stopped, hlive1]
  have hcanonJ : canonical (s1.rip + BitVec.ofNat 64 j1.len + disp) = true := by
    rw [hpc1]; change canonical (c2Base + 4#64 + BitVec.ofNat 64 j1.len + disp) = true
    rw [htarget]; exact hcanon3
  have hs2_eq : s2 = s1.setRip (s1.rip + BitVec.ofNat 64 j1.len + disp) := by
    dsimp only [s2]; rw [hj1_eq]; simp only [X86.step, hstop1, Cpu.setRipChecked, hcanonJ, Cpu.setRip]; rfl
  have hlive2 : s2.ms = none := by rw [hs2_eq]; exact hlive1
  have hmem2 : s2.mem = s.mem := by rw [hs2_eq]; exact hmem1
  have hrdi2 : s2.regs.get .rdi = s.regs.get .rdi + 48#64 := by rw [hs2_eq]; exact hrdi1
  have hrsi2 : s2.regs.get .rsi = s.regs.get .rsi := by rw [hs2_eq]; exact hrsi1
  have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp := by rw [hs2_eq]; exact hrsp1
  have hpc2 : s2.rip = c3Base + BitVec.ofNat 64 0 := by rw [hs2_eq, hpc1]; simpa [BitVec.add_zero] using htarget
  have hload3_2 : bytesLoaded c3Bytes c3Base s2.mem := by rw [hmem2]; exact hload3
  have hf2 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s2 = some c3_0 := by
    rw [hAtC3 s2 0 (by decide) hpc2]
    exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s2 0 c3_0 hload3_2 hpc2 c3InstrAt_0 (by decide)
  let s3 := X86.step c3_0 s2
  have hs3 := step_xor_d_self s2 .rax 2 hlive2
  have hlive3 : s3.ms = none := hs3.1
  have hmem3 : s3.mem = s.mem := by change (X86.step c3_0 s2).mem = _; rw [hs3.2.1, hmem2]
  have hrdi3 : s3.regs.get .rdi = s.regs.get .rdi + 48#64 := by
    change (X86.step c3_0 s2).regs.get .rdi = _; rw [hs3.2.2.2.2.2 .rdi (by decide), hrdi2]
  have hrsi3 : s3.regs.get .rsi = s.regs.get .rsi := by
    change (X86.step c3_0 s2).regs.get .rsi = _; rw [hs3.2.2.2.2.2 .rsi (by decide), hrsi2]
  have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by
    change (X86.step c3_0 s2).regs.get .rsp = _; rw [hs3.2.2.2.2.2 .rsp (by decide), hrsp2]
  have hpc3 : s3.rip = c3Base + BitVec.ofNat 64 2 := by
    change (X86.step c3_0 s2).rip = _; rw [hs3.2.2.1, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload3_3 : bytesLoaded c3Bytes c3Base s3.mem := by rw [hmem3]; exact hload3
  have hf3 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s3 = some c3_2 := by
    rw [hAtC3 s3 2 (by decide) hpc3]
    exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s3 2 c3_2 hload3_3 hpc3 c3InstrAt_2 (by decide)
  let s4 := X86.step c3_2 s3
  have hstop3 : s3.stopped = false := by simp [Cpu.stopped, hlive3]
  have hs4_eq : s4 =
      (s3.setFlags (Flags.sub .b (s3.mem.readSize .b (s3.regs.get .rdi))
        (Value.trunc .b 2#64) s3.flags)).setRip (s3.rip + 3#64) := by
    dsimp only [s4]; simp [X86.step, hstop3, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem]
  have hlive4 : s4.ms = none := by rw [hs4_eq]; exact hlive3
  have hmem4 : s4.mem = s.mem := by rw [hs4_eq]; exact hmem3
  have hrsi4 : s4.regs.get .rsi = s.regs.get .rsi := by rw [hs4_eq, Cpu.setRip_regs, Cpu.setFlags_regs]; exact hrsi3
  have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp := by rw [hs4_eq, Cpu.setRip_regs, Cpu.setFlags_regs]; exact hrsp3
  have hpc4 : s4.rip = c3Base + BitVec.ofNat 64 5 := by
    rw [hs4_eq]; simp only [Cpu.setRip_rip, hpc3, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload3_4 : bytesLoaded c3Bytes c3Base s4.mem := by rw [hmem4]; exact hload3
  have hf4 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s4 = some c3_5 := by
    rw [hAtC3 s4 5 (by decide) hpc4]
    exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s4 5 c3_5 hload3_4 hpc4 c3InstrAt_5 (by decide)
  let s5 := X86.step c3_5 s4
  have hstop4 : s4.stopped = false := by simp [Cpu.stopped, hlive4]
  have hs5_eq : s5 =
      (s4.setReg .b .rax (if Cc.eval .e s4.flags then 1#64 else 0#64)).setRip (s4.rip + 3#64) := by
    dsimp only [s5]; simp [X86.step, hstop4, Op.lockIllegal, Cpu.writeOperand]
  have hlive5 : s5.ms = none := by rw [hs5_eq]; exact hlive4
  have hmem5 : s5.mem = s.mem := by rw [hs5_eq]; exact hmem4
  have hrsi5 : s5.regs.get .rsi = s.regs.get .rsi := by
    rw [hs5_eq, Cpu.setRip_regs]; simp only [Cpu.setReg]; rw [Regs.get_set_ne _ .rax _ _ (by decide), hrsi4]
  have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp := by
    rw [hs5_eq, Cpu.setRip_regs]; simp only [Cpu.setReg]; rw [Regs.get_set_ne _ .rax _ _ (by decide), hrsp4]
  have hrax5 : s5.regs.get .rax =
      if s.mem.read (s.regs.get .rdi + 48#64) == 2#8 then 1#64 else 0#64 := by
    have hrax4 : s4.regs.get .rax = 0#64 := by
      rw [hs4_eq, Cpu.setRip_regs, Cpu.setFlags_regs]; exact hs3.2.2.2.2.1
    rw [hs5_eq, Cpu.setRip_regs]
    simp only [Cpu.setReg, Bool.false_eq_true, ↓reduceIte, Regs.get_set_same, hrax4]
    have hreadb : s3.mem.readSize .b (s.regs.get .rdi + 48#64) =
        (s.mem.read (s.regs.get .rdi + 48#64)).zeroExtend 64 := by
      rw [hmem3]; simp [Mem.readSize, Mem.readN]
    have hzf : Cc.eval .e s4.flags = (s.mem.read (s.regs.get .rdi + 48#64) == 2#8) := by
      rw [hs4_eq, Cpu.setRip_flags, Cpu.setFlags_flags]
      simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, hrdi3, hreadb]
      have htr : Value.trunc .b 2#64 = 2#64 := by decide
      rw [htr]
      have hsub : ∀ x : BitVec 8, (Value.trunc .b (Value.trunc .b (x.zeroExtend 64 - 2#64)) == 0#64) = (x == 2#8) := by decide
      exact hsub (s.mem.read (s.regs.get .rdi + 48#64))
    rw [hzf]
    by_cases hb : s.mem.read (s.regs.get .rdi + 48#64) == 2#8 <;> simp [hb] <;> decide
  have hpc5 : s5.rip = c3Base + BitVec.ofNat 64 8 := by
    rw [hs5_eq]; simp only [Cpu.setRip_rip, hpc4, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload3_5 : bytesLoaded c3Bytes c3Base s5.mem := by rw [hmem5]; exact hload3
  have hf5 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s5 = some c3_8 := by
    rw [hAtC3 s5 8 (by decide) hpc5]
    exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s5 8 c3_8 hload3_5 hpc5 c3InstrAt_8 (by decide)
  let s6 := X86.step c3_8 s5
  have hs6 := step_mov_store_mem s5 .rsi 0#64 .rax 3 hlive5
  have hlive6 : s6.ms = none := hs6.1
  have hmem6 : s6.mem = s.mem.writeN (addr outAddr) (s5.regs.get .rax) 8 := by
    have hs6m := hs6.2.1; dsimp only [s6] at hs6m ⊢; rw [hs6m, hrsi5, hrsi, BitVec.add_zero, hmem5]
  have hrsp6 : s6.regs.get .rsp = s.regs.get .rsp := by
    have hs6r := hs6.2.2.2.2; dsimp only [s6] at hs6r ⊢; rw [hs6r, hrsp5]
  have hpc6 : s6.rip = c3Base + BitVec.ofNat 64 11 := by
    have hs6p := hs6.2.2.1; dsimp only [s6] at hs6p ⊢; rw [hs6p, hpc5, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload3_6 : bytesLoaded c3Bytes c3Base s6.mem := by
    rw [hmem6]
    exact writeN_preserves_bytesLoaded hfitOut hload3 (fun k hk => hdisjOut k (by simpa [c3Bytes_size] using hk))
  have hf6 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s6 = some c3_11 := by
    rw [hAtC3 s6 11 (by decide) hpc6]
    exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s6 11 c3_11 hload3_6 hpc6 c3InstrAt_11 (by decide)
  let s7 := X86.step c3_11 s6
  have hs7 := step_xor_d_self s6 .rax 2 hlive6
  have hlive7 : s7.ms = none := hs7.1
  have hmem7 : s7.mem = s6.mem := hs7.2.1
  have hrsp7 : s7.regs.get .rsp = s.regs.get .rsp := by
    rw [hs7.2.2.2.2.2 .rsp (by decide), hrsp6]
  have hpc7 : s7.rip = c3Base + BitVec.ofNat 64 13 := by
    rw [hs7.2.2.1, hpc6, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload3_7 : bytesLoaded c3Bytes c3Base s7.mem := by rw [hmem7]; exact hload3_6
  have hcanon7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
    rw [hmem7, hmem6, hrsp7, readN_writeN_outside_eq _ _ outAddr hfitOut _ hdisjStack]
    exact hcanonRet
  have hf7 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s7 = some c3_13 := by
    rw [hAtC3 s7 13 (by decide) hpc7]
    exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s7 13 c3_13 hload3_7 hpc7 c3InstrAt_13 (by decide)
  let f := X86.step c3_13 s7
  have hsf := step_ret s7 hlive7 hcanon7
  have hrun : Run (c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base) s
      [(s.rip, j0), (s1.rip, j1), (s2.rip, c3_0), (s3.rip, c3_2),
       (s4.rip, c3_5), (s5.rip, c3_8), (s6.rip, c3_11), (s7.rip, c3_13)] f :=
    .step hlive hf0 (.step hlive1 hf1 (.step hlive2 hf2 (.step hlive3 hf3
      (.step hlive4 hf4 (.step hlive5 hf5 (.step hlive6 hf6 (.step hlive7 hf7 (.nil f))))))))
  have hobs : observe s [j0, j1, c3_0, c3_2, c3_5, c3_8, c3_11, c3_13] =
      [(s, j0), (s1, j1), (s2, c3_0), (s3, c3_2), (s4, c3_5), (s5, c3_8), (s6, c3_11), (s7, c3_13)] := rfl
  have ha0 : accessOf j0 s = [] := rfl
  have ha1 : accessOf j1 s1 = [] := by rw [hj1_eq]; rfl
  have ha2 : accessOf c3_0 s2 = [] := rfl
  have ha3 : accessOf c3_2 s3 = [⟨false, s3.regs.get .rdi, 1⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have ha4 : accessOf c3_5 s4 = [] := rfl
  have ha5 : accessOf c3_8 s5 = [⟨true, s5.regs.get .rsi, 8⟩] := by simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have ha6 : accessOf c3_11 s6 = [] := rfl
  have ha7 : accessOf c3_13 s7 = [⟨false, s7.regs.get .rsp, 8⟩] := rfl
  refine ⟨f, _, hrun, (by rw [hj1_eq]; rfl), hsf.1, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hsf.2.2.1, hmem7, hmem6, hrsp7, readN_writeN_outside_eq _ _ outAddr hfitOut _ hdisjStack]
  · rw [hsf.2.2.2.2.1, hrsp7]
  · intro g hga hgdi hgr
    have h1 : f.regs.get g = s7.regs.get g := hsf.2.2.2.2.2 g hgr
    have h2 : s7.regs.get g = s6.regs.get g := hs7.2.2.2.2.2 g hga
    have h3 : s6.regs.get g = s5.regs.get g := by have hs6r := hs6.2.2.2.2; dsimp only [s6] at hs6r ⊢; rw [hs6r]
    have h4 : s5.regs.get g = s4.regs.get g := by
      rw [hs5_eq, Cpu.setRip_regs]; simp [Cpu.setReg]; exact Regs.get_set_ne _ _ _ _ hga.symm
    have h5 : s4.regs.get g = s3.regs.get g := by rw [hs4_eq, Cpu.setRip_regs, Cpu.setFlags_regs]
    have h6 : s3.regs.get g = s2.regs.get g := hs3.2.2.2.2.2 g hga
    have h7 : s2.regs.get g = s1.regs.get g := by rw [hs2_eq, Cpu.setRip_regs]
    have h8 : s1.regs.get g = s.regs.get g := by
      rw [hs1_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ hgdi, Cpu.setFlags_regs]
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
  · rw [hsf.2.1, hmem7, hmem6, hrax5]
  · simp only [List.map_cons, List.map_nil, hobs, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, hrdi3, hrsp7]
    rfl
  · simp only [List.map_cons, List.map_nil, hobs, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, hrsi5]
    rfl
  · intro x hx; simp only [List.map_cons, List.map_nil] at hx; rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [hj1_eq]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · intro x hx; simp only [List.map_cons, List.map_nil] at hx; rw [hobs] at hx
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

private theorem val_add13_5_disp (b c : Val) : b + 13#64 + 5#64 + (c - (b + 18#64)) = c := by bv_omega
private theorem val_add36_10 (b : Val) : b + 36#64 + 10#64 = b + 46#64 := by bv_omega
private theorem val_add34_12 (b : Val) : b + 34#64 + 2#64 + 10#64 = b + 46#64 := by bv_omega
private theorem val_add18_5_disp (b c : Val) : b + 18#64 + 5#64 + (c - (b + 23#64)) = c := by bv_omega
private theorem val_add42_5_disp (b c : Val) : b + 42#64 + 5#64 + (c - (b + 47#64)) = c := by bv_omega
private theorem val_add31_2_19 (b : Val) : b + 31#64 + 2#64 + 0x13#64 = b + 52#64 := by bv_omega
private theorem readSize_q_writeN_addr (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    (mem.writeN (addr a) v 8).readSize .q (addr a) = v := by
  unfold Fits at hfit
  exact readSize_q_writeN_self mem (addr a) v (by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]; omega)
private theorem val_within_sub48_j (rsp : Val) (hge : 48 ≤ rsp.toNat) (j : Nat) (hj : j < 8) :
    Within (rsp - 48#64).toNat 56 (rsp - 48#64 + BitVec.ofNat 64 j) := by
  unfold Within; bv_omega
private theorem val_within_rsp_sub48 (rsp p : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (j : Nat) (hj : j < 8) (hp : p = rsp + BitVec.ofNat 64 j) :
    Within (rsp - 48#64).toNat 56 p := by
  subst hp; unfold Within; bv_omega
private theorem val_sub24_add8 (rsp : Val) : rsp - 24#64 + 8#64 = rsp - 16#64 := by bv_omega
private theorem val_sub24_add24 (rsp : Val) : rsp - 24#64 + 24#64 = rsp := by bv_omega
private theorem val_sub32_add8 (rsp : Val) : rsp - 32#64 + 8#64 = rsp - 24#64 := by bv_omega
private theorem val_sub24_sub8 (rsp : Val) : rsp - 24#64 - 8#64 = rsp - 32#64 := by bv_omega
private theorem val_sub40_add8 (rsp : Val) : rsp - 40#64 + 8#64 = rsp - 32#64 := by bv_omega
private theorem val_sub40_add16 (rsp : Val) : rsp - 40#64 + 16#64 = rsp - 24#64 := by bv_omega
private theorem val_sub40_add40 (rsp : Val) : rsp - 40#64 + 40#64 = rsp := by bv_omega
private theorem val_sub48_add8 (rsp : Val) : rsp - 48#64 + 8#64 = rsp - 40#64 := by bv_omega
private theorem val_sub40_sub8 (rsp : Val) : rsp - 40#64 - 8#64 = rsp - 48#64 := by bv_omega
private theorem val_disj_sub_self (rsp : Val) (a b : Nat) (hge : 48 ≤ rsp.toNat)
    (ha8 : 8 ≤ a) (ha48 : a ≤ 48) (hb8 : 8 ≤ b) (hb48 : b ≤ 48)
    (hdiff : a + 8 ≤ b ∨ b + 8 ≤ a) (j : Nat) (hj : j < 8) :
    ¬Within (rsp - BitVec.ofNat 64 a).toNat 8 (rsp - BitVec.ofNat 64 b + BitVec.ofNat 64 j) := by
  intro hw; unfold Within at hw; bv_omega
private theorem val_disj_sub_rsp (rsp : Val) (a : Nat) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (ha8 : 8 ≤ a) (ha48 : a ≤ 48) (j : Nat) (hj : j < 8) :
    ¬Within (rsp - BitVec.ofNat 64 a).toNat 8 (rsp + BitVec.ofNat 64 j) := by
  intro hw; unfold Within at hw; bv_omega
private theorem val_sub_fits (rsp : Val) (a : Nat) (hge : 48 ≤ rsp.toNat) (ha8 : 8 ≤ a) (ha48 : a ≤ 48) :
    Fits (rsp - BitVec.ofNat 64 a).toNat 8 := by
  unfold Fits; bv_omega
private theorem val_sub_fits40 (rsp : Val) (a : Nat) (hge : 40 ≤ rsp.toNat) (ha8 : 8 ≤ a) (ha32 : a ≤ 32) :
    Fits (rsp - BitVec.ofNat 64 a).toNat 8 := by
  unfold Fits; bv_omega
private theorem val_disj_sub_self40 (rsp : Val) (a b : Nat) (hge : 40 ≤ rsp.toNat)
    (ha8 : 8 ≤ a) (ha32 : a ≤ 32) (hb8 : 8 ≤ b) (hb32 : b ≤ 32)
    (hdiff : a + 8 ≤ b ∨ b + 8 ≤ a) (j : Nat) (hj : j < 8) :
    ¬Within (rsp - BitVec.ofNat 64 a).toNat 8 (rsp - BitVec.ofNat 64 b + BitVec.ofNat 64 j) := by
  intro hw; unfold Within at hw; bv_omega
private theorem val_disj_sub_rsp40 (rsp : Val) (a : Nat) (hge : 40 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (ha8 : 8 ≤ a) (ha32 : a ≤ 32) (j : Nat) (hj : j < 8) :
    ¬Within (rsp - BitVec.ofNat 64 a).toNat 8 (rsp + BitVec.ofNat 64 j) := by
  intro hw; unfold Within at hw; bv_omega
private theorem val_within_rsp_sub32 (rsp p : Val) (hge : 40 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (j : Nat) (hj : j < 8) (hp : p = rsp + BitVec.ofNat 64 j) :
    Within (rsp - 32#64).toNat 40 p := by
  subst hp; unfold Within; bv_omega
private theorem val_within_rsp_sub (rsp p : Val) (k : Nat) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hk : k ≤ 48) (j : Nat) (hj : j < 8) (hp : p = rsp + BitVec.ofNat 64 j) :
    Within (rsp - BitVec.ofNat 64 k).toNat (k + 8) p := by
  subst hp; unfold Within; bv_omega

private theorem within_sub_40 (rsp p : Val) (k : Nat) (hk8 : 8 ≤ k) (hk32 : k ≤ 32)
    (hge : 40 ≤ rsp.toNat) (hw : Within (rsp - BitVec.ofNat 64 k).toNat 8 p) :
    Within (rsp - 32#64).toNat 40 p := by
  unfold Within at hw ⊢; bv_omega

private theorem within_sub_56 (rsp p : Val) (k : Nat) (hk8 : 8 ≤ k) (hk48 : k ≤ 48)
    (hge : 48 ≤ rsp.toNat) (hw : Within (rsp - BitVec.ofNat 64 k).toNat 8 p) :
    Within (rsp - 48#64).toNat 56 p := by
  unfold Within at hw ⊢; bv_omega

private abbrev g0 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 24#64), 4⟩
private abbrev g4 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 0#64 }) (.reg .rsi false), 4⟩
private abbrev g8 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 8#64 }, 5⟩
private abbrev gd (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev g12 : Instr := ⟨.mov .q (.reg .rax false) (.imm 0x773594000#64), 10⟩
private abbrev g1c : Instr := ⟨.bin .cmp .q (.mem { base := some .rsp, disp := 8#64 }) (.imm 0#64), 6⟩
private abbrev g22 : Instr := ⟨.jcc .e 10#64, 2⟩
private abbrev g24 : Instr := ⟨.mov .q (.reg .rax false) (.imm 0x1dcd6500000#64), 10⟩
private abbrev g2e : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp, disp := 0#64 }), 4⟩
private abbrev g32 : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 0#64 }) (.reg .rax false), 3⟩
private abbrev g35 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev g37 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 24#64), 4⟩
private abbrev g3b : Instr := ⟨.ret, 1⟩

private theorem run_gmb_tail {gmbEnv : Contract.Env} {c2Base : Val}
    {outAddr : Nat} {rsp0 : Val} {mem0 : Mem} {s st : Cpu}
    (hGmbFetch : ∀ st ins, fetchAt (gmbLinkedBytes (c2Base - (gmbEnv.base + 18#64)))
      (gmbInstrAt (c2Base - (gmbEnv.base + 18#64))) gmbEnv.base st = some ins → gmbEnv.fetch st = some ins)
    (hload0_fc2 : bytesLoaded (gmbLinkedBytes (c2Base - (gmbEnv.base + 18#64))) gmbEnv.base st.mem)
    (hst_live : st.ms = none)
    (hst_pc : st.rip = gmbEnv.base + BitVec.ofNat 64 46)
    (hst_rsp : st.regs.get .rsp = rsp0 - 24#64)
    (hst_mem : st.mem =
      ((mem0.writeN (rsp0 - 24#64) (addr outAddr) 8).writeN (rsp0 - 32#64) (gmbEnv.base + 18#64) 8).writeN
        (addr (rsp0 - 16#64).toNat) (if mem0.read (s.regs.get .rdi + 48#64) == 2#8 then 1#64 else 0#64) 8)
    (hfitOut : Fits outAddr 8)
    (hrsp_ge : 40 ≤ rsp0.toNat)
    (hrsp_le : rsp0.toNat ≤ 2 ^ 64 - 8)
    (hDisjOutCode : ∀ k < 60, ¬Within outAddr 8 (gmbEnv.base + BitVec.ofNat 64 k))
    (hDisjOutStack : ∀ p, Within (rsp0 - 32#64).toNat 40 p → ¬Within outAddr 8 p)
    (hcanonRet : canonical (mem0.readSize .q rsp0) = true) :
    ∃ f trT, Run gmbEnv.fetch st trT f ∧ closes 0 trT = true ∧
      f.ms = none ∧ trT.length = 5 ∧
      (accessList (observe st (trT.map Prod.snd))).filter (·.write == false) =
        [⟨false, rsp0 - 24#64, 8⟩, ⟨false, rsp0, 8⟩] ∧
      (accessList (observe st (trT.map Prod.snd))).filter (·.write == true) =
        [⟨true, addr outAddr, 8⟩] ∧
      calls gmbEnv (observe st (trT.map Prod.snd)) = [] ∧
      (∀ x ∈ observe st (trT.map Prod.snd),
        x.1.regs.get .rsp = rsp0 ∨ x.1.regs.get .rsp = rsp0 - 24#64) := by
  let disp := c2Base - (gmbEnv.base + 18#64)
  have hfit16 : Fits (rsp0 - 16#64).toNat 8 := val_sub_fits40 rsp0 16 hrsp_ge (by decide) (by decide)
  have hfit24 : Fits (rsp0 - 24#64).toNat 8 := val_sub_fits40 rsp0 24 hrsp_ge (by decide) (by decide)
  have hfit32 : Fits (rsp0 - 32#64).toNat 8 := val_sub_fits40 rsp0 32 hrsp_ge (by decide) (by decide)
  have hfst : gmbEnv.fetch st = some g2e := hGmbFetch st g2e
    (fetchAt_of_loaded _ _ gmbEnv.base st 46 g2e hload0_fc2 hst_pc rfl (by rw [gmbLinkedBytes_size]; decide))
  obtain ⟨q1, hq1_eq⟩ : ∃ q1 : Cpu, q1 = X86.step g2e st := ⟨_, rfl⟩
  have hq1 := step_mov_load_mem st .rsi .rsp 0#64 4 hst_live
  rw [← hq1_eq] at hq1
  have hlive_q1 : q1.ms = none := hq1.1
  have hmem_q1 : q1.mem = st.mem := hq1.2.1
  have hrsp_q1 : q1.regs.get .rsp = rsp0 - 24#64 := by rw [hq1.2.2.2.2.2 .rsp (by decide), hst_rsp]
  have hrsi_q1 : q1.regs.get .rsi = addr outAddr := by
    rw [hq1.2.2.2.2.1, hst_rsp, BitVec.add_zero, hst_mem]
    have h16d : ∀ j < 8, ¬Within (rsp0 - 16#64).toNat 8 (rsp0 - 24#64 + BitVec.ofNat 64 j) :=
      fun j hj => val_disj_sub_self40 rsp0 16 24 hrsp_ge (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide)) j hj
    have h32d : ∀ j < 8, ¬Within (rsp0 - 32#64).toNat 8 (rsp0 - 24#64 + BitVec.ofNat 64 j) :=
      fun j hj => val_disj_sub_self40 rsp0 32 24 hrsp_ge (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide)) j hj
    rw [readN_writeN_outside_eq _ _ _ hfit16 _ h16d]
    rw [← addr_self (rsp0 - 32#64), readN_writeN_outside_eq _ _ _ hfit32 _ h32d]
    rw [← addr_self (rsp0 - 24#64), readSize_q_writeN_self _ _ _ (by rw [addr_self]; exact hfit24)]
  have hpc_q1 : q1.rip = gmbEnv.base + BitVec.ofNat 64 50 := by
    rw [hq1.2.2.1, hst_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_q1 : bytesLoaded (gmbLinkedBytes disp) gmbEnv.base q1.mem := by rw [hmem_q1]; exact hload0_fc2
  have hfq1 : gmbEnv.fetch q1 = some g32 := hGmbFetch q1 g32
    (fetchAt_of_loaded _ _ gmbEnv.base q1 50 g32 hload0_q1 hpc_q1 rfl (by rw [gmbLinkedBytes_size]; decide))
  obtain ⟨q2, hq2_eq⟩ : ∃ q2 : Cpu, q2 = X86.step g32 q1 := ⟨_, rfl⟩
  have hq2 := step_mov_store_mem q1 .rsi 0#64 .rax 3 hlive_q1
  rw [← hq2_eq] at hq2
  have hlive_q2 : q2.ms = none := hq2.1
  have hmem_q2 : q2.mem = st.mem.writeN (addr outAddr) (q1.regs.get .rax) 8 := by
    rw [hq2.2.1, hrsi_q1, BitVec.add_zero, hmem_q1]
  have hrsp_q2 : q2.regs.get .rsp = rsp0 - 24#64 := by rw [hq2.2.2.2.2, hrsp_q1]
  have hpc_q2 : q2.rip = gmbEnv.base + BitVec.ofNat 64 53 := by
    rw [hq2.2.2.1, hpc_q1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_q2 : bytesLoaded (gmbLinkedBytes disp) gmbEnv.base q2.mem := by
    rw [hmem_q2]
    exact writeN_preserves_bytesLoaded hfitOut hload0_fc2 (fun k hk => hDisjOutCode k (by rw [gmbLinkedBytes_size] at hk; exact hk))
  have hfq2 : gmbEnv.fetch q2 = some g35 := hGmbFetch q2 g35
    (fetchAt_of_loaded _ _ gmbEnv.base q2 53 g35 hload0_q2 hpc_q2 rfl (by rw [gmbLinkedBytes_size]; decide))
  obtain ⟨q3, hq3_eq⟩ : ∃ q3 : Cpu, q3 = X86.step g35 q2 := ⟨_, rfl⟩
  have hq3 := step_xor_d_self q2 .rax 2 hlive_q2
  rw [← hq3_eq] at hq3
  have hlive_q3 : q3.ms = none := hq3.1
  have hmem_q3 : q3.mem = q2.mem := hq3.2.1
  have hrsp_q3 : q3.regs.get .rsp = rsp0 - 24#64 := by rw [hq3.2.2.2.2.2 .rsp (by decide), hrsp_q2]
  have hpc_q3 : q3.rip = gmbEnv.base + BitVec.ofNat 64 55 := by
    rw [hq3.2.2.1, hpc_q2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_q3 : bytesLoaded (gmbLinkedBytes disp) gmbEnv.base q3.mem := by rw [hmem_q3]; exact hload0_q2
  have hfq3 : gmbEnv.fetch q3 = some g37 := hGmbFetch q3 g37
    (fetchAt_of_loaded _ _ gmbEnv.base q3 55 g37 hload0_q3 hpc_q3 rfl (by rw [gmbLinkedBytes_size]; decide))
  obtain ⟨q4, hq4_eq⟩ : ∃ q4 : Cpu, q4 = X86.step g37 q3 := ⟨_, rfl⟩
  have hq4 := step_add_rsp q3 24#64 4 hlive_q3
  rw [← hq4_eq] at hq4
  have hlive_q4 : q4.ms = none := hq4.1
  have hmem_q4 : q4.mem = q2.mem := hq4.2.1.trans hmem_q3
  have hrsp_q4 : q4.regs.get .rsp = rsp0 := by rw [hq4.2.2.2.2.1, hrsp_q3]; exact val_sub24_add24 _
  have hpc_q4 : q4.rip = gmbEnv.base + BitVec.ofNat 64 59 := by
    rw [hq4.2.2.1, hpc_q3, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_q4 : bytesLoaded (gmbLinkedBytes disp) gmbEnv.base q4.mem := by rw [hmem_q4]; exact hload0_q2
  have hfq4 : gmbEnv.fetch q4 = some g3b := hGmbFetch q4 g3b
    (fetchAt_of_loaded _ _ gmbEnv.base q4 59 g3b hload0_q4 hpc_q4 rfl (by rw [gmbLinkedBytes_size]; decide))
  have hdisjOut_rsp : ∀ j < 8, ¬Within outAddr 8 (rsp0 + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hDisjOutStack _ (val_within_rsp_sub32 rsp0 _ hrsp_ge hrsp_le j hj rfl) hw
  have hdisj16_rsp : ∀ j < 8, ¬Within (rsp0 - 16#64).toNat 8 (rsp0 + BitVec.ofNat 64 j) :=
    val_disj_sub_rsp40 _ 16 hrsp_ge hrsp_le (by decide) (by decide)
  have hdisj32_rsp : ∀ j < 8, ¬Within (rsp0 - 32#64).toNat 8 (rsp0 + BitVec.ofNat 64 j) :=
    val_disj_sub_rsp40 _ 32 hrsp_ge hrsp_le (by decide) (by decide)
  have hdisj24_rsp : ∀ j < 8, ¬Within (rsp0 - 24#64).toNat 8 (rsp0 + BitVec.ofNat 64 j) :=
    val_disj_sub_rsp40 _ 24 hrsp_ge hrsp_le (by decide) (by decide)
  have hcanon_q4 : canonical (q4.mem.readSize .q (q4.regs.get .rsp)) = true := by
    rw [hrsp_q4, hmem_q4, hmem_q2, readN_writeN_outside_eq _ _ outAddr hfitOut _ hdisjOut_rsp, hst_mem]
    rw [readN_writeN_outside_eq _ _ _ hfit16 _ hdisj16_rsp]
    rw [← addr_self (rsp0 - 32#64), readN_writeN_outside_eq _ _ _ hfit32 _ hdisj32_rsp]
    rw [← addr_self (rsp0 - 24#64), readN_writeN_outside_eq _ _ _ hfit24 _ hdisj24_rsp]
    exact hcanonRet
  let f := X86.step g3b q4
  have hsf := step_ret q4 hlive_q4 hcanon_q4
  have hrunT : Run gmbEnv.fetch st [(st.rip, g2e), (q1.rip, g32), (q2.rip, g35), (q3.rip, g37), (q4.rip, g3b)] f :=
    .step hst_live hfst (hq1_eq ▸ .step hlive_q1 hfq1 (hq2_eq ▸ .step hlive_q2 hfq2
      (hq3_eq ▸ .step hlive_q3 hfq3 (hq4_eq ▸ .step hlive_q4 hfq4 (.nil f)))))
  have hobsT : observe st [g2e, g32, g35, g37, g3b] = [(st, g2e), (q1, g32), (q2, g35), (q3, g37), (q4, g3b)] := by
    simp [observe, hq1_eq, hq2_eq, hq3_eq, hq4_eq]
  have hq_r0 : accessOf g2e st = [⟨false, st.regs.get .rsp, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have hq_r1 : accessOf g32 q1 = [⟨true, q1.regs.get .rsi, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have hq_r2 : accessOf g35 q2 = [] := rfl
  have hq_r3 : accessOf g37 q3 = [] := rfl
  have hq_r4 : accessOf g3b q4 = [⟨false, q4.regs.get .rsp, 8⟩] := rfl
  refine ⟨f, _, hrunT, rfl, hsf.1, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, hobsT, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hq_r0, hq_r1, hq_r2, hq_r3, hq_r4, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, hst_rsp, hrsp_q4]; rfl
  · simp only [List.map_cons, List.map_nil, hobsT, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hq_r0, hq_r1, hq_r2, hq_r3, hq_r4, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, hrsi_q1]; rfl
  · simp only [calls, List.map_cons, List.map_nil, hobsT, List.filterMap_cons, List.filterMap_nil]
    simp [callName]
  · intro x hx; simp only [List.map_cons, List.map_nil, hobsT, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr hst_rsp
    · exact Or.inr hrsp_q1
    · exact Or.inr hrsp_q2
    · exact Or.inr hrsp_q3
    · exact Or.inl hrsp_q4

private theorem run_gmb_fwd_core {gmbEnv : Contract.Env} {c2Base c3Base : Val}
    {c2Bytes : ByteArray} {c2InstrAt : Nat → Option Instr} {j1 : Instr} {outAddr : Nat} {s : Cpu}
    (hc2sz : c2Bytes.size = j1.len + 4)
    (hc2le : c2Bytes.size ≤ 9)
    (hc2i0 : c2InstrAt 0 = some ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩)
    (hc2i4 : c2InstrAt 4 = some j1)
    (hc2lt : ∀ n i, c2InstrAt n = some i → n < c2Bytes.size)
    (hj1 : ∃ disp, j1 = ⟨.jmp (.rel disp), j1.len⟩ ∧
      c2Base + 4#64 + BitVec.ofNat 64 j1.len + disp = c3Base)
    (hDisj02 : ∀ p, (p - gmbEnv.base).toNat < gmbBytes.size → ¬((p - c2Base).toNat < c2Bytes.size))
    (hDisj03 : ∀ p, (p - gmbEnv.base).toNat < gmbBytes.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (hDisj23 : ∀ p, (p - c2Base).toNat < c2Bytes.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (hFetch : gmbEnv.fetch = gmbCombinedFetch (gmbLinkedBytes (c2Base - (gmbEnv.base + 18#64)))
      (gmbInstrAt (c2Base - (gmbEnv.base + 18#64))) gmbEnv.base
      (c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base))
    (hload0 : bytesLoaded (gmbLinkedBytes (c2Base - (gmbEnv.base + 18#64))) gmbEnv.base s.mem)
    (hload2 : bytesLoaded c2Bytes c2Base s.mem)
    (hload3 : bytesLoaded c3Bytes c3Base s.mem)
    (hlive : s.ms = none)
    (hpc : s.rip = gmbEnv.base)
    (hrsi : s.regs.get .rsi = addr outAddr)
    (hfitOut : Fits outAddr 8)
    (hrsp_ge : 40 ≤ (s.regs.get .rsp).toNat)
    (hrsp_le : (s.regs.get .rsp).toNat ≤ 2 ^ 64 - 8)
    (hStackNoCode : ∀ p, Within (s.regs.get .rsp - 32#64).toNat 40 p → ¬((p - gmbEnv.base).toNat < gmbBytes.size))
    (hStackNoC2 : ∀ p, Within (s.regs.get .rsp - 32#64).toNat 40 p → ¬((p - c2Base).toNat < c2Bytes.size))
    (hStackNoC3 : ∀ p, Within (s.regs.get .rsp - 32#64).toNat 40 p → ¬((p - c3Base).toNat < c3Bytes.size))
    (hDisjOutCode : ∀ k < 60, ¬Within outAddr 8 (gmbEnv.base + BitVec.ofNat 64 k))
    (hDisjOutStack : ∀ p, Within (s.regs.get .rsp - 32#64).toNat 40 p → ¬Within outAddr 8 p)
    (hDisjRdi48 : ¬Within (s.regs.get .rsp - 32#64).toNat 40 (s.regs.get .rdi + 48#64))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hCalleeName : gmbEnv.calleeName c2Base = "lantern_has_compounding_withdrawal_credential") :
    ∃ f tr, Run gmbEnv.fetch s tr f ∧ closes 0 tr = true ∧
      f.ms = none ∧
      tr.length = (if s.mem.read (s.regs.get .rdi + 48#64) == 2#8 then 21 else 20) ∧
      (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
        [⟨false, s.regs.get .rdi + 48#64, 1⟩, ⟨false, s.regs.get .rsp - 32#64, 8⟩,
         ⟨false, s.regs.get .rsp - 16#64, 8⟩, ⟨false, s.regs.get .rsp - 24#64, 8⟩,
         ⟨false, s.regs.get .rsp, 8⟩] ∧
      (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) =
        [⟨true, s.regs.get .rsp - 24#64, 8⟩, ⟨true, s.regs.get .rsp - 32#64, 8⟩,
         ⟨true, s.regs.get .rsp - 16#64, 8⟩, ⟨true, s.regs.get .rsi, 8⟩] ∧
      calls gmbEnv (observe s (tr.map Prod.snd)) =
        ["lantern_has_compounding_withdrawal_credential"] ∧
      (∀ x ∈ observe s (tr.map Prod.snd),
        x.1.regs.get .rsp = s.regs.get .rsp ∨
        x.1.regs.get .rsp = s.regs.get .rsp - 24#64 ∨
        x.1.regs.get .rsp = s.regs.get .rsp - 32#64) := by
  let disp := c2Base - (gmbEnv.base + 18#64)
  have hGmbFetch : ∀ st ins, fetchAt (gmbLinkedBytes disp) (gmbInstrAt disp) gmbEnv.base st = some ins →
      gmbEnv.fetch st = some ins := by
    intro st ins hf; rw [hFetch]; unfold gmbCombinedFetch Lantern.X86_64.lantern_get_max_effective_balance.combinedFetch; rw [hf]
  have hC2Agree : ∀ st ins, c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base st = some ins →
      gmbEnv.fetch st = some ins := by
    intro st ins hf
    have hc2_or_c3 : (st.rip - c2Base).toNat < c2Bytes.size ∨ (st.rip - c3Base).toNat < c3Bytes.size := by
      unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch fetchAt at hf
      dsimp only at hf
      cases h1 : c2InstrAt (st.rip - c2Base).toNat with
      | some i1 => left; exact hc2lt _ _ h1
      | none =>
        rw [h1] at hf; dsimp only [c3InstrAt] at hf ⊢
        cases h2 : Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt (st.rip - c3Base).toNat with
        | some i2 => right; exact c3InstrAt_lt h2
        | none => rw [h2] at hf; simp at hf
    have hnone0 : fetchAt (gmbLinkedBytes disp) (gmbInstrAt disp) gmbEnv.base st = none := by
      unfold fetchAt; dsimp only
      cases h0 : gmbInstrAt disp (st.rip - gmbEnv.base).toNat with
      | none => simp
      | some ins0 =>
        exfalso
        have hlt0 : (st.rip - gmbEnv.base).toNat < gmbBytes.size := by
          have : (st.rip - gmbEnv.base).toNat < 60 := by
            by_cases hl : (st.rip - gmbEnv.base).toNat < 60
            · exact hl
            · exfalso; obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hl)
              rw [hm] at h0; simp [gmbInstrAt, Lantern.X86_64.lantern_get_max_effective_balance.instrAt] at h0
          rw [gmbBytes_size]; exact this
        rcases hc2_or_c3 with h2 | h3
        · exact hDisj02 st.rip hlt0 h2
        · exact hDisj03 st.rip hlt0 h3
    rw [hFetch]; unfold gmbCombinedFetch Lantern.X86_64.lantern_get_max_effective_balance.combinedFetch
    rw [hnone0]; exact hf
  have hpc0 : s.rip = gmbEnv.base + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : gmbEnv.fetch s = some g0 := hGmbFetch s g0
    (fetchAt_of_loaded _ _ gmbEnv.base s 0 g0 hload0 hpc0 rfl (by rw [gmbLinkedBytes_size]; decide))
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step g0 s := ⟨_, rfl⟩
  have hs1 := step_sub_rsp s 24#64 4 hlive
  rw [← hs1_eq] at hs1
  have hlive1 : s1.ms = none := hs1.1
  have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp - 24#64 := hs1.2.2.2.2.1
  have hpc1 : s1.rip = gmbEnv.base + BitVec.ofNat 64 4 := by
    rw [hs1.2.2.1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_1 : bytesLoaded (gmbLinkedBytes disp) gmbEnv.base s1.mem := by rw [hs1.2.1]; exact hload0
  have hf1 : gmbEnv.fetch s1 = some g4 := hGmbFetch s1 g4
    (fetchAt_of_loaded _ _ gmbEnv.base s1 4 g4 hload0_1 hpc1 rfl (by rw [gmbLinkedBytes_size]; decide))
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step g4 s1 := ⟨_, rfl⟩
  have hs2 := step_mov_store_mem s1 .rsp 0#64 .rsi 4 hlive1
  rw [← hs2_eq] at hs2
  have hlive2 : s2.ms = none := hs2.1
  have hfit24 : Fits (s.regs.get .rsp - 24#64).toNat 8 := val_sub_fits40 _ 24 hrsp_ge (by decide) (by decide)
  have hmem2 : s2.mem = s.mem.writeN (s.regs.get .rsp - 24#64) (s.regs.get .rsi) 8 := by
    rw [hs2.2.1, hrsp1, BitVec.add_zero, hs1.2.2.2.2.2 .rsi (by decide), hs1.2.1]
  have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp - 24#64 := by rw [hs2.2.2.2.2, hrsp1]
  have hpc2 : s2.rip = gmbEnv.base + BitVec.ofNat 64 8 := by
    rw [hs2.2.2.1, hpc1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hdisj24_gmb : ∀ k < (gmbLinkedBytes disp).size,
      ¬Within (s.regs.get .rsp - 24#64).toNat 8 (gmbEnv.base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [gmbLinkedBytes_size] at hk
    apply hStackNoCode _ (within_sub_40 _ _ 24 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), gmbBytes_size]; exact hk
  have hload0_2 : bytesLoaded (gmbLinkedBytes disp) gmbEnv.base s2.mem := by
    rw [hmem2, ← addr_self (s.regs.get .rsp - 24#64)]
    exact writeN_preserves_bytesLoaded hfit24 hload0 hdisj24_gmb
  have hf2 : gmbEnv.fetch s2 = some g8 := hGmbFetch s2 g8
    (fetchAt_of_loaded _ _ gmbEnv.base s2 8 g8 hload0_2 hpc2 rfl (by rw [gmbLinkedBytes_size]; decide))
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step g8 s2 := ⟨_, rfl⟩
  have hs3 := step_lea_rsp s2 .rsi 8#64 5 hlive2
  rw [← hs3_eq] at hs3
  have hlive3 : s3.ms = none := hs3.1
  have hmem3 : s3.mem = s2.mem := hs3.2.1
  have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp - 24#64 := by rw [hs3.2.2.2.2.2 .rsp (by decide), hrsp2]
  have hrsi3 : s3.regs.get .rsi = s.regs.get .rsp - 16#64 := by
    rw [hs3.2.2.2.2.1, hrsp2]; exact val_sub24_add8 _
  have hrdi3 : s3.regs.get .rdi = s.regs.get .rdi := by
    rw [hs3.2.2.2.2.2 .rdi (by decide), hs2.2.2.2.2]; exact hs1.2.2.2.2.2 .rdi (by decide)
  have hpc3 : s3.rip = gmbEnv.base + BitVec.ofNat 64 13 := by
    rw [hs3.2.2.1, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_3 : bytesLoaded (gmbLinkedBytes disp) gmbEnv.base s3.mem := by rw [hmem3]; exact hload0_2
  have hf3 : gmbEnv.fetch s3 = some (gd disp) := hGmbFetch s3 (gd disp)
    (fetchAt_of_loaded _ _ gmbEnv.base s3 13 (gd disp) hload0_3 hpc3 rfl (by rw [gmbLinkedBytes_size]; change 13 + 5 ≤ 60; decide))
  have hcanonC2 : canonical (s3.rip + 5#64 + disp) = true := by
    have ht : s3.rip + 5#64 + disp = c2Base := by rw [hpc3]; exact val_add13_5_disp _ _
    rw [ht]; simpa using bytesLoaded_canonical_at hload2 0 (by omega)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step (gd disp) s3 := ⟨_, rfl⟩
  have hs4 := step_call_rel s3 disp hlive3 hcanonC2
  rw [← hs4_eq] at hs4
  have hlive4 : s4.ms = none := hs4.1
  have hfit32 : Fits (s.regs.get .rsp - 32#64).toNat 8 := val_sub_fits40 _ 32 hrsp_ge (by decide) (by decide)
  have hmem4 : s4.mem = s3.mem.writeN (s.regs.get .rsp - 32#64) (gmbEnv.base + 18#64) 8 := by
    rw [hs4.2.1, hrsp3, hpc3, val_sub24_sub8]
    congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp - 32#64 := by rw [hs4.2.2.2.2.1, hrsp3, val_sub24_sub8]
  have hrsi4 : s4.regs.get .rsi = addr (s.regs.get .rsp - 16#64).toNat := by
    rw [hs4.2.2.2.2.2 .rsi (by decide), hrsi3, addr_self]
  have hrdi4 : s4.regs.get .rdi = s.regs.get .rdi := by rw [hs4.2.2.2.2.2 .rdi (by decide), hrdi3]
  have hpc4 : s4.rip = c2Base := by rw [hs4.2.2.1, hpc3]; exact val_add13_5_disp _ _
  have hfit16 : Fits (s.regs.get .rsp - 16#64).toNat 8 := val_sub_fits40 _ 16 hrsp_ge (by decide) (by decide)
  have hdisj24_c2 : ∀ k < c2Bytes.size, ¬Within (s.regs.get .rsp - 24#64).toNat 8 (c2Base + BitVec.ofNat 64 k) := by
    intro k hk hw; apply hStackNoC2 _ (within_sub_40 _ _ 24 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
  have hdisj32_c2 : ∀ k < c2Bytes.size, ¬Within (s.regs.get .rsp - 32#64).toNat 8 (c2Base + BitVec.ofNat 64 k) := by
    intro k hk hw; apply hStackNoC2 _ (within_sub_40 _ _ 32 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
  have hdisj24_c3 : ∀ k < c3Bytes.size, ¬Within (s.regs.get .rsp - 24#64).toNat 8 (c3Base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [c3Bytes_size] at hk; apply hStackNoC3 _ (within_sub_40 _ _ 24 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c3Bytes_size]; exact hk
  have hdisj32_c3 : ∀ k < c3Bytes.size, ¬Within (s.regs.get .rsp - 32#64).toNat 8 (c3Base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [c3Bytes_size] at hk; apply hStackNoC3 _ (within_sub_40 _ _ 32 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c3Bytes_size]; exact hk
  have hload2_4 : bytesLoaded c2Bytes c2Base s4.mem := by
    rw [hmem4, hmem3, hmem2, ← addr_self (s.regs.get .rsp - 32#64), ← addr_self (s.regs.get .rsp - 24#64)]
    exact writeN_preserves_bytesLoaded hfit32 (writeN_preserves_bytesLoaded hfit24 hload2 hdisj24_c2) hdisj32_c2
  have hload3_4 : bytesLoaded c3Bytes c3Base s4.mem := by
    rw [hmem4, hmem3, hmem2, ← addr_self (s.regs.get .rsp - 32#64), ← addr_self (s.regs.get .rsp - 24#64)]
    exact writeN_preserves_bytesLoaded hfit32 (writeN_preserves_bytesLoaded hfit24 hload3 hdisj24_c3) hdisj32_c3
  have hdisj16_c3 : ∀ k < 14, ¬Within (s.regs.get .rsp - 16#64).toNat 8 (c3Base + BitVec.ofNat 64 k) := by
    intro k hk hw; apply hStackNoC3 _ (within_sub_40 _ _ 16 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c3Bytes_size]; exact hk
  have hdisj16_32 : ∀ j < 8, ¬Within (s.regs.get .rsp - 16#64).toNat 8 (s4.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw; rw [hrsp4] at hw; exact val_disj_sub_self40 (s.regs.get .rsp) 16 32 hrsp_ge (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide)) j hj hw
  have hcanonC2Ret : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
    rw [hrsp4, hmem4, ← addr_self (s.regs.get .rsp - 32#64), readSize_q_writeN_self _ _ _ (by rw [addr_self]; exact hfit32)]
    exact bytesLoaded_canonical_at hload0 18 (by rw [gmbLinkedBytes_size]; omega)
  obtain ⟨fc2, trC2, hrunC2, hclC2, hfc2_live, hfc2_rip, hfc2_rsp, hfc2_regs, hfc2_mem,
      hlenC2, hreadsC2, hwritesC2, hnocallC2, hrspC2⟩ :=
    run_c2_fwd hc2sz hc2i0 hc2i4 hc2lt hj1 hDisj23 hload2_4 hload3_4 hlive4 hpc4
      hrsi4 hfit16 hdisj16_c3 hdisj16_32 hcanonC2Ret
  have hs4_read48 : s4.mem.read (s4.regs.get .rdi + 48#64) = s.mem.read (s.regs.get .rdi + 48#64) := by
    rw [hmem4, hmem3, hmem2, hrdi4, ← addr_self (s.regs.get .rsp - 32#64), ← addr_self (s.regs.get .rsp - 24#64)]
    have hn32 : ¬Within (s.regs.get .rsp - 32#64).toNat 8 (s.regs.get .rdi + 48#64) := fun hw =>
      hDisjRdi48 (within_sub_40 _ _ 32 (by omega) (by omega) hrsp_ge hw)
    have hn24 : ¬Within (s.regs.get .rsp - 24#64).toNat 8 (s.regs.get .rdi + 48#64) := fun hw =>
      hDisjRdi48 (within_sub_40 _ _ 24 (by omega) (by omega) hrsp_ge hw)
    rw [writeN_read_outside_within _ _ 8 _ hfit32 _ hn32,
        writeN_read_outside_within _ _ 8 _ hfit24 _ hn24]
  have hfc2_pc : fc2.rip = gmbEnv.base + BitVec.ofNat 64 18 := by
    rw [hfc2_rip, hrsp4, hmem4, ← addr_self (s.regs.get .rsp - 32#64), readSize_q_writeN_self _ _ _ (by rw [addr_self]; exact hfit32)]
  have hfc2_rsp24 : fc2.regs.get .rsp = s.regs.get .rsp - 24#64 := by
    rw [hfc2_rsp, hrsp4, val_sub32_add8]
  have hdisj16_gmb : ∀ k < (gmbLinkedBytes disp).size,
      ¬Within (s.regs.get .rsp - 16#64).toNat 8 (gmbEnv.base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [gmbLinkedBytes_size] at hk
    apply hStackNoCode _ (within_sub_40 _ _ 16 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), gmbBytes_size]; exact hk
  have hdisj32_gmb : ∀ k < (gmbLinkedBytes disp).size,
      ¬Within (s.regs.get .rsp - 32#64).toNat 8 (gmbEnv.base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [gmbLinkedBytes_size] at hk
    apply hStackNoCode _ (within_sub_40 _ _ 32 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), gmbBytes_size]; exact hk
  have hload0_fc2 : bytesLoaded (gmbLinkedBytes disp) gmbEnv.base fc2.mem := by
    rw [hfc2_mem, hmem4, hmem3, ← addr_self (s.regs.get .rsp - 32#64)]
    exact writeN_preserves_bytesLoaded hfit16 (writeN_preserves_bytesLoaded hfit32 hload0_2 hdisj32_gmb) hdisj16_gmb
  have hfc2_mem_canon : fc2.mem =
      ((s.mem.writeN (s.regs.get .rsp - 24#64) (addr outAddr) 8).writeN (s.regs.get .rsp - 32#64)
        (gmbEnv.base + 18#64) 8).writeN (addr (s.regs.get .rsp - 16#64).toNat)
        (if s.mem.read (s.regs.get .rdi + 48#64) == 2#8 then 1#64 else 0#64) 8 := by
    rw [hfc2_mem, hs4_read48, hmem4, hmem3, hmem2, hrsi]
  have hf_fc2 : gmbEnv.fetch fc2 = some g12 := hGmbFetch fc2 g12
    (fetchAt_of_loaded _ _ gmbEnv.base fc2 18 g12 hload0_fc2 hfc2_pc rfl (by rw [gmbLinkedBytes_size]; decide))
  obtain ⟨p1, hp1_eq⟩ : ∃ p1 : Cpu, p1 = X86.step g12 fc2 := ⟨_, rfl⟩
  have hp1 := step_mov_imm_rax fc2 0x773594000#64 10 hfc2_live
  rw [← hp1_eq] at hp1
  have hlive_p1 : p1.ms = none := hp1.1
  have hmem_p1 : p1.mem = fc2.mem := hp1.2.1
  have hrsp_p1 : p1.regs.get .rsp = s.regs.get .rsp - 24#64 := by rw [hp1.2.2.2.2.2 .rsp (by decide), hfc2_rsp24]
  have hpc_p1 : p1.rip = gmbEnv.base + BitVec.ofNat 64 28 := by
    rw [hp1.2.2.1, hfc2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_p1 : bytesLoaded (gmbLinkedBytes disp) gmbEnv.base p1.mem := by rw [hmem_p1]; exact hload0_fc2
  have hf_p1 : gmbEnv.fetch p1 = some g1c := hGmbFetch p1 g1c
    (fetchAt_of_loaded _ _ gmbEnv.base p1 28 g1c hload0_p1 hpc_p1 rfl (by rw [gmbLinkedBytes_size]; decide))
  obtain ⟨p2, hp2_eq⟩ : ∃ p2 : Cpu, p2 = X86.step g1c p1 := ⟨_, rfl⟩
  have hp2 := step_cmp_rsp8_zero p1 hlive_p1
  rw [← hp2_eq] at hp2
  obtain ⟨hlive_p2, hmem_p2', hrip_p2, _, hzf_p2_eq, hregs_p2⟩ := hp2
  have hmem_p2 : p2.mem = fc2.mem := hmem_p2'.trans hmem_p1
  have hrsp_p2 : p2.regs.get .rsp = s.regs.get .rsp - 24#64 := by rw [hregs_p2, hrsp_p1]
  have hpc_p2 : p2.rip = gmbEnv.base + BitVec.ofNat 64 34 := by
    rw [hrip_p2, hpc_p1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_p2 : bytesLoaded (gmbLinkedBytes disp) gmbEnv.base p2.mem := by rw [hmem_p2]; exact hload0_fc2
  have hf_p2 : gmbEnv.fetch p2 = some g22 := hGmbFetch p2 g22
    (fetchAt_of_loaded _ _ gmbEnv.base p2 34 g22 hload0_p2 hpc_p2 rfl (by rw [gmbLinkedBytes_size]; decide))
  have hcanon46 : canonical (p2.rip + 2#64 + 10#64) = true := by
    have ht : p2.rip + 2#64 + 10#64 = gmbEnv.base + BitVec.ofNat 64 46 := by rw [hpc_p2]; exact val_add34_12 _
    rw [ht]; exact bytesLoaded_canonical_at hload0_p2 46 (by rw [gmbLinkedBytes_size]; omega)
  obtain ⟨p3, hp3_eq⟩ : ∃ p3 : Cpu, p3 = X86.step g22 p2 := ⟨_, rfl⟩
  have hp3 := step_jcc_e p2 10#64 hlive_p2 hcanon46
  rw [← hp3_eq] at hp3
  have hlive_p3 : p3.ms = none := hp3.1
  have hmem_p3 : p3.mem = fc2.mem := hp3.2.1.trans hmem_p2
  have hrsp_p3 : p3.regs.get .rsp = s.regs.get .rsp - 24#64 := by rw [hp3.2.2.2.2, hrsp_p2]
  have hslot_val : p1.mem.readSize .q (p1.regs.get .rsp + 8#64) =
      if s.mem.read (s.regs.get .rdi + 48#64) == 2#8 then 1#64 else 0#64 := by
    rw [hmem_p1, hrsp_p1, hfc2_mem, hs4_read48]
    have hadd : s.regs.get .rsp - 24#64 + 8#64 = addr (s.regs.get .rsp - 16#64).toNat := by
      rw [addr_self]; exact val_sub24_add8 _
    rw [hadd, readSize_q_writeN_self _ _ _ (by rw [addr_self]; exact hfit16)]
  have hzf_p2 : p2.flags.zf = !(s.mem.read (s.regs.get .rdi + 48#64) == 2#8) := by
    rw [hzf_p2_eq, hslot_val]; cases s.mem.read (s.regs.get .rdi + 48#64) == 2#8 <;> decide
  have hobs_pre : observe s [g0, g4, g8, gd disp] = [(s, g0), (s1, g4), (s2, g8), (s3, gd disp)] := by
    simp [observe, hs1_eq, hs2_eq, hs3_eq]
  have hreads_pre : (accessList [(s, g0), (s1, g4), (s2, g8), (s3, gd disp)]).filter (·.write == false) = [] := by
    simp [accessList, accessOf, dataAccesses, operandAccess, g0, g4, g8, gd]
  have hwrites_pre : (accessList [(s, g0), (s1, g4), (s2, g8), (s3, gd disp)]).filter (·.write == true) =
      [⟨true, s.regs.get .rsp - 24#64, 8⟩, ⟨true, s.regs.get .rsp - 32#64, 8⟩] := by
    simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, g0, g4, g8, gd, hrsp1, hrsp3,
      BitVec.add_zero, val_sub24_sub8]
  have hcalls_pre : calls gmbEnv [(s, g0), (s1, g4), (s2, g8), (s3, gd disp)] =
      ["lantern_has_compounding_withdrawal_credential"] := by
    have ht : s3.rip + BitVec.ofNat 64 (gd disp).len + disp = c2Base := by rw [hpc3]; exact val_add13_5_disp _ _
    simp [calls, g0, g4, g8, gd, callName, ht, hCalleeName]
  have hrunC2_lifted : Run gmbEnv.fetch s4 trC2 fc2 := run_mono hC2Agree hrunC2
  have hfc2_obs : List.foldl (fun st i => X86.step i st) s4 (trC2.map Prod.snd) = fc2 := run_foldl_eq hrunC2_lifted
  have hcalls_c2 : calls gmbEnv (observe s4 (trC2.map Prod.snd)) = [] := calls_eq_nil_of_no_call _ _ hnocallC2
  by_cases hComp : s.mem.read (s.regs.get .rdi + 48#64) == 2#8
  · have hzfF : p2.flags.zf = false := by rw [hzf_p2, hComp]; rfl
    have hpc_p3 : p3.rip = gmbEnv.base + BitVec.ofNat 64 36 := by
      rw [hp3.2.2.1, hzfF]; simp only [Bool.false_eq_true, ↓reduceIte, hpc_p2, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hload0_p3 : bytesLoaded (gmbLinkedBytes disp) gmbEnv.base p3.mem := by rw [hmem_p3]; exact hload0_fc2
    have hf_p3 : gmbEnv.fetch p3 = some g24 := hGmbFetch p3 g24
      (fetchAt_of_loaded _ _ gmbEnv.base p3 36 g24 hload0_p3 hpc_p3 rfl (by rw [gmbLinkedBytes_size]; decide))
    obtain ⟨p4, hp4_eq⟩ : ∃ p4 : Cpu, p4 = X86.step g24 p3 := ⟨_, rfl⟩
    have hp4 := step_mov_imm_rax p3 0x1dcd6500000#64 10 hlive_p3
    rw [← hp4_eq] at hp4
    have hlive_p4 : p4.ms = none := hp4.1
    have hmem_p4 : p4.mem = fc2.mem := hp4.2.1.trans hmem_p3
    have hrsp_p4 : p4.regs.get .rsp = s.regs.get .rsp - 24#64 := by rw [hp4.2.2.2.2.2 .rsp (by decide), hrsp_p3]
    have hpc_p4 : p4.rip = gmbEnv.base + BitVec.ofNat 64 46 := by rw [hp4.2.2.1, hpc_p3]; exact val_add36_10 _
    obtain ⟨f, trT, hrunT, hclT, hlivef, hlenT, hreadsT, hwritesT, hcallsT, hrspT⟩ :=
      run_gmb_tail hGmbFetch (by rw [hmem_p4]; exact hload0_fc2) hlive_p4 hpc_p4 hrsp_p4
        (by rw [hmem_p4, hfc2_mem_canon]) hfitOut hrsp_ge hrsp_le hDisjOutCode hDisjOutStack hcanonRet
    let postTr := [(fc2.rip, g12), (p1.rip, g1c), (p2.rip, g22), (p3.rip, g24)] ++ trT
    let tr := [(s.rip, g0), (s1.rip, g4), (s2.rip, g8), (s3.rip, gd disp)] ++ (trC2 ++ postTr)
    have hclPost : closes 0 postTr = true := by
      simp only [postTr, List.cons_append]
      rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl]
      exact hclT
    have hrunPost : Run gmbEnv.fetch fc2 postTr f :=
      .step hfc2_live hf_fc2 (hp1_eq ▸ .step hlive_p1 hf_p1 (hp2_eq ▸ .step hlive_p2 hf_p2
        (hp3_eq ▸ .step hlive_p3 hf_p3 (hp4_eq ▸ hrunT))))
    have hrun : Run gmbEnv.fetch s tr f :=
      .step hlive hf0 (hs1_eq ▸ .step hlive1 hf1 (hs2_eq ▸ .step hlive2 hf2
        (hs3_eq ▸ .step hlive3 hf3 (by rw [← hs4_eq]; exact @run_append gmbEnv.fetch s4 fc2 f trC2 postTr hrunC2_lifted hrunPost))))
    have hcl : closes 0 tr = true := by
      simp only [tr, List.cons_append]
      rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl]
      exact @closes_call_append (s3.rip) (gd disp) trC2 postTr rfl rfl hclC2 hclPost
    have hobs_all : observe s (tr.map Prod.snd) =
        [(s, g0), (s1, g4), (s2, g8), (s3, gd disp)] ++ observe s4 (trC2.map Prod.snd) ++
        [(fc2, g12), (p1, g1c), (p2, g22), (p3, g24)] ++ observe p4 (trT.map Prod.snd) := by
      have hm : tr.map Prod.snd = [g0, g4, g8, gd disp] ++ (trC2.map Prod.snd ++ ([g12, g1c, g22, g24] ++ trT.map Prod.snd)) := by
        simp [tr, postTr, List.map_append, List.map_cons]
      rw [hm, observe_append, observe_append, observe_append]
      have hb : List.foldl (fun st i => X86.step i st) s [g0, g4, g8, gd disp] = s4 := by
        simp [List.foldl, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq]
      have hc : observe fc2 [g12, g1c, g22, g24] = [(fc2, g12), (p1, g1c), (p2, g22), (p3, g24)] := by
        simp [observe, hp1_eq, hp2_eq, hp3_eq]
      have hd : List.foldl (fun st i => X86.step i st) fc2 [g12, g1c, g22, g24] = p4 := by
        simp [List.foldl, ← hp1_eq, ← hp2_eq, ← hp3_eq, ← hp4_eq]
      rw [hobs_pre, hb, hfc2_obs, hc, hd]; simp only [List.append_assoc]
    have hreads_mid : (accessList [(fc2, g12), (p1, g1c), (p2, g22), (p3, g24)]).filter (·.write == false) =
        [⟨false, s.regs.get .rsp - 16#64, 8⟩] := by
      simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, g12, g1c, g22, g24, hrsp_p1, val_sub24_add8]
    have hwrites_mid : (accessList [(fc2, g12), (p1, g1c), (p2, g22), (p3, g24)]).filter (·.write == true) = [] := by
      simp [accessList, accessOf, dataAccesses, operandAccess, g12, g1c, g22, g24]
    have hacc : ∀ xs ys : List (Cpu × Instr), accessList (xs ++ ys) = accessList xs ++ accessList ys :=
      fun xs ys => by simp [accessList, List.flatMap_append]
    refine ⟨f, tr, hrun, hcl, hlivef, by simp [tr, postTr, hlenC2, hlenT, hComp], ?_, ?_, ?_, ?_⟩
    · rw [hobs_all, hacc, hacc, hacc]; simp only [List.filter_append]
      rw [hreads_pre, hreadsC2, hreads_mid, hreadsT, hrdi4, hrsp4]; rfl
    · rw [hobs_all, hacc, hacc, hacc]; simp only [List.filter_append]
      rw [hwrites_pre, hwritesC2, hwrites_mid, hwritesT, hrsi4, addr_self, ← hrsi]; rfl
    · rw [hobs_all, calls_append, calls_append, calls_append, hcalls_pre, hcalls_c2, hcallsT]
      simp [calls, g12, g1c, g22, g24, callName]
    · intro x hx; rw [hobs_all] at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (((rfl | rfl | rfl | rfl) | hxC2) | (rfl | rfl | rfl | rfl)) | hxT
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hrsp1)
      · exact Or.inr (Or.inl hrsp2)
      · exact Or.inr (Or.inl hrsp3)
      · exact Or.inr (Or.inr ((hrspC2 x hxC2).trans hrsp4))
      · exact Or.inr (Or.inl hfc2_rsp24)
      · exact Or.inr (Or.inl hrsp_p1)
      · exact Or.inr (Or.inl hrsp_p2)
      · exact Or.inr (Or.inl hrsp_p3)
      · rcases hrspT x hxT with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
  · have hzfT : p2.flags.zf = true := by rw [hzf_p2, Bool.eq_false_iff.mpr hComp]; rfl
    have hpc_p3 : p3.rip = gmbEnv.base + BitVec.ofNat 64 46 := by
      rw [hp3.2.2.1, hzfT]; simp only [↓reduceIte, hpc_p2]; exact val_add34_12 _
    obtain ⟨f, trT, hrunT, hclT, hlivef, hlenT, hreadsT, hwritesT, hcallsT, hrspT⟩ :=
      run_gmb_tail hGmbFetch (by rw [hmem_p3]; exact hload0_fc2) hlive_p3 hpc_p3 hrsp_p3
        (by rw [hmem_p3, hfc2_mem_canon]) hfitOut hrsp_ge hrsp_le hDisjOutCode hDisjOutStack hcanonRet
    let postTr := [(fc2.rip, g12), (p1.rip, g1c), (p2.rip, g22)] ++ trT
    let tr := [(s.rip, g0), (s1.rip, g4), (s2.rip, g8), (s3.rip, gd disp)] ++ (trC2 ++ postTr)
    have hclPost : closes 0 postTr = true := by
      simp only [postTr, List.cons_append]
      rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl]
      exact hclT
    have hrunPost : Run gmbEnv.fetch fc2 postTr f :=
      .step hfc2_live hf_fc2 (hp1_eq ▸ .step hlive_p1 hf_p1 (hp2_eq ▸ .step hlive_p2 hf_p2 (hp3_eq ▸ hrunT)))
    have hrun : Run gmbEnv.fetch s tr f :=
      .step hlive hf0 (hs1_eq ▸ .step hlive1 hf1 (hs2_eq ▸ .step hlive2 hf2
        (hs3_eq ▸ .step hlive3 hf3 (by rw [← hs4_eq]; exact @run_append gmbEnv.fetch s4 fc2 f trC2 postTr hrunC2_lifted hrunPost))))
    have hcl : closes 0 tr = true := by
      simp only [tr, List.cons_append]
      rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl]
      exact @closes_call_append (s3.rip) (gd disp) trC2 postTr rfl rfl hclC2 hclPost
    have hobs_all : observe s (tr.map Prod.snd) =
        [(s, g0), (s1, g4), (s2, g8), (s3, gd disp)] ++ observe s4 (trC2.map Prod.snd) ++
        [(fc2, g12), (p1, g1c), (p2, g22)] ++ observe p3 (trT.map Prod.snd) := by
      have hm : tr.map Prod.snd = [g0, g4, g8, gd disp] ++ (trC2.map Prod.snd ++ ([g12, g1c, g22] ++ trT.map Prod.snd)) := by
        simp [tr, postTr, List.map_append, List.map_cons]
      rw [hm, observe_append, observe_append, observe_append]
      have hb : List.foldl (fun st i => X86.step i st) s [g0, g4, g8, gd disp] = s4 := by
        simp [List.foldl, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq]
      have hc : observe fc2 [g12, g1c, g22] = [(fc2, g12), (p1, g1c), (p2, g22)] := by
        simp [observe, hp1_eq, hp2_eq]
      have hd : List.foldl (fun st i => X86.step i st) fc2 [g12, g1c, g22] = p3 := by
        simp [List.foldl, ← hp1_eq, ← hp2_eq, ← hp3_eq]
      rw [hobs_pre, hb, hfc2_obs, hc, hd]; simp only [List.append_assoc]
    have hreads_mid : (accessList [(fc2, g12), (p1, g1c), (p2, g22)]).filter (·.write == false) =
        [⟨false, s.regs.get .rsp - 16#64, 8⟩] := by
      simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, g12, g1c, g22, hrsp_p1, val_sub24_add8]
    have hwrites_mid : (accessList [(fc2, g12), (p1, g1c), (p2, g22)]).filter (·.write == true) = [] := by
      simp [accessList, accessOf, dataAccesses, operandAccess, g12, g1c, g22]
    have hacc : ∀ xs ys : List (Cpu × Instr), accessList (xs ++ ys) = accessList xs ++ accessList ys :=
      fun xs ys => by simp [accessList, List.flatMap_append]
    refine ⟨f, tr, hrun, hcl, hlivef, by simp [tr, postTr, hlenC2, hlenT, hComp], ?_, ?_, ?_, ?_⟩
    · rw [hobs_all, hacc, hacc, hacc]; simp only [List.filter_append]
      rw [hreads_pre, hreadsC2, hreads_mid, hreadsT, hrdi4, hrsp4]; rfl
    · rw [hobs_all, hacc, hacc, hacc]; simp only [List.filter_append]
      rw [hwrites_pre, hwritesC2, hwrites_mid, hwritesT, hrsi4, addr_self, ← hrsi]; rfl
    · rw [hobs_all, calls_append, calls_append, calls_append, hcalls_pre, hcalls_c2, hcallsT]
      simp [calls, g12, g1c, g22, callName]
    · intro x hx; rw [hobs_all] at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (((rfl | rfl | rfl | rfl) | hxC2) | (rfl | rfl | rfl)) | hxT
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hrsp1)
      · exact Or.inr (Or.inl hrsp2)
      · exact Or.inr (Or.inl hrsp3)
      · exact Or.inr (Or.inr ((hrspC2 x hxC2).trans hrsp4))
      · exact Or.inr (Or.inl hfc2_rsp24)
      · exact Or.inr (Or.inl hrsp_p1)
      · exact Or.inr (Or.inl hrsp_p2)
      · rcases hrspT x hxT with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)

private theorem gmb_trace_info {gmbEnv : Contract.Env} {outAddr : Nat}
    {s f : Cpu} {tr : List (Val × Instr)}
    (hFix : Lantern.X86_64.lantern_get_max_effective_balance.fixEnv gmbEnv)
    (hload : gmbEnv.loaded s.mem)
    (hlive : s.ms = none)
    (hpc : s.rip = gmbEnv.base)
    (hrsi : s.regs.get .rsi = addr outAddr)
    (hfitOut : Fits outAddr 8)
    (hrsp_ge : 40 ≤ (s.regs.get .rsp).toNat)
    (hrsp_le : (s.regs.get .rsp).toNat ≤ 2 ^ 64 - 8)
    (hStackNoCode : ∀ p, Within (s.regs.get .rsp - 32#64).toNat 40 p → ¬((p - gmbEnv.base).toNat < gmbBytes.size))
    (hWriteStack : ∀ p, Within (s.regs.get .rsp - 32#64).toNat 40 p → gmbEnv.authority.writable p)
    (hDisjOutCode : ∀ k < 60, ¬Within outAddr 8 (gmbEnv.base + BitVec.ofNat 64 k))
    (hDisjOutStack : ∀ p, Within (s.regs.get .rsp - 32#64).toNat 40 p → ¬Within outAddr 8 p)
    (hDisjRdi48 : ¬Within (s.regs.get .rsp - 32#64).toNat 40 (s.regs.get .rdi + 48#64))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hrun : Run gmbEnv.fetch s tr f)
    (hcl : closes 0 tr = true) :
    f.ms = none ∧
    tr.length = (if s.mem.read (s.regs.get .rdi + 48#64) == 2#8 then 21 else 20) ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
      [⟨false, s.regs.get .rdi + 48#64, 1⟩, ⟨false, s.regs.get .rsp - 32#64, 8⟩,
       ⟨false, s.regs.get .rsp - 16#64, 8⟩, ⟨false, s.regs.get .rsp - 24#64, 8⟩,
       ⟨false, s.regs.get .rsp, 8⟩] ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) =
      [⟨true, s.regs.get .rsp - 24#64, 8⟩, ⟨true, s.regs.get .rsp - 32#64, 8⟩,
       ⟨true, s.regs.get .rsp - 16#64, 8⟩, ⟨true, s.regs.get .rsi, 8⟩] ∧
    calls gmbEnv (observe s (tr.map Prod.snd)) =
      ["lantern_has_compounding_withdrawal_credential"] ∧
    (∀ x ∈ observe s (tr.map Prod.snd),
      x.1.regs.get .rsp = s.regs.get .rsp ∨
      x.1.regs.get .rsp = s.regs.get .rsp - 24#64 ∨
      x.1.regs.get .rsp = s.regs.get .rsp - 32#64) := by
  rcases hFix with ⟨_, _, hText, c2Base, c3Base, _, hC2Name, hC3Auth, hDisj03, hBranch⟩
  have hStackNoC3 : ∀ p, Within (s.regs.get .rsp - 32#64).toNat 40 p → ¬((p - c3Base).toNat < c3Bytes.size) :=
    fun p hst hc => (hC3Auth p hc).2.2 (hWriteStack p hst)
  rcases hBranch with
    ⟨htarget0, hC2Auth0, hDisj02_0, hDisj23_0, hFetch0, hLoad0⟩ |
    ⟨_, hC2Auth1, hDisj02_1, hDisj23_1, hFetch1, hLoad1⟩
  · rw [hLoad0] at hload
    have hStackNoC2 : ∀ p, Within (s.regs.get .rsp - 32#64).toNat 40 p → ¬((p - c2Base).toNat < c2Bytes0.size) :=
      fun p hst hc => (hC2Auth0 p hc).2.2 (hWriteStack p hst)
    have hj1 : ∃ disp, (⟨.jmp (.rel (-22#64)), 2⟩ : Instr) = ⟨.jmp (.rel disp), 2⟩ ∧
        c2Base + 4#64 + BitVec.ofNat 64 2 + disp = c3Base :=
      ⟨-22#64, rfl, by rw [htarget0]; bv_omega⟩
    obtain ⟨f', tr', hrun', hcl', hlive', hlen', hreads', hwrites', hcalls', hrsp'⟩ :=
      run_gmb_fwd_core (c2Bytes := c2Bytes0) (c2InstrAt := c2InstrAt0) (j1 := ⟨.jmp (.rel (-22#64)), 2⟩)
        (by decide) (by decide) rfl rfl (fun _ _ hi => c2InstrAt0_lt hi) hj1
        (fun p hp => hDisj02_0 p (by change (p - gmbEnv.base).toNat < gmbEnv.textSize; rw [hText]; exact hp))
        (fun p hp => hDisj03 p (by change (p - gmbEnv.base).toNat < gmbEnv.textSize; rw [hText]; exact hp))
        hDisj23_0 hFetch0 hload.1 hload.2.1 hload.2.2 hlive hpc hrsi hfitOut hrsp_ge hrsp_le
        hStackNoCode hStackNoC2 hStackNoC3 hDisjOutCode hDisjOutStack hDisjRdi48 hcanonRet hC2Name
    obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
    exact ⟨hlive', hlen', hreads', hwrites', hcalls', hrsp'⟩
  · rw [hLoad1] at hload
    have hStackNoC2 : ∀ p, Within (s.regs.get .rsp - 32#64).toNat 40 p →
        ¬((p - c2Base).toNat < (c2LinkedBytes1 (c3Base - (c2Base + 9#64))).size) :=
      fun p hst hc => (hC2Auth1 p (by simpa [c2LinkedBytes1_size, c2Bytes1_size] using hc)).2.2 (hWriteStack p hst)
    have hj1 : ∃ disp, (⟨.jmp (.rel (c3Base - (c2Base + 9#64))), 5⟩ : Instr) = ⟨.jmp (.rel disp), 5⟩ ∧
        c2Base + 4#64 + BitVec.ofNat 64 5 + disp = c3Base :=
      ⟨c3Base - (c2Base + 9#64), rfl, by bv_omega⟩
    obtain ⟨f', tr', hrun', hcl', hlive', hlen', hreads', hwrites', hcalls', hrsp'⟩ :=
      run_gmb_fwd_core (c2Bytes := c2LinkedBytes1 (c3Base - (c2Base + 9#64)))
        (c2InstrAt := c2InstrAt1 (c3Base - (c2Base + 9#64)))
        (j1 := ⟨.jmp (.rel (c3Base - (c2Base + 9#64))), 5⟩)
        (by rw [c2LinkedBytes1_size]) (by rw [c2LinkedBytes1_size]; decide) rfl rfl
        (fun _ _ hi => by rw [c2LinkedBytes1_size, ← c2Bytes1_size]; exact c2InstrAt1_lt hi) hj1
        (fun p hp => hDisj02_1 p (by change (p - gmbEnv.base).toNat < gmbEnv.textSize; rw [hText]; exact hp))
        (fun p hp => hDisj03 p (by change (p - gmbEnv.base).toNat < gmbEnv.textSize; rw [hText]; exact hp))
        (fun p hp => hDisj23_1 p (by simpa [c2LinkedBytes1_size, c2Bytes1_size] using hp))
        hFetch1 hload.1 hload.2.1 hload.2.2 hlive hpc hrsi hfitOut hrsp_ge hrsp_le
        hStackNoCode hStackNoC2 hStackNoC3 hDisjOutCode hDisjOutStack hDisjRdi48 hcanonRet hC2Name
    obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
    exact ⟨hlive', hlen', hreads', hwrites', hcalls', hrsp'⟩

private abbrev x0 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev x4 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 0#64 }) (.reg .rdi false), 4⟩
private abbrev x8 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.reg .rsi false), 5⟩
private abbrev x13 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 16#64 }, 5⟩
private abbrev x18 (d1 : Val) : Instr := ⟨.call (.rel d1), 5⟩
private abbrev x23 : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .rsp, disp := 16#64 }), 5⟩
private abbrev x28 : Instr := ⟨.bin .test .q (.reg .rax false) (.reg .rax false), 3⟩
private abbrev x31 : Instr := ⟨.jcc .ne 0x13#64, 2⟩
private abbrev x33 : Instr := ⟨.mov .q (.reg .rdi false) (.mem { base := some .rsp, disp := 0#64 }), 4⟩
private abbrev x37 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private abbrev x42 (d2 : Val) : Instr := ⟨.call (.rel d2), 5⟩
private abbrev x47 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev x51 : Instr := ⟨.ret, 1⟩
private abbrev x52 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private abbrev x57 : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 0#64 }) (.reg .rax false), 3⟩
private abbrev x60 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev x62 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev x66 : Instr := ⟨.ret, 1⟩

private theorem run_exec_tail_fast {execEnv : Contract.Env} {c1Base c2Base : Val}
    {outAddr : Nat} {rsp0 : Val} {mem0 : Mem} {s st : Cpu}
    (hExecFetch : ∀ st ins, fetchAt (execLinkedBytes (c1Base - (execEnv.base + 23#64)) (c2Base - (execEnv.base + 47#64)))
      (execInstrAt (c1Base - (execEnv.base + 23#64)) (c2Base - (execEnv.base + 47#64))) execEnv.base st = some ins →
      execEnv.fetch st = some ins)
    (hload0_st : bytesLoaded (execLinkedBytes (c1Base - (execEnv.base + 23#64)) (c2Base - (execEnv.base + 47#64))) execEnv.base st.mem)
    (hst_live : st.ms = none)
    (hst_pc : st.rip = execEnv.base + BitVec.ofNat 64 52)
    (hst_rsp : st.regs.get .rsp = rsp0 - 40#64)
    (hst_mem : st.mem =
      (((mem0.writeN (rsp0 - 40#64) (s.regs.get .rdi) 8).writeN (rsp0 - 32#64) (addr outAddr) 8).writeN
        (rsp0 - 48#64) (execEnv.base + 23#64) 8).writeN (addr (rsp0 - 24#64).toNat) 1#64 8)
    (hfitOut : Fits outAddr 8)
    (hrsp_ge : 48 ≤ rsp0.toNat)
    (hrsp_le : rsp0.toNat ≤ 2 ^ 64 - 8)
    (hDisjOutCode : ∀ k < 67, ¬Within outAddr 8 (execEnv.base + BitVec.ofNat 64 k))
    (hDisjOutStack : ∀ p, Within (rsp0 - 48#64).toNat 56 p → ¬Within outAddr 8 p)
    (hcanonRet : canonical (mem0.readSize .q rsp0) = true) :
    ∃ f trT, Run execEnv.fetch st trT f ∧ closes 0 trT = true ∧
      f.ms = none ∧ trT.length = 5 ∧
      (accessList (observe st (trT.map Prod.snd))).filter (·.write == false) =
        [⟨false, rsp0 - 32#64, 8⟩, ⟨false, rsp0, 8⟩] ∧
      (accessList (observe st (trT.map Prod.snd))).filter (·.write == true) =
        [⟨true, addr outAddr, 8⟩] ∧
      calls execEnv (observe st (trT.map Prod.snd)) = [] ∧
      (∀ x ∈ observe st (trT.map Prod.snd),
        x.1.regs.get .rsp = rsp0 ∨ x.1.regs.get .rsp = rsp0 - 40#64) := by
  let d1 := c1Base - (execEnv.base + 23#64)
  let d2 := c2Base - (execEnv.base + 47#64)
  have hfit24 : Fits (rsp0 - 24#64).toNat 8 := val_sub_fits rsp0 24 hrsp_ge (by decide) (by decide)
  have hfit32 : Fits (rsp0 - 32#64).toNat 8 := val_sub_fits rsp0 32 hrsp_ge (by decide) (by decide)
  have hfit40 : Fits (rsp0 - 40#64).toNat 8 := val_sub_fits rsp0 40 hrsp_ge (by decide) (by decide)
  have hfit48 : Fits (rsp0 - 48#64).toNat 8 := val_sub_fits rsp0 48 hrsp_ge (by decide) (by decide)
  have hfst : execEnv.fetch st = some x52 := hExecFetch st x52
    (fetchAt_of_loaded _ _ execEnv.base st 52 x52 hload0_st hst_pc rfl (by rw [execLinkedBytes_size]; decide))
  obtain ⟨q1, hq1_eq⟩ : ∃ q1 : Cpu, q1 = X86.step x52 st := ⟨_, rfl⟩
  have hq1 := step_mov_load_mem st .rsi .rsp 8#64 5 hst_live
  rw [← hq1_eq] at hq1
  have hlive_q1 : q1.ms = none := hq1.1
  have hmem_q1 : q1.mem = st.mem := hq1.2.1
  have hrsp_q1 : q1.regs.get .rsp = rsp0 - 40#64 := by rw [hq1.2.2.2.2.2 .rsp (by decide), hst_rsp]
  have hrsi_q1 : q1.regs.get .rsi = addr outAddr := by
    rw [hq1.2.2.2.2.1, hst_rsp, val_sub40_add8, hst_mem]
    have h24d := val_disj_sub_self rsp0 24 32 hrsp_ge (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
    have h48d := val_disj_sub_self rsp0 48 32 hrsp_ge (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
    rw [readN_writeN_outside_eq _ _ _ hfit24 _ h24d]
    rw [← addr_self (rsp0 - 48#64), readN_writeN_outside_eq _ _ _ hfit48 _ h48d]
    rw [← addr_self (rsp0 - 32#64), readSize_q_writeN_self _ _ _ (by rw [addr_self]; exact hfit32)]
  have hpc_q1 : q1.rip = execEnv.base + BitVec.ofNat 64 57 := by
    rw [hq1.2.2.1, hst_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_q1 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base q1.mem := by rw [hmem_q1]; exact hload0_st
  have hfq1 : execEnv.fetch q1 = some x57 := hExecFetch q1 x57
    (fetchAt_of_loaded _ _ execEnv.base q1 57 x57 hload0_q1 hpc_q1 rfl (by rw [execLinkedBytes_size]; decide))
  obtain ⟨q2, hq2_eq⟩ : ∃ q2 : Cpu, q2 = X86.step x57 q1 := ⟨_, rfl⟩
  have hq2 := step_mov_store_mem q1 .rsi 0#64 .rax 3 hlive_q1
  rw [← hq2_eq] at hq2
  have hlive_q2 : q2.ms = none := hq2.1
  have hmem_q2 : q2.mem = st.mem.writeN (addr outAddr) (q1.regs.get .rax) 8 := by
    rw [hq2.2.1, hrsi_q1, BitVec.add_zero, hmem_q1]
  have hrsp_q2 : q2.regs.get .rsp = rsp0 - 40#64 := by rw [hq2.2.2.2.2, hrsp_q1]
  have hpc_q2 : q2.rip = execEnv.base + BitVec.ofNat 64 60 := by
    rw [hq2.2.2.1, hpc_q1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_q2 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base q2.mem := by
    rw [hmem_q2]; exact writeN_preserves_bytesLoaded hfitOut hload0_st (fun k hk => hDisjOutCode k (by rw [execLinkedBytes_size] at hk; exact hk))
  have hfq2 : execEnv.fetch q2 = some x60 := hExecFetch q2 x60
    (fetchAt_of_loaded _ _ execEnv.base q2 60 x60 hload0_q2 hpc_q2 rfl (by rw [execLinkedBytes_size]; decide))
  obtain ⟨q3, hq3_eq⟩ : ∃ q3 : Cpu, q3 = X86.step x60 q2 := ⟨_, rfl⟩
  have hq3 := step_xor_d_self q2 .rax 2 hlive_q2
  rw [← hq3_eq] at hq3
  have hlive_q3 : q3.ms = none := hq3.1
  have hmem_q3 : q3.mem = q2.mem := hq3.2.1
  have hrsp_q3 : q3.regs.get .rsp = rsp0 - 40#64 := by rw [hq3.2.2.2.2.2 .rsp (by decide), hrsp_q2]
  have hpc_q3 : q3.rip = execEnv.base + BitVec.ofNat 64 62 := by
    rw [hq3.2.2.1, hpc_q2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_q3 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base q3.mem := by rw [hmem_q3]; exact hload0_q2
  have hfq3 : execEnv.fetch q3 = some x62 := hExecFetch q3 x62
    (fetchAt_of_loaded _ _ execEnv.base q3 62 x62 hload0_q3 hpc_q3 rfl (by rw [execLinkedBytes_size]; decide))
  obtain ⟨q4, hq4_eq⟩ : ∃ q4 : Cpu, q4 = X86.step x62 q3 := ⟨_, rfl⟩
  have hq4 := step_add_rsp q3 40#64 4 hlive_q3
  rw [← hq4_eq] at hq4
  have hlive_q4 : q4.ms = none := hq4.1
  have hmem_q4 : q4.mem = q2.mem := hq4.2.1.trans hmem_q3
  have hrsp_q4 : q4.regs.get .rsp = rsp0 := by rw [hq4.2.2.2.2.1, hrsp_q3]; exact val_sub40_add40 _
  have hpc_q4 : q4.rip = execEnv.base + BitVec.ofNat 64 66 := by
    rw [hq4.2.2.1, hpc_q3, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_q4 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base q4.mem := by rw [hmem_q4]; exact hload0_q2
  have hfq4 : execEnv.fetch q4 = some x66 := hExecFetch q4 x66
    (fetchAt_of_loaded _ _ execEnv.base q4 66 x66 hload0_q4 hpc_q4 rfl (by rw [execLinkedBytes_size]; decide))
  have hdisjOut_rsp : ∀ j < 8, ¬Within outAddr 8 (rsp0 + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hDisjOutStack _ (val_within_rsp_sub48 rsp0 _ hrsp_ge hrsp_le j hj rfl) hw
  have hdisj24_rsp := val_disj_sub_rsp rsp0 24 hrsp_ge hrsp_le (by decide) (by decide)
  have hdisj48_rsp := val_disj_sub_rsp rsp0 48 hrsp_ge hrsp_le (by decide) (by decide)
  have hdisj32_rsp := val_disj_sub_rsp rsp0 32 hrsp_ge hrsp_le (by decide) (by decide)
  have hdisj40_rsp := val_disj_sub_rsp rsp0 40 hrsp_ge hrsp_le (by decide) (by decide)
  have hcanon_q4 : canonical (q4.mem.readSize .q (q4.regs.get .rsp)) = true := by
    rw [hrsp_q4, hmem_q4, hmem_q2, readN_writeN_outside_eq _ _ outAddr hfitOut _ hdisjOut_rsp, hst_mem]
    rw [readN_writeN_outside_eq _ _ _ hfit24 _ hdisj24_rsp]
    rw [← addr_self (rsp0 - 48#64), readN_writeN_outside_eq _ _ _ hfit48 _ hdisj48_rsp]
    rw [← addr_self (rsp0 - 32#64), readN_writeN_outside_eq _ _ _ hfit32 _ hdisj32_rsp]
    rw [← addr_self (rsp0 - 40#64), readN_writeN_outside_eq _ _ _ hfit40 _ hdisj40_rsp]
    exact hcanonRet
  let f := X86.step x66 q4
  have hsf := step_ret q4 hlive_q4 hcanon_q4
  have hrunT : Run execEnv.fetch st [(st.rip, x52), (q1.rip, x57), (q2.rip, x60), (q3.rip, x62), (q4.rip, x66)] f :=
    .step hst_live hfst (hq1_eq ▸ .step hlive_q1 hfq1 (hq2_eq ▸ .step hlive_q2 hfq2
      (hq3_eq ▸ .step hlive_q3 hfq3 (hq4_eq ▸ .step hlive_q4 hfq4 (.nil f)))))
  have hobsT : observe st [x52, x57, x60, x62, x66] = [(st, x52), (q1, x57), (q2, x60), (q3, x62), (q4, x66)] := by
    simp [observe, hq1_eq, hq2_eq, hq3_eq, hq4_eq]
  have hq_r0 : accessOf x52 st = [⟨false, st.regs.get .rsp + 8#64, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have hq_r1 : accessOf x57 q1 = [⟨true, q1.regs.get .rsi, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have hq_r2 : accessOf x60 q2 = [] := rfl
  have hq_r3 : accessOf x62 q3 = [] := rfl
  have hq_r4 : accessOf x66 q4 = [⟨false, q4.regs.get .rsp, 8⟩] := rfl
  refine ⟨f, _, hrunT, rfl, hsf.1, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, hobsT, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hq_r0, hq_r1, hq_r2, hq_r3, hq_r4, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, hst_rsp, val_sub40_add8, hrsp_q4]; rfl
  · simp only [List.map_cons, List.map_nil, hobsT, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hq_r0, hq_r1, hq_r2, hq_r3, hq_r4, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_nil, hrsi_q1]; rfl
  · simp only [calls, List.map_cons, List.map_nil, hobsT, List.filterMap_cons, List.filterMap_nil, callName]
  · intro x hx; simp only [List.map_cons, List.map_nil, hobsT, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr hst_rsp
    · exact Or.inr hrsp_q1
    · exact Or.inr hrsp_q2
    · exact Or.inr hrsp_q3
    · exact Or.inl hrsp_q4

private theorem run_exec_tail_slow {execEnv : Contract.Env} {c1Base c2Base c3Base : Val}
    {c2Bytes : ByteArray} {c2InstrAt : Nat → Option Instr} {j1 : Instr}
    {outAddr : Nat} {rsp0 : Val} {mem0 : Mem} {s st : Cpu}
    (hc2sz : c2Bytes.size = j1.len + 4)
    (hc2le : c2Bytes.size ≤ 9)
    (hc2i0 : c2InstrAt 0 = some ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩)
    (hc2i4 : c2InstrAt 4 = some j1)
    (hc2lt : ∀ n i, c2InstrAt n = some i → n < c2Bytes.size)
    (hj1 : ∃ disp, j1 = ⟨.jmp (.rel disp), j1.len⟩ ∧
      c2Base + 4#64 + BitVec.ofNat 64 j1.len + disp = c3Base)
    (hDisj23 : ∀ p, (p - c2Base).toNat < c2Bytes.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (hExecFetch : ∀ st ins, fetchAt (execLinkedBytes (c1Base - (execEnv.base + 23#64)) (c2Base - (execEnv.base + 47#64)))
      (execInstrAt (c1Base - (execEnv.base + 23#64)) (c2Base - (execEnv.base + 47#64))) execEnv.base st = some ins →
      execEnv.fetch st = some ins)
    (hC2Agree : ∀ st ins, c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base st = some ins → execEnv.fetch st = some ins)
    (hload0_st : bytesLoaded (execLinkedBytes (c1Base - (execEnv.base + 23#64)) (c2Base - (execEnv.base + 47#64))) execEnv.base st.mem)
    (hload2_st : bytesLoaded c2Bytes c2Base st.mem)
    (hload3_st : bytesLoaded c3Bytes c3Base st.mem)
    (hst_live : st.ms = none)
    (hst_pc : st.rip = execEnv.base + BitVec.ofNat 64 33)
    (hst_rsp : st.regs.get .rsp = rsp0 - 40#64)
    (hst_mem : st.mem =
      (((mem0.writeN (rsp0 - 40#64) (s.regs.get .rdi) 8).writeN (rsp0 - 32#64) (addr outAddr) 8).writeN
        (rsp0 - 48#64) (execEnv.base + 23#64) 8).writeN (addr (rsp0 - 24#64).toNat) 0#64 8)
    (hfitOut : Fits outAddr 8)
    (hrsp_ge : 48 ≤ rsp0.toNat)
    (hrsp_le : rsp0.toNat ≤ 2 ^ 64 - 8)
    (hStackNoCode : ∀ p, Within (rsp0 - 48#64).toNat 56 p → ¬((p - execEnv.base).toNat < execBytes.size))
    (hStackNoC2 : ∀ p, Within (rsp0 - 48#64).toNat 56 p → ¬((p - c2Base).toNat < c2Bytes.size))
    (hStackNoC3 : ∀ p, Within (rsp0 - 48#64).toNat 56 p → ¬((p - c3Base).toNat < c3Bytes.size))
    (hDisjOutCode : ∀ k < 67, ¬Within outAddr 8 (execEnv.base + BitVec.ofNat 64 k))
    (hDisjOutC3 : ∀ k < 14, ¬Within outAddr 8 (c3Base + BitVec.ofNat 64 k))
    (hDisjOutStack : ∀ p, Within (rsp0 - 48#64).toNat 56 p → ¬Within outAddr 8 p)
    (hcanonRet : canonical (mem0.readSize .q rsp0) = true)
    (hCallee2 : execEnv.calleeName c2Base = "lantern_has_compounding_withdrawal_credential") :
    ∃ f trT, Run execEnv.fetch st trT f ∧ closes 0 trT = true ∧
      f.ms = none ∧ trT.length = 13 ∧
      (accessList (observe st (trT.map Prod.snd))).filter (·.write == false) =
        [⟨false, rsp0 - 40#64, 8⟩, ⟨false, rsp0 - 32#64, 8⟩,
         ⟨false, s.regs.get .rdi + 48#64, 1⟩, ⟨false, rsp0 - 48#64, 8⟩, ⟨false, rsp0, 8⟩] ∧
      (accessList (observe st (trT.map Prod.snd))).filter (·.write == true) =
        [⟨true, rsp0 - 48#64, 8⟩, ⟨true, addr outAddr, 8⟩] ∧
      calls execEnv (observe st (trT.map Prod.snd)) =
        ["lantern_has_compounding_withdrawal_credential"] ∧
      (∀ x ∈ observe st (trT.map Prod.snd),
        x.1.regs.get .rsp = rsp0 ∨ x.1.regs.get .rsp = rsp0 - 40#64 ∨ x.1.regs.get .rsp = rsp0 - 48#64) := by
  let d1 := c1Base - (execEnv.base + 23#64)
  let d2 := c2Base - (execEnv.base + 47#64)
  have hfit24 : Fits (rsp0 - 24#64).toNat 8 := val_sub_fits rsp0 24 hrsp_ge (by decide) (by decide)
  have hfit32 : Fits (rsp0 - 32#64).toNat 8 := val_sub_fits rsp0 32 hrsp_ge (by decide) (by decide)
  have hfit40 : Fits (rsp0 - 40#64).toNat 8 := val_sub_fits rsp0 40 hrsp_ge (by decide) (by decide)
  have hfit48 : Fits (rsp0 - 48#64).toNat 8 := val_sub_fits rsp0 48 hrsp_ge (by decide) (by decide)
  have hfst : execEnv.fetch st = some x33 := hExecFetch st x33
    (fetchAt_of_loaded _ _ execEnv.base st 33 x33 hload0_st hst_pc rfl (by rw [execLinkedBytes_size]; decide))
  obtain ⟨r1, hr1_eq⟩ : ∃ r1 : Cpu, r1 = X86.step x33 st := ⟨_, rfl⟩
  have hr1 := step_mov_load_mem st .rdi .rsp 0#64 4 hst_live
  rw [← hr1_eq] at hr1
  have hlive_r1 : r1.ms = none := hr1.1
  have hmem_r1 : r1.mem = st.mem := hr1.2.1
  have hrsp_r1 : r1.regs.get .rsp = rsp0 - 40#64 := by rw [hr1.2.2.2.2.2 .rsp (by decide), hst_rsp]
  have hrdi_r1 : r1.regs.get .rdi = s.regs.get .rdi := by
    rw [hr1.2.2.2.2.1, hst_rsp, BitVec.add_zero, hst_mem]
    have h24d := val_disj_sub_self rsp0 24 40 hrsp_ge (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
    have h48d := val_disj_sub_self rsp0 48 40 hrsp_ge (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
    have h32d := val_disj_sub_self rsp0 32 40 hrsp_ge (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
    rw [readN_writeN_outside_eq _ _ _ hfit24 _ h24d]
    rw [← addr_self (rsp0 - 48#64), readN_writeN_outside_eq _ _ _ hfit48 _ h48d]
    rw [← addr_self (rsp0 - 32#64), readN_writeN_outside_eq _ _ _ hfit32 _ h32d]
    rw [← addr_self (rsp0 - 40#64), readSize_q_writeN_self _ _ _ (by rw [addr_self]; exact hfit40)]
  have hpc_r1 : r1.rip = execEnv.base + BitVec.ofNat 64 37 := by
    rw [hr1.2.2.1, hst_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_r1 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base r1.mem := by rw [hmem_r1]; exact hload0_st
  have hfr1 : execEnv.fetch r1 = some x37 := hExecFetch r1 x37
    (fetchAt_of_loaded _ _ execEnv.base r1 37 x37 hload0_r1 hpc_r1 rfl (by rw [execLinkedBytes_size]; decide))
  obtain ⟨r2, hr2_eq⟩ : ∃ r2 : Cpu, r2 = X86.step x37 r1 := ⟨_, rfl⟩
  have hr2 := step_mov_load_mem r1 .rsi .rsp 8#64 5 hlive_r1
  rw [← hr2_eq] at hr2
  have hlive_r2 : r2.ms = none := hr2.1
  have hmem_r2 : r2.mem = st.mem := hr2.2.1.trans hmem_r1
  have hrsp_r2 : r2.regs.get .rsp = rsp0 - 40#64 := by rw [hr2.2.2.2.2.2 .rsp (by decide), hrsp_r1]
  have hrdi_r2 : r2.regs.get .rdi = s.regs.get .rdi := by rw [hr2.2.2.2.2.2 .rdi (by decide), hrdi_r1]
  have hrsi_r2 : r2.regs.get .rsi = addr outAddr := by
    rw [hr2.2.2.2.2.1, hrsp_r1, val_sub40_add8, hmem_r1, hst_mem]
    have h24d := val_disj_sub_self rsp0 24 32 hrsp_ge (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
    have h48d := val_disj_sub_self rsp0 48 32 hrsp_ge (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
    rw [readN_writeN_outside_eq _ _ _ hfit24 _ h24d]
    rw [← addr_self (rsp0 - 48#64), readN_writeN_outside_eq _ _ _ hfit48 _ h48d]
    rw [← addr_self (rsp0 - 32#64), readSize_q_writeN_self _ _ _ (by rw [addr_self]; exact hfit32)]
  have hpc_r2 : r2.rip = execEnv.base + BitVec.ofNat 64 42 := by
    rw [hr2.2.2.1, hpc_r1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_r2 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base r2.mem := by rw [hmem_r2]; exact hload0_st
  have hfr2 : execEnv.fetch r2 = some (x42 d2) := hExecFetch r2 (x42 d2)
    (fetchAt_of_loaded _ _ execEnv.base r2 42 (x42 d2) hload0_r2 hpc_r2 rfl (by rw [execLinkedBytes_size]; change 42 + 5 ≤ 67; decide))
  have hcanonC2 : canonical (r2.rip + 5#64 + d2) = true := by
    have ht : r2.rip + 5#64 + d2 = c2Base := by rw [hpc_r2]; exact val_add42_5_disp _ _
    rw [ht]; simpa using bytesLoaded_canonical_at hload2_st 0 (by omega)
  obtain ⟨r3, hr3_eq⟩ : ∃ r3 : Cpu, r3 = X86.step (x42 d2) r2 := ⟨_, rfl⟩
  have hr3 := step_call_rel r2 d2 hlive_r2 hcanonC2
  rw [← hr3_eq] at hr3
  have hlive_r3 : r3.ms = none := hr3.1
  have hmem_r3 : r3.mem = st.mem.writeN (rsp0 - 48#64) (execEnv.base + 47#64) 8 := by
    rw [hr3.2.1, hrsp_r2, val_sub40_sub8, hpc_r2, hmem_r2]; congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrsp_r3 : r3.regs.get .rsp = rsp0 - 48#64 := by rw [hr3.2.2.2.2.1, hrsp_r2, val_sub40_sub8]
  have hrdi_r3 : r3.regs.get .rdi = s.regs.get .rdi := by rw [hr3.2.2.2.2.2 .rdi (by decide), hrdi_r2]
  have hrsi_r3 : r3.regs.get .rsi = addr outAddr := by rw [hr3.2.2.2.2.2 .rsi (by decide), hrsi_r2]
  have hpc_r3 : r3.rip = c2Base := by rw [hr3.2.2.1, hpc_r2]; exact val_add42_5_disp _ _
  have hdisj48_c2 : ∀ k < c2Bytes.size, ¬Within (rsp0 - 48#64).toNat 8 (c2Base + BitVec.ofNat 64 k) := by
    intro k hk hw; apply hStackNoC2 _ (within_sub_56 _ _ 48 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
  have hdisj48_c3 : ∀ k < c3Bytes.size, ¬Within (rsp0 - 48#64).toNat 8 (c3Base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [c3Bytes_size] at hk; apply hStackNoC3 _ (within_sub_56 _ _ 48 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c3Bytes_size]; exact hk
  have hload2_r3 : bytesLoaded c2Bytes c2Base r3.mem := by
    rw [hmem_r3, ← addr_self (rsp0 - 48#64)]; exact writeN_preserves_bytesLoaded hfit48 hload2_st hdisj48_c2
  have hload3_r3 : bytesLoaded c3Bytes c3Base r3.mem := by
    rw [hmem_r3, ← addr_self (rsp0 - 48#64)]; exact writeN_preserves_bytesLoaded hfit48 hload3_st hdisj48_c3
  have hdisjOut_48 : ∀ j < 8, ¬Within outAddr 8 (r3.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw; rw [hrsp_r3] at hw; exact hDisjOutStack _ (val_within_sub48_j rsp0 hrsp_ge j hj) hw
  have hcanonC2Ret : canonical (r3.mem.readSize .q (r3.regs.get .rsp)) = true := by
    rw [hrsp_r3, hmem_r3, ← addr_self (rsp0 - 48#64), readSize_q_writeN_self _ _ _ (by rw [addr_self]; exact hfit48)]
    exact bytesLoaded_canonical_at hload0_st 47 (by rw [execLinkedBytes_size]; omega)
  obtain ⟨fc2, trC2, hrunC2, hclC2, hfc2_live, hfc2_rip, hfc2_rsp, hfc2_regs, hfc2_mem,
      hlenC2, hreadsC2, hwritesC2, hnocallC2, hrspC2⟩ :=
    run_c2_fwd hc2sz hc2i0 hc2i4 hc2lt hj1 hDisj23 hload2_r3 hload3_r3 hlive_r3 hpc_r3
      hrsi_r3 hfitOut hDisjOutC3 hdisjOut_48 hcanonC2Ret
  have hfc2_pc : fc2.rip = execEnv.base + BitVec.ofNat 64 47 := by
    rw [hfc2_rip, hrsp_r3, hmem_r3, ← addr_self (rsp0 - 48#64), readSize_q_writeN_self _ _ _ (by rw [addr_self]; exact hfit48)]
  have hfc2_rsp40 : fc2.regs.get .rsp = rsp0 - 40#64 := by rw [hfc2_rsp, hrsp_r3, val_sub48_add8]
  have hdisj48_exec : ∀ k < (execLinkedBytes d1 d2).size,
      ¬Within (rsp0 - 48#64).toNat 8 (execEnv.base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [execLinkedBytes_size] at hk
    apply hStackNoCode _ (within_sub_56 _ _ 48 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), execBytes_size]; exact hk
  have hload0_fc2 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base fc2.mem := by
    rw [hfc2_mem, hmem_r3, ← addr_self (rsp0 - 48#64)]
    exact writeN_preserves_bytesLoaded hfitOut (writeN_preserves_bytesLoaded hfit48 hload0_st hdisj48_exec)
      (fun k hk => hDisjOutCode k (by rw [execLinkedBytes_size] at hk; exact hk))
  have hff_fc2 : execEnv.fetch fc2 = some x47 := hExecFetch fc2 x47
    (fetchAt_of_loaded _ _ execEnv.base fc2 47 x47 hload0_fc2 hfc2_pc rfl (by rw [execLinkedBytes_size]; decide))
  obtain ⟨q1, hq1_eq⟩ : ∃ q1 : Cpu, q1 = X86.step x47 fc2 := ⟨_, rfl⟩
  have hq1 := step_add_rsp fc2 40#64 4 hfc2_live
  rw [← hq1_eq] at hq1
  have hlive_q1 : q1.ms = none := hq1.1
  have hmem_q1 : q1.mem = fc2.mem := hq1.2.1
  have hrsp_q1 : q1.regs.get .rsp = rsp0 := by rw [hq1.2.2.2.2.1, hfc2_rsp40, val_sub40_add40]
  have hpc_q1 : q1.rip = execEnv.base + BitVec.ofNat 64 51 := by
    rw [hq1.2.2.1, hfc2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_q1 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base q1.mem := by rw [hmem_q1]; exact hload0_fc2
  have hfq1 : execEnv.fetch q1 = some x51 := hExecFetch q1 x51
    (fetchAt_of_loaded _ _ execEnv.base q1 51 x51 hload0_q1 hpc_q1 rfl (by rw [execLinkedBytes_size]; decide))
  have hdisjOut_rsp : ∀ j < 8, ¬Within outAddr 8 (rsp0 + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hDisjOutStack _ (val_within_rsp_sub48 rsp0 _ hrsp_ge hrsp_le j hj rfl) hw
  have hdisj48_rsp := val_disj_sub_rsp rsp0 48 hrsp_ge hrsp_le (by decide) (by decide)
  have hdisj24_rsp := val_disj_sub_rsp rsp0 24 hrsp_ge hrsp_le (by decide) (by decide)
  have hdisj32_rsp := val_disj_sub_rsp rsp0 32 hrsp_ge hrsp_le (by decide) (by decide)
  have hdisj40_rsp := val_disj_sub_rsp rsp0 40 hrsp_ge hrsp_le (by decide) (by decide)
  have hcanon_q1 : canonical (q1.mem.readSize .q (q1.regs.get .rsp)) = true := by
    rw [hrsp_q1, hmem_q1, hfc2_mem, readN_writeN_outside_eq _ _ outAddr hfitOut _ hdisjOut_rsp]
    rw [hmem_r3, ← addr_self (rsp0 - 48#64), readN_writeN_outside_eq _ _ _ hfit48 _ hdisj48_rsp, hst_mem]
    rw [readN_writeN_outside_eq _ _ _ hfit24 _ hdisj24_rsp]
    rw [← addr_self (rsp0 - 48#64), readN_writeN_outside_eq _ _ _ hfit48 _ hdisj48_rsp]
    rw [← addr_self (rsp0 - 32#64), readN_writeN_outside_eq _ _ _ hfit32 _ hdisj32_rsp]
    rw [← addr_self (rsp0 - 40#64), readN_writeN_outside_eq _ _ _ hfit40 _ hdisj40_rsp]
    exact hcanonRet
  let f := X86.step x51 q1
  have hsf := step_ret q1 hlive_q1 hcanon_q1
  have hrunC2_lifted : Run execEnv.fetch r3 trC2 fc2 := run_mono hC2Agree hrunC2
  have hfc2_obs : List.foldl (fun st i => X86.step i st) r3 (trC2.map Prod.snd) = fc2 := run_foldl_eq hrunC2_lifted
  let postTr := [(fc2.rip, x47), (q1.rip, x51)]
  let trT := [(st.rip, x33), (r1.rip, x37), (r2.rip, x42 d2)] ++ (trC2 ++ postTr)
  have hrunPost : Run execEnv.fetch fc2 postTr f :=
    .step hfc2_live hff_fc2 (hq1_eq ▸ .step hlive_q1 hfq1 (.nil f))
  have hrunT : Run execEnv.fetch st trT f :=
    .step hst_live hfst (hr1_eq ▸ .step hlive_r1 hfr1 (hr2_eq ▸ .step hlive_r2 hfr2
      (by rw [← hr3_eq]; exact @run_append execEnv.fetch r3 fc2 f trC2 postTr hrunC2_lifted hrunPost)))
  have hclPost : closes 0 postTr = true := rfl
  have hclT : closes 0 trT = true := by
    simp only [trT, List.cons_append]
    rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl]
    exact @closes_call_append (r2.rip) (x42 d2) trC2 postTr rfl rfl hclC2 hclPost
  have hobs_all : observe st (trT.map Prod.snd) =
      [(st, x33), (r1, x37), (r2, x42 d2)] ++ observe r3 (trC2.map Prod.snd) ++ [(fc2, x47), (q1, x51)] := by
    have hm : trT.map Prod.snd = [x33, x37, x42 d2] ++ (trC2.map Prod.snd ++ [x47, x51]) := by
      simp [trT, postTr, List.map_append, List.map_cons]
    rw [hm, observe_append, observe_append]
    have hpre : observe st [x33, x37, x42 d2] = [(st, x33), (r1, x37), (r2, x42 d2)] := by simp [observe, hr1_eq, hr2_eq]
    have hb : List.foldl (fun st i => X86.step i st) st [x33, x37, x42 d2] = r3 := by
      simp [List.foldl, ← hr1_eq, ← hr2_eq, ← hr3_eq]
    have hc : observe fc2 [x47, x51] = [(fc2, x47), (q1, x51)] := by simp [observe, hq1_eq]
    rw [hpre, hb, hfc2_obs, hc]; simp only [List.append_assoc]
  have hreads_pre : (accessList [(st, x33), (r1, x37), (r2, x42 d2)]).filter (·.write == false) =
      [⟨false, rsp0 - 40#64, 8⟩, ⟨false, rsp0 - 32#64, 8⟩] := by
    simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hst_rsp, hrsp_r1, BitVec.add_zero, val_sub40_add8]
  have hwrites_pre : (accessList [(st, x33), (r1, x37), (r2, x42 d2)]).filter (·.write == true) =
      [⟨true, rsp0 - 48#64, 8⟩] := by
    simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrsp_r2, val_sub40_sub8]
  have hreads_post : (accessList [(fc2, x47), (q1, x51)]).filter (·.write == false) = [⟨false, rsp0, 8⟩] := by
    simp [accessList, accessOf, dataAccesses, operandAccess, hrsp_q1]
  have hwrites_post : (accessList [(fc2, x47), (q1, x51)]).filter (·.write == true) = [] := by
    simp [accessList, accessOf, dataAccesses, operandAccess]
  have hcalls_pre : calls execEnv [(st, x33), (r1, x37), (r2, x42 d2)] =
      ["lantern_has_compounding_withdrawal_credential"] := by
    have ht : r2.rip + BitVec.ofNat 64 (x42 d2).len + d2 = c2Base := by rw [hpc_r2]; exact val_add42_5_disp _ _
    simp [calls, callName, ht, hCallee2]
  have hcalls_c2 : calls execEnv (observe r3 (trC2.map Prod.snd)) = [] := calls_eq_nil_of_no_call _ _ hnocallC2
  have hcalls_post : calls execEnv [(fc2, x47), (q1, x51)] = [] := by simp [calls, callName]
  have hacc : ∀ xs ys : List (Cpu × Instr), accessList (xs ++ ys) = accessList xs ++ accessList ys :=
    fun xs ys => by simp [accessList, List.flatMap_append]
  refine ⟨f, trT, hrunT, hclT, hsf.1, by simp [trT, postTr, hlenC2], ?_, ?_, ?_, ?_⟩
  · rw [hobs_all, hacc, hacc]; simp only [List.filter_append]
    rw [hreads_pre, hreadsC2, hreads_post, hrdi_r3, hrsp_r3]; rfl
  · rw [hobs_all, hacc, hacc]; simp only [List.filter_append]
    rw [hwrites_pre, hwritesC2, hwrites_post, hrsi_r3]; rfl
  · rw [hobs_all, calls_append, calls_append, hcalls_pre, hcalls_c2, hcalls_post]; rfl
  · intro x hx; rw [hobs_all] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hxC2) | (rfl | rfl)
    · exact Or.inr (Or.inl hst_rsp)
    · exact Or.inr (Or.inl hrsp_r1)
    · exact Or.inr (Or.inl hrsp_r2)
    · exact Or.inr (Or.inr ((hrspC2 x hxC2).trans hrsp_r3))
    · exact Or.inr (Or.inl hfc2_rsp40)
    · exact Or.inl hrsp_q1

private theorem c1InstrAt_lt {n : Nat} {i : Instr} (h : c1InstrAt n = some i) : n < c1Bytes.size := by
  by_cases hlt : n < 15
  · rw [c1Bytes_size]; exact hlt
  · exfalso; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [c1InstrAt, Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.instrAt] at h

private theorem execInstrAt_lt {d1 d2 : Val} {n : Nat} {i : Instr}
    (h : execInstrAt d1 d2 n = some i) : n < execBytes.size := by
  by_cases hlt : n < 67
  · rw [execBytes_size]; exact hlt
  · exfalso; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [execInstrAt, Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.instrAt] at h

private theorem run_exec_pre {execEnv : Contract.Env} {c1Base c2Base : Val}
    {outAddr : Nat} {s : Cpu}
    (hExecFetch : ∀ st ins, fetchAt (execLinkedBytes (c1Base - (execEnv.base + 23#64)) (c2Base - (execEnv.base + 47#64)))
      (execInstrAt (c1Base - (execEnv.base + 23#64)) (c2Base - (execEnv.base + 47#64))) execEnv.base st = some ins →
      execEnv.fetch st = some ins)
    (hload0 : bytesLoaded (execLinkedBytes (c1Base - (execEnv.base + 23#64)) (c2Base - (execEnv.base + 47#64))) execEnv.base s.mem)
    (hload1 : bytesLoaded c1Bytes c1Base s.mem)
    (hlive : s.ms = none)
    (hpc : s.rip = execEnv.base)
    (hrsi : s.regs.get .rsi = addr outAddr)
    (hrsp_ge : 48 ≤ (s.regs.get .rsp).toNat)
    (hStackNoCode : ∀ p, Within (s.regs.get .rsp - 48#64).toNat 56 p → ¬((p - execEnv.base).toNat < execBytes.size)) :
    let d1 := c1Base - (execEnv.base + 23#64)
    let d2 := c2Base - (execEnv.base + 47#64)
    ∃ s1 s2 s3 s4 s5 : Cpu,
      s1 = X86.step x0 s ∧ s2 = X86.step x4 s1 ∧ s3 = X86.step x8 s2 ∧
      s4 = X86.step x13 s3 ∧ s5 = X86.step (x18 d1) s4 ∧
      execEnv.fetch s = some x0 ∧ execEnv.fetch s1 = some x4 ∧
      execEnv.fetch s2 = some x8 ∧ execEnv.fetch s3 = some x13 ∧
      execEnv.fetch s4 = some (x18 d1) ∧
      s1.ms = none ∧ s2.ms = none ∧ s3.ms = none ∧ s4.ms = none ∧ s5.ms = none ∧
      s1.regs.get .rsp = s.regs.get .rsp - 40#64 ∧
      s2.regs.get .rsp = s.regs.get .rsp - 40#64 ∧
      s3.regs.get .rsp = s.regs.get .rsp - 40#64 ∧
      s4.regs.get .rsp = s.regs.get .rsp - 40#64 ∧
      s5.regs.get .rsp = s.regs.get .rsp - 48#64 ∧
      s4.rip = execEnv.base + BitVec.ofNat 64 18 ∧
      s5.rip = c1Base ∧
      s5.regs.get .rdi = s.regs.get .rdi ∧
      s5.regs.get .rsi = addr (s.regs.get .rsp - 24#64).toNat ∧
      s5.mem = ((s.mem.writeN (s.regs.get .rsp - 40#64) (s.regs.get .rdi) 8).writeN
        (s.regs.get .rsp - 32#64) (addr outAddr) 8).writeN (s.regs.get .rsp - 48#64) (execEnv.base + 23#64) 8 ∧
      bytesLoaded (execLinkedBytes d1 d2) execEnv.base ((s.mem.writeN (s.regs.get .rsp - 40#64) (s.regs.get .rdi) 8).writeN (s.regs.get .rsp - 32#64) (addr outAddr) 8) := by
  let d1 := c1Base - (execEnv.base + 23#64)
  let d2 := c2Base - (execEnv.base + 47#64)
  have hpc0 : s.rip = execEnv.base + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : execEnv.fetch s = some x0 := hExecFetch s x0
    (fetchAt_of_loaded _ _ execEnv.base s 0 x0 hload0 hpc0 rfl (by rw [execLinkedBytes_size]; decide))
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step x0 s := ⟨_, rfl⟩
  have hs1 := step_sub_rsp s 40#64 4 hlive
  rw [← hs1_eq] at hs1
  have hlive1 : s1.ms = none := hs1.1
  have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp - 40#64 := hs1.2.2.2.2.1
  have hpc1 : s1.rip = execEnv.base + BitVec.ofNat 64 4 := by rw [hs1.2.2.1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_1 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base s1.mem := by rw [hs1.2.1]; exact hload0
  have hf1 : execEnv.fetch s1 = some x4 := hExecFetch s1 x4
    (fetchAt_of_loaded _ _ execEnv.base s1 4 x4 hload0_1 hpc1 rfl (by rw [execLinkedBytes_size]; decide))
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step x4 s1 := ⟨_, rfl⟩
  have hs2 := step_mov_store_mem s1 .rsp 0#64 .rdi 4 hlive1
  rw [← hs2_eq] at hs2
  have hlive2 : s2.ms = none := hs2.1
  have hfit40 : Fits (s.regs.get .rsp - 40#64).toNat 8 := val_sub_fits _ 40 hrsp_ge (by decide) (by decide)
  have hmem2 : s2.mem = s.mem.writeN (s.regs.get .rsp - 40#64) (s.regs.get .rdi) 8 := by
    rw [hs2.2.1, hrsp1, BitVec.add_zero, hs1.2.2.2.2.2 .rdi (by decide), hs1.2.1]
  have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp - 40#64 := by rw [hs2.2.2.2.2, hrsp1]
  have hpc2 : s2.rip = execEnv.base + BitVec.ofNat 64 8 := by rw [hs2.2.2.1, hpc1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hdisj40_exec : ∀ k < (execLinkedBytes d1 d2).size,
      ¬Within (s.regs.get .rsp - 40#64).toNat 8 (execEnv.base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [execLinkedBytes_size] at hk
    apply hStackNoCode _ (within_sub_56 _ _ 40 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), execBytes_size]; exact hk
  have hload0_2 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base s2.mem := by
    rw [hmem2, ← addr_self (s.regs.get .rsp - 40#64)]
    exact writeN_preserves_bytesLoaded hfit40 hload0 hdisj40_exec
  have hf2 : execEnv.fetch s2 = some x8 := hExecFetch s2 x8
    (fetchAt_of_loaded _ _ execEnv.base s2 8 x8 hload0_2 hpc2 rfl (by rw [execLinkedBytes_size]; decide))
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step x8 s2 := ⟨_, rfl⟩
  have hs3 := step_mov_store_mem s2 .rsp 8#64 .rsi 5 hlive2
  rw [← hs3_eq] at hs3
  have hlive3 : s3.ms = none := hs3.1
  have hfit32 : Fits (s.regs.get .rsp - 32#64).toNat 8 := val_sub_fits _ 32 hrsp_ge (by decide) (by decide)
  have hmem3 : s3.mem = s2.mem.writeN (s.regs.get .rsp - 32#64) (addr outAddr) 8 := by
    rw [hs3.2.1, hrsp2, val_sub40_add8, hs2.2.2.2.2, hs1.2.2.2.2.2 .rsi (by decide), hrsi]
  have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp - 40#64 := by rw [hs3.2.2.2.2, hrsp2]
  have hpc3 : s3.rip = execEnv.base + BitVec.ofNat 64 13 := by rw [hs3.2.2.1, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hdisj32_exec : ∀ k < (execLinkedBytes d1 d2).size,
      ¬Within (s.regs.get .rsp - 32#64).toNat 8 (execEnv.base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [execLinkedBytes_size] at hk
    apply hStackNoCode _ (within_sub_56 _ _ 32 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), execBytes_size]; exact hk
  have hload0_3 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base s3.mem := by
    rw [hmem3, ← addr_self (s.regs.get .rsp - 32#64)]
    exact writeN_preserves_bytesLoaded hfit32 hload0_2 hdisj32_exec
  have hf3 : execEnv.fetch s3 = some x13 := hExecFetch s3 x13
    (fetchAt_of_loaded _ _ execEnv.base s3 13 x13 hload0_3 hpc3 rfl (by rw [execLinkedBytes_size]; decide))
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step x13 s3 := ⟨_, rfl⟩
  have hs4 := step_lea_rsp s3 .rsi 16#64 5 hlive3
  rw [← hs4_eq] at hs4
  have hlive4 : s4.ms = none := hs4.1
  have hmem4 : s4.mem = s3.mem := hs4.2.1
  have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp - 40#64 := by rw [hs4.2.2.2.2.2 .rsp (by decide), hrsp3]
  have hrsi4 : s4.regs.get .rsi = s.regs.get .rsp - 24#64 := by rw [hs4.2.2.2.2.1, hrsp3]; exact val_sub40_add16 _
  have hrdi4 : s4.regs.get .rdi = s.regs.get .rdi := by
    rw [hs4.2.2.2.2.2 .rdi (by decide), hs3.2.2.2.2, hs2.2.2.2.2]; exact hs1.2.2.2.2.2 .rdi (by decide)
  have hpc4 : s4.rip = execEnv.base + BitVec.ofNat 64 18 := by rw [hs4.2.2.1, hpc3, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_4 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base s4.mem := by rw [hmem4]; exact hload0_3
  have hf4 : execEnv.fetch s4 = some (x18 d1) := hExecFetch s4 (x18 d1)
    (fetchAt_of_loaded _ _ execEnv.base s4 18 (x18 d1) hload0_4 hpc4 rfl (by rw [execLinkedBytes_size]; change 18 + 5 ≤ 67; decide))
  have hcanonC1 : canonical (s4.rip + 5#64 + d1) = true := by
    have ht : s4.rip + 5#64 + d1 = c1Base := by rw [hpc4]; exact val_add18_5_disp _ _
    rw [ht]; simpa using bytesLoaded_canonical_at hload1 0 (by decide)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step (x18 d1) s4 := ⟨_, rfl⟩
  have hs5 := step_call_rel s4 d1 hlive4 hcanonC1
  rw [← hs5_eq] at hs5
  refine ⟨s1, s2, s3, s4, s5, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq,
    hf0, hf1, hf2, hf3, hf4, hlive1, hlive2, hlive3, hlive4, hs5.1,
    hrsp1, hrsp2, hrsp3, hrsp4, ?_, hpc4, ?_, ?_, ?_, ?_, (by rw [← hmem2, ← hmem3]; exact hload0_3)⟩
  · rw [hs5.2.2.2.2.1, hrsp4, val_sub40_sub8]
  · rw [hs5.2.2.1, hpc4]; exact val_add18_5_disp _ _
  · rw [hs5.2.2.2.2.2 .rdi (by decide), hrdi4]
  · rw [hs5.2.2.2.2.2 .rsi (by decide), hrsi4, addr_self]
  · rw [hs5.2.1, hmem4, hmem3, hmem2, hrsp4, val_sub40_sub8, hpc4]; congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem run_exec_fwd_core {execEnv : Contract.Env} {c1Base c2Base c3Base : Val}
    {c2Bytes : ByteArray} {c2InstrAt : Nat → Option Instr} {j1 : Instr} {outAddr : Nat} {s : Cpu}
    (hc2sz : c2Bytes.size = j1.len + 4)
    (hc2le : c2Bytes.size ≤ 9)
    (hc2i0 : c2InstrAt 0 = some ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩)
    (hc2i4 : c2InstrAt 4 = some j1)
    (hc2lt : ∀ n i, c2InstrAt n = some i → n < c2Bytes.size)
    (hj1 : ∃ disp, j1 = ⟨.jmp (.rel disp), j1.len⟩ ∧
      c2Base + 4#64 + BitVec.ofNat 64 j1.len + disp = c3Base)
    (hDisj01 : ∀ p, (p - execEnv.base).toNat < execBytes.size → ¬((p - c1Base).toNat < c1Bytes.size))
    (hDisj02 : ∀ p, (p - execEnv.base).toNat < execBytes.size → ¬((p - c2Base).toNat < c2Bytes.size))
    (hDisj03 : ∀ p, (p - execEnv.base).toNat < execBytes.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (hDisj12 : ∀ p, (p - c1Base).toNat < c1Bytes.size → ¬((p - c2Base).toNat < c2Bytes.size))
    (hDisj13 : ∀ p, (p - c1Base).toNat < c1Bytes.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (hDisj23 : ∀ p, (p - c2Base).toNat < c2Bytes.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (hFetch : execEnv.fetch = execCombinedFetch
      (execLinkedBytes (c1Base - (execEnv.base + 23#64)) (c2Base - (execEnv.base + 47#64)))
      (execInstrAt (c1Base - (execEnv.base + 23#64)) (c2Base - (execEnv.base + 47#64)))
      execEnv.base c1Base (c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base))
    (hload0 : bytesLoaded (execLinkedBytes (c1Base - (execEnv.base + 23#64)) (c2Base - (execEnv.base + 47#64))) execEnv.base s.mem)
    (hload1 : bytesLoaded c1Bytes c1Base s.mem)
    (hload2 : bytesLoaded c2Bytes c2Base s.mem)
    (hload3 : bytesLoaded c3Bytes c3Base s.mem)
    (hlive : s.ms = none)
    (hpc : s.rip = execEnv.base)
    (hrsi : s.regs.get .rsi = addr outAddr)
    (hfitOut : Fits outAddr 8)
    (hrsp_ge : 48 ≤ (s.regs.get .rsp).toNat)
    (hrsp_le : (s.regs.get .rsp).toNat ≤ 2 ^ 64 - 8)
    (hStackNoCode : ∀ p, Within (s.regs.get .rsp - 48#64).toNat 56 p → ¬((p - execEnv.base).toNat < execBytes.size))
    (hStackNoC1 : ∀ p, Within (s.regs.get .rsp - 48#64).toNat 56 p → ¬((p - c1Base).toNat < c1Bytes.size))
    (hStackNoC2 : ∀ p, Within (s.regs.get .rsp - 48#64).toNat 56 p → ¬((p - c2Base).toNat < c2Bytes.size))
    (hStackNoC3 : ∀ p, Within (s.regs.get .rsp - 48#64).toNat 56 p → ¬((p - c3Base).toNat < c3Bytes.size))
    (hDisjOutCode : ∀ k < 67, ¬Within outAddr 8 (execEnv.base + BitVec.ofNat 64 k))
    (hDisjOutC3 : ∀ k < 14, ¬Within outAddr 8 (c3Base + BitVec.ofNat 64 k))
    (hDisjOutStack : ∀ p, Within (s.regs.get .rsp - 48#64).toNat 56 p → ¬Within outAddr 8 p)
    (hDisjRdi48 : ¬Within (s.regs.get .rsp - 48#64).toNat 56 (s.regs.get .rdi + 48#64))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hCallee1 : execEnv.calleeName c1Base = "lantern_has_eth1_withdrawal_credential")
    (hCallee2 : execEnv.calleeName c2Base = "lantern_has_compounding_withdrawal_credential") :
    ∃ f tr, Run execEnv.fetch s tr f ∧ closes 0 tr = true ∧
      f.ms = none ∧
      tr.length = (if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then 19 else 27) ∧
      (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
        (if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then
          [⟨false, s.regs.get .rdi + 48#64, 1⟩, ⟨false, s.regs.get .rsp - 48#64, 8⟩,
           ⟨false, s.regs.get .rsp - 24#64, 8⟩, ⟨false, s.regs.get .rsp - 32#64, 8⟩,
           ⟨false, s.regs.get .rsp, 8⟩]
        else
          [⟨false, s.regs.get .rdi + 48#64, 1⟩, ⟨false, s.regs.get .rsp - 48#64, 8⟩,
           ⟨false, s.regs.get .rsp - 24#64, 8⟩, ⟨false, s.regs.get .rsp - 40#64, 8⟩,
           ⟨false, s.regs.get .rsp - 32#64, 8⟩, ⟨false, s.regs.get .rdi + 48#64, 1⟩,
           ⟨false, s.regs.get .rsp - 48#64, 8⟩, ⟨false, s.regs.get .rsp, 8⟩]) ∧
      (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) =
        (if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then
          [⟨true, s.regs.get .rsp - 40#64, 8⟩, ⟨true, s.regs.get .rsp - 32#64, 8⟩,
           ⟨true, s.regs.get .rsp - 48#64, 8⟩, ⟨true, s.regs.get .rsp - 24#64, 8⟩,
           ⟨true, s.regs.get .rsi, 8⟩]
        else
          [⟨true, s.regs.get .rsp - 40#64, 8⟩, ⟨true, s.regs.get .rsp - 32#64, 8⟩,
           ⟨true, s.regs.get .rsp - 48#64, 8⟩, ⟨true, s.regs.get .rsp - 24#64, 8⟩,
           ⟨true, s.regs.get .rsp - 48#64, 8⟩, ⟨true, s.regs.get .rsi, 8⟩]) ∧
      calls execEnv (observe s (tr.map Prod.snd)) =
        (if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then
          ["lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential"]) ∧
      (∀ x ∈ observe s (tr.map Prod.snd),
        x.1.regs.get .rsp = s.regs.get .rsp ∨
        x.1.regs.get .rsp = s.regs.get .rsp - 40#64 ∨
        x.1.regs.get .rsp = s.regs.get .rsp - 48#64) := by
  let d1 := c1Base - (execEnv.base + 23#64)
  let d2 := c2Base - (execEnv.base + 47#64)
  have hExecFetch : ∀ st ins, fetchAt (execLinkedBytes d1 d2) (execInstrAt d1 d2) execEnv.base st = some ins →
      execEnv.fetch st = some ins := by
    intro st ins hf; rw [hFetch]; unfold execCombinedFetch Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.combinedFetch; rw [hf]
  have hC1Agree : ∀ st ins, fetchAt c1Bytes c1InstrAt c1Base st = some ins → execEnv.fetch st = some ins := by
    intro st ins hf
    have hc1 : (st.rip - c1Base).toNat < c1Bytes.size := by
      unfold fetchAt at hf; dsimp only at hf
      cases h1 : c1InstrAt (st.rip - c1Base).toNat with
      | some i1 => exact c1InstrAt_lt h1
      | none => rw [h1] at hf; simp at hf
    have hnone0 : fetchAt (execLinkedBytes d1 d2) (execInstrAt d1 d2) execEnv.base st = none := by
      unfold fetchAt; dsimp only
      cases h0 : execInstrAt d1 d2 (st.rip - execEnv.base).toNat with
      | none => simp
      | some ins0 => exfalso; exact hDisj01 st.rip (execInstrAt_lt h0) hc1
    rw [hFetch]; unfold execCombinedFetch Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.combinedFetch
    rw [hnone0, hf]
  have hC2Agree : ∀ st ins, c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base st = some ins → execEnv.fetch st = some ins := by
    intro st ins hf
    have hc2_or_c3 : (st.rip - c2Base).toNat < c2Bytes.size ∨ (st.rip - c3Base).toNat < c3Bytes.size := by
      unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch fetchAt at hf
      dsimp only at hf
      cases h1 : c2InstrAt (st.rip - c2Base).toNat with
      | some i1 => left; exact hc2lt _ _ h1
      | none =>
        rw [h1] at hf; dsimp only [c3InstrAt] at hf ⊢
        cases h2 : Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt (st.rip - c3Base).toNat with
        | some i2 => right; exact c3InstrAt_lt h2
        | none => rw [h2] at hf; simp at hf
    have hnone0 : fetchAt (execLinkedBytes d1 d2) (execInstrAt d1 d2) execEnv.base st = none := by
      unfold fetchAt; dsimp only
      cases h0 : execInstrAt d1 d2 (st.rip - execEnv.base).toNat with
      | none => simp
      | some ins0 =>
        exfalso; have hlt := execInstrAt_lt h0
        rcases hc2_or_c3 with h2 | h3
        · exact hDisj02 st.rip hlt h2
        · exact hDisj03 st.rip hlt h3
    have hnone1 : fetchAt c1Bytes c1InstrAt c1Base st = none := by
      unfold fetchAt; dsimp only
      cases h1 : c1InstrAt (st.rip - c1Base).toNat with
      | none => simp
      | some ins1 =>
        exfalso; have hlt1 := c1InstrAt_lt h1
        rcases hc2_or_c3 with h2 | h3
        · exact hDisj12 st.rip hlt1 h2
        · exact hDisj13 st.rip hlt1 h3
    rw [hFetch]; unfold execCombinedFetch Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.combinedFetch
    rw [hnone0, hnone1]; exact hf
  obtain ⟨s1, s2, s3, s4, s5, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq,
      hf0, hf1, hf2, hf3, hf4, hlive1, hlive2, hlive3, hlive4, hlive5,
      hrsp1, hrsp2, hrsp3, hrsp4, hrsp5, hpc4, hpc5, hrdi5, hrsi5, hmem5, hload0_3⟩ :=
    run_exec_pre hExecFetch hload0 hload1 hlive hpc hrsi hrsp_ge hStackNoCode
  have hfit40 : Fits (s.regs.get .rsp - 40#64).toNat 8 := val_sub_fits _ 40 hrsp_ge (by decide) (by decide)
  have hfit32 : Fits (s.regs.get .rsp - 32#64).toNat 8 := val_sub_fits _ 32 hrsp_ge (by decide) (by decide)
  have hfit48 : Fits (s.regs.get .rsp - 48#64).toNat 8 := val_sub_fits _ 48 hrsp_ge (by decide) (by decide)
  have hfit24 : Fits (s.regs.get .rsp - 24#64).toNat 8 := val_sub_fits _ 24 hrsp_ge (by decide) (by decide)
  have hdisj40_c1 : ∀ k < c1Bytes.size, ¬Within (s.regs.get .rsp - 40#64).toNat 8 (c1Base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [c1Bytes_size] at hk; apply hStackNoC1 _ (within_sub_56 _ _ 40 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c1Bytes_size]; exact hk
  have hdisj32_c1 : ∀ k < c1Bytes.size, ¬Within (s.regs.get .rsp - 32#64).toNat 8 (c1Base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [c1Bytes_size] at hk; apply hStackNoC1 _ (within_sub_56 _ _ 32 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c1Bytes_size]; exact hk
  have hdisj48_c1 : ∀ k < c1Bytes.size, ¬Within (s.regs.get .rsp - 48#64).toNat 8 (c1Base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [c1Bytes_size] at hk; apply hStackNoC1 _ (within_sub_56 _ _ 48 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c1Bytes_size]; exact hk
  have hload1_5 : bytesLoaded c1Bytes c1Base s5.mem := by
    rw [hmem5, ← addr_self (s.regs.get .rsp - 48#64), ← addr_self (s.regs.get .rsp - 32#64), ← addr_self (s.regs.get .rsp - 40#64)]
    exact writeN_preserves_bytesLoaded hfit48 (writeN_preserves_bytesLoaded hfit32
      (writeN_preserves_bytesLoaded hfit40 hload1 hdisj40_c1) hdisj32_c1) hdisj48_c1
  have hdisj24_c1 : ∀ k < 15, ¬Within (s.regs.get .rsp - 24#64).toNat 8 (c1Base + BitVec.ofNat 64 k) := by
    intro k hk hw; apply hStackNoC1 _ (within_sub_56 _ _ 24 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c1Bytes_size]; exact hk
  have hdisj24_48 : ∀ j < 8, ¬Within (s.regs.get .rsp - 24#64).toNat 8 (s5.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw; rw [hrsp5] at hw
    exact val_disj_sub_self (s.regs.get .rsp) 24 48 hrsp_ge (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide)) j hj hw
  have hcanonC1Ret : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
    rw [hrsp5, hmem5, ← addr_self (s.regs.get .rsp - 48#64), readSize_q_writeN_self _ _ _ (by rw [addr_self]; exact hfit48)]
    exact bytesLoaded_canonical_at hload0 23 (by rw [execLinkedBytes_size]; omega)
  obtain ⟨fc1, trC1, hrunC1, hclC1, hfc1_live, hfc1_rip, hfc1_rsp, hfc1_regs, hfc1_mem,
      hlenC1, hreadsC1, hwritesC1, hnocallC1, hrspC1⟩ :=
    run_c1_fwd hload1_5 hlive5 hpc5 hrsi5 hfit24 hdisj24_c1 hdisj24_48 hcanonC1Ret
  have hs5_read48 : s5.mem.read (s.regs.get .rdi + 48#64) = s.mem.read (s.regs.get .rdi + 48#64) := by
    rw [hmem5, ← addr_self (s.regs.get .rsp - 48#64), ← addr_self (s.regs.get .rsp - 32#64), ← addr_self (s.regs.get .rsp - 40#64)]
    have hn48 : ¬Within (s.regs.get .rsp - 48#64).toNat 8 (s.regs.get .rdi + 48#64) := fun hw =>
      hDisjRdi48 (within_sub_56 _ _ 48 (by omega) (by omega) hrsp_ge hw)
    have hn32 : ¬Within (s.regs.get .rsp - 32#64).toNat 8 (s.regs.get .rdi + 48#64) := fun hw =>
      hDisjRdi48 (within_sub_56 _ _ 32 (by omega) (by omega) hrsp_ge hw)
    have hn40 : ¬Within (s.regs.get .rsp - 40#64).toNat 8 (s.regs.get .rdi + 48#64) := fun hw =>
      hDisjRdi48 (within_sub_56 _ _ 40 (by omega) (by omega) hrsp_ge hw)
    rw [writeN_read_outside_within _ _ 8 _ hfit48 _ hn48,
        writeN_read_outside_within _ _ 8 _ hfit32 _ hn32,
        writeN_read_outside_within _ _ 8 _ hfit40 _ hn40]
  have hfc1_pc : fc1.rip = execEnv.base + BitVec.ofNat 64 23 := by
    rw [hfc1_rip, hrsp5, hmem5, ← addr_self (s.regs.get .rsp - 48#64), readSize_q_writeN_self _ _ _ (by rw [addr_self]; exact hfit48)]
  have hfc1_rsp40 : fc1.regs.get .rsp = s.regs.get .rsp - 40#64 := by rw [hfc1_rsp, hrsp5, val_sub48_add8]
  have hdisj48_exec : ∀ k < (execLinkedBytes d1 d2).size,
      ¬Within (s.regs.get .rsp - 48#64).toNat 8 (execEnv.base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [execLinkedBytes_size] at hk; apply hStackNoCode _ (within_sub_56 _ _ 48 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), execBytes_size]; exact hk
  have hdisj24_exec : ∀ k < (execLinkedBytes d1 d2).size,
      ¬Within (s.regs.get .rsp - 24#64).toNat 8 (execEnv.base + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [execLinkedBytes_size] at hk; apply hStackNoCode _ (within_sub_56 _ _ 24 (by omega) (by omega) hrsp_ge hw)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), execBytes_size]; exact hk
  have hload0_fc1 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base fc1.mem := by
    rw [hfc1_mem, hmem5, ← addr_self (s.regs.get .rsp - 48#64)]
    exact writeN_preserves_bytesLoaded hfit24 (writeN_preserves_bytesLoaded hfit48 hload0_3 hdisj48_exec) hdisj24_exec
  have hfc1_mem_canon : fc1.mem =
      (((s.mem.writeN (s.regs.get .rsp - 40#64) (s.regs.get .rdi) 8).writeN (s.regs.get .rsp - 32#64) (addr outAddr) 8).writeN
        (s.regs.get .rsp - 48#64) (execEnv.base + 23#64) 8).writeN (addr (s.regs.get .rsp - 24#64).toNat)
        (if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then 1#64 else 0#64) 8 := by
    rw [hfc1_mem, hrdi5, hs5_read48, hmem5]
  have hf_fc1 : execEnv.fetch fc1 = some x23 := hExecFetch fc1 x23
    (fetchAt_of_loaded _ _ execEnv.base fc1 23 x23 hload0_fc1 hfc1_pc rfl (by rw [execLinkedBytes_size]; decide))
  obtain ⟨p1, hp1_eq⟩ : ∃ p1 : Cpu, p1 = X86.step x23 fc1 := ⟨_, rfl⟩
  have hp1 := step_mov_load_mem fc1 .rax .rsp 16#64 5 hfc1_live
  rw [← hp1_eq] at hp1
  have hlive_p1 : p1.ms = none := hp1.1
  have hmem_p1 : p1.mem = fc1.mem := hp1.2.1
  have hrsp_p1 : p1.regs.get .rsp = s.regs.get .rsp - 40#64 := by rw [hp1.2.2.2.2.2 .rsp (by decide), hfc1_rsp40]
  have hrax_p1 : p1.regs.get .rax = if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then 1#64 else 0#64 := by
    rw [hp1.2.2.2.2.1, hfc1_rsp40, val_sub40_add16, ← addr_self (s.regs.get .rsp - 24#64), hfc1_mem_canon]
    exact readSize_q_writeN_addr _ (s.regs.get .rsp - 24#64).toNat _ hfit24
  have hpc_p1 : p1.rip = execEnv.base + BitVec.ofNat 64 28 := by rw [hp1.2.2.1, hfc1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_p1 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base p1.mem := by rw [hmem_p1]; exact hload0_fc1
  have hf_p1 : execEnv.fetch p1 = some x28 := hExecFetch p1 x28
    (fetchAt_of_loaded _ _ execEnv.base p1 28 x28 hload0_p1 hpc_p1 rfl (by rw [execLinkedBytes_size]; decide))
  obtain ⟨p2, hp2_eq⟩ : ∃ p2 : Cpu, p2 = X86.step x28 p1 := ⟨_, rfl⟩
  have hp2 := step_test_rax p1 hlive_p1
  rw [← hp2_eq] at hp2
  obtain ⟨hlive_p2, hmem_p2', hrip_p2, _, hzf_p2_eq, hregs_p2⟩ := hp2
  have hmem_p2 : p2.mem = fc1.mem := hmem_p2'.trans hmem_p1
  have hrsp_p2 : p2.regs.get .rsp = s.regs.get .rsp - 40#64 := by rw [hregs_p2, hrsp_p1]
  have hpc_p2 : p2.rip = execEnv.base + BitVec.ofNat 64 31 := by rw [hrip_p2, hpc_p1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload0_p2 : bytesLoaded (execLinkedBytes d1 d2) execEnv.base p2.mem := by rw [hmem_p2]; exact hload0_fc1
  have hf_p2 : execEnv.fetch p2 = some x31 := hExecFetch p2 x31
    (fetchAt_of_loaded _ _ execEnv.base p2 31 x31 hload0_p2 hpc_p2 rfl (by rw [execLinkedBytes_size]; decide))
  have hcanon52 : canonical (p2.rip + 2#64 + 0x13#64) = true := by
    have ht : p2.rip + 2#64 + 0x13#64 = execEnv.base + BitVec.ofNat 64 52 := by rw [hpc_p2]; exact val_add31_2_19 _
    rw [ht]; exact bytesLoaded_canonical_at hload0_p2 52 (by rw [execLinkedBytes_size]; omega)
  obtain ⟨p3, hp3_eq⟩ : ∃ p3 : Cpu, p3 = X86.step x31 p2 := ⟨_, rfl⟩
  have hp3 := step_jcc_ne p2 0x13#64 hlive_p2 hcanon52
  rw [← hp3_eq] at hp3
  have hlive_p3 : p3.ms = none := hp3.1
  have hmem_p3 : p3.mem = fc1.mem := hp3.2.1.trans hmem_p2
  have hrsp_p3 : p3.regs.get .rsp = s.regs.get .rsp - 40#64 := by rw [hp3.2.2.2.2, hrsp_p2]
  have hzf_p2 : p2.flags.zf = !(s.mem.read (s.regs.get .rdi + 48#64) == 1#8) := by
    rw [hzf_p2_eq, hrax_p1]; cases s.mem.read (s.regs.get .rdi + 48#64) == 1#8 <;> decide
  have hobs_pre : observe s [x0, x4, x8, x13, x18 d1] = [(s, x0), (s1, x4), (s2, x8), (s3, x13), (s4, x18 d1)] := by
    simp [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
  have hreads_pre : (accessList [(s, x0), (s1, x4), (s2, x8), (s3, x13), (s4, x18 d1)]).filter (·.write == false) = [] := by
    simp [accessList, accessOf, dataAccesses, operandAccess, x0, x4, x8, x13, x18]
  have hwrites_pre : (accessList [(s, x0), (s1, x4), (s2, x8), (s3, x13), (s4, x18 d1)]).filter (·.write == true) =
      [⟨true, s.regs.get .rsp - 40#64, 8⟩, ⟨true, s.regs.get .rsp - 32#64, 8⟩, ⟨true, s.regs.get .rsp - 48#64, 8⟩] := by
    simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, x0, x4, x8, x13, x18,
      hrsp1, hrsp2, hrsp4, BitVec.add_zero, val_sub40_add8, val_sub40_sub8]
  have hcalls_pre : calls execEnv [(s, x0), (s1, x4), (s2, x8), (s3, x13), (s4, x18 d1)] =
      ["lantern_has_eth1_withdrawal_credential"] := by
    have ht : s4.rip + BitVec.ofNat 64 (x18 d1).len + d1 = c1Base := by rw [hpc4]; exact val_add18_5_disp _ _
    simp [calls, x0, x4, x8, x13, x18, callName, ht, hCallee1]
  have hrunC1_lifted : Run execEnv.fetch s5 trC1 fc1 := run_mono hC1Agree hrunC1
  have hfc1_obs : List.foldl (fun st i => X86.step i st) s5 (trC1.map Prod.snd) = fc1 := run_foldl_eq hrunC1_lifted
  have hcalls_c1 : calls execEnv (observe s5 (trC1.map Prod.snd)) = [] := calls_eq_nil_of_no_call _ _ hnocallC1
  have hreads_mid : (accessList [(fc1, x23), (p1, x28), (p2, x31)]).filter (·.write == false) =
      [⟨false, s.regs.get .rsp - 24#64, 8⟩] := by
    simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, x23, x28, x31, hfc1_rsp40, val_sub40_add16]
  have hwrites_mid : (accessList [(fc1, x23), (p1, x28), (p2, x31)]).filter (·.write == true) = [] := by
    simp [accessList, accessOf, dataAccesses, operandAccess, x23, x28, x31]
  have hcalls_mid : calls execEnv [(fc1, x23), (p1, x28), (p2, x31)] = [] := by
    simp [calls, x23, x28, x31, callName]
  have hacc : ∀ xs ys : List (Cpu × Instr), accessList (xs ++ ys) = accessList xs ++ accessList ys :=
    fun xs ys => by simp [accessList, List.flatMap_append]
  by_cases hbEth1 : s.mem.read (s.regs.get .rdi + 48#64) == 1#8
  · have hzfF : p2.flags.zf = false := by rw [hzf_p2, hbEth1]; rfl
    have hpc_p3 : p3.rip = execEnv.base + BitVec.ofNat 64 52 := by
      rw [hp3.2.2.1, hzfF]; simp only [Bool.not_false, ↓reduceIte, hpc_p2]; exact val_add31_2_19 _
    have hmem_p3' : p3.mem =
        (((s.mem.writeN (s.regs.get .rsp - 40#64) (s.regs.get .rdi) 8).writeN (s.regs.get .rsp - 32#64) (addr outAddr) 8).writeN
          (s.regs.get .rsp - 48#64) (execEnv.base + 23#64) 8).writeN (addr (s.regs.get .rsp - 24#64).toNat) 1#64 8 := by
      rw [hmem_p3, hfc1_mem_canon, hbEth1]; rfl
    obtain ⟨f, trT, hrunT, hclT, hlivef, hlenT, hreadsT, hwritesT, hcallsT, hrspT⟩ :=
      run_exec_tail_fast hExecFetch (by rw [hmem_p3]; exact hload0_fc1) hlive_p3 hpc_p3 hrsp_p3
        hmem_p3' hfitOut hrsp_ge hrsp_le hDisjOutCode hDisjOutStack hcanonRet
    let postTr := [(fc1.rip, x23), (p1.rip, x28), (p2.rip, x31)] ++ trT
    let tr := [(s.rip, x0), (s1.rip, x4), (s2.rip, x8), (s3.rip, x13), (s4.rip, x18 d1)] ++ (trC1 ++ postTr)
    have hclPost : closes 0 postTr = true := by
      simp only [postTr, List.cons_append]
      rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl]
      exact hclT
    have hrunPost : Run execEnv.fetch fc1 postTr f :=
      .step hfc1_live hf_fc1 (hp1_eq ▸ .step hlive_p1 hf_p1 (hp2_eq ▸ .step hlive_p2 hf_p2 (hp3_eq ▸ hrunT)))
    have hrun : Run execEnv.fetch s tr f :=
      .step hlive hf0 (hs1_eq ▸ .step hlive1 hf1 (hs2_eq ▸ .step hlive2 hf2
        (hs3_eq ▸ .step hlive3 hf3 (hs4_eq ▸ .step hlive4 hf4
          (by rw [← hs5_eq]; exact @run_append execEnv.fetch s5 fc1 f trC1 postTr hrunC1_lifted hrunPost)))))
    have hcl : closes 0 tr = true := by
      simp only [tr, List.cons_append]
      rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl]
      exact @closes_call_append (s4.rip) (x18 d1) trC1 postTr rfl rfl hclC1 hclPost
    have hobs_all : observe s (tr.map Prod.snd) =
        [(s, x0), (s1, x4), (s2, x8), (s3, x13), (s4, x18 d1)] ++ observe s5 (trC1.map Prod.snd) ++
        [(fc1, x23), (p1, x28), (p2, x31)] ++ observe p3 (trT.map Prod.snd) := by
      have hm : tr.map Prod.snd = [x0, x4, x8, x13, x18 d1] ++ (trC1.map Prod.snd ++ ([x23, x28, x31] ++ trT.map Prod.snd)) := by
        simp [tr, postTr, List.map_append, List.map_cons]
      rw [hm, observe_append, observe_append, observe_append]
      have hb : List.foldl (fun st i => X86.step i st) s [x0, x4, x8, x13, x18 d1] = s5 := by
        dsimp only [List.foldl]; rw [← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq]
      have hc : observe fc1 [x23, x28, x31] = [(fc1, x23), (p1, x28), (p2, x31)] := by simp [observe, hp1_eq, hp2_eq]
      have hd : List.foldl (fun st i => X86.step i st) fc1 [x23, x28, x31] = p3 := by
        simp [List.foldl, ← hp1_eq, ← hp2_eq, ← hp3_eq]
      rw [hobs_pre, hb, hfc1_obs, hc, hd]; simp only [List.append_assoc]
    refine ⟨f, tr, hrun, hcl, hlivef, by simp [tr, postTr, hlenC1, hlenT, hbEth1], ?_, ?_, ?_, ?_⟩
    · rw [hobs_all, hacc, hacc, hacc]; simp only [List.filter_append, hbEth1, ↓reduceIte]
      rw [hreads_pre, hreadsC1, hreads_mid, hreadsT, hrdi5, hrsp5]; rfl
    · rw [hobs_all, hacc, hacc, hacc]; simp only [List.filter_append, hbEth1, ↓reduceIte]
      rw [hwrites_pre, hwritesC1, hwrites_mid, hwritesT, hrsi5, addr_self, ← hrsi]; rfl
    · rw [hobs_all, calls_append, calls_append, calls_append, hcalls_pre, hcalls_c1, hcalls_mid, hcallsT, hbEth1]; rfl
    · intro x hx; rw [hobs_all] at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (((rfl | rfl | rfl | rfl | rfl) | hxC1) | (rfl | rfl | rfl)) | hxT
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hrsp1)
      · exact Or.inr (Or.inl hrsp2)
      · exact Or.inr (Or.inl hrsp3)
      · exact Or.inr (Or.inl hrsp4)
      · exact Or.inr (Or.inr ((hrspC1 x hxC1).trans hrsp5))
      · exact Or.inr (Or.inl hfc1_rsp40)
      · exact Or.inr (Or.inl hrsp_p1)
      · exact Or.inr (Or.inl hrsp_p2)
      · rcases hrspT x hxT with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
  · have hbF := Bool.eq_false_iff.mpr hbEth1
    have hzfT : p2.flags.zf = true := by rw [hzf_p2, hbF]; rfl
    have hpc_p3 : p3.rip = execEnv.base + BitVec.ofNat 64 33 := by
      rw [hp3.2.2.1, hzfT]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc_p2, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmem_p3' : p3.mem =
        (((s.mem.writeN (s.regs.get .rsp - 40#64) (s.regs.get .rdi) 8).writeN (s.regs.get .rsp - 32#64) (addr outAddr) 8).writeN
          (s.regs.get .rsp - 48#64) (execEnv.base + 23#64) 8).writeN (addr (s.regs.get .rsp - 24#64).toNat) 0#64 8 := by
      rw [hmem_p3, hfc1_mem_canon, hbF]; rfl
    have hload2_p3 : bytesLoaded c2Bytes c2Base p3.mem := by
      rw [hmem_p3, hfc1_mem, hmem5, ← addr_self (s.regs.get .rsp - 48#64),
          ← addr_self (s.regs.get .rsp - 32#64), ← addr_self (s.regs.get .rsp - 40#64)]
      have hd40 : ∀ k < c2Bytes.size, ¬Within (s.regs.get .rsp - 40#64).toNat 8 (c2Base + BitVec.ofNat 64 k) := by
        intro k hk hw; apply hStackNoC2 _ (within_sub_56 _ _ 40 (by omega) (by omega) hrsp_ge hw)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
      have hd32 : ∀ k < c2Bytes.size, ¬Within (s.regs.get .rsp - 32#64).toNat 8 (c2Base + BitVec.ofNat 64 k) := by
        intro k hk hw; apply hStackNoC2 _ (within_sub_56 _ _ 32 (by omega) (by omega) hrsp_ge hw)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
      have hd48 : ∀ k < c2Bytes.size, ¬Within (s.regs.get .rsp - 48#64).toNat 8 (c2Base + BitVec.ofNat 64 k) := by
        intro k hk hw; apply hStackNoC2 _ (within_sub_56 _ _ 48 (by omega) (by omega) hrsp_ge hw)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
      have hd24 : ∀ k < c2Bytes.size, ¬Within (s.regs.get .rsp - 24#64).toNat 8 (c2Base + BitVec.ofNat 64 k) := by
        intro k hk hw; apply hStackNoC2 _ (within_sub_56 _ _ 24 (by omega) (by omega) hrsp_ge hw)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
      exact writeN_preserves_bytesLoaded hfit24 (writeN_preserves_bytesLoaded hfit48
        (writeN_preserves_bytesLoaded hfit32 (writeN_preserves_bytesLoaded hfit40 hload2 hd40) hd32) hd48) hd24
    have hload3_p3 : bytesLoaded c3Bytes c3Base p3.mem := by
      rw [hmem_p3, hfc1_mem, hmem5, ← addr_self (s.regs.get .rsp - 48#64),
          ← addr_self (s.regs.get .rsp - 32#64), ← addr_self (s.regs.get .rsp - 40#64)]
      have hd40 : ∀ k < c3Bytes.size, ¬Within (s.regs.get .rsp - 40#64).toNat 8 (c3Base + BitVec.ofNat 64 k) := by
        intro k hk hw; rw [c3Bytes_size] at hk; apply hStackNoC3 _ (within_sub_56 _ _ 40 (by omega) (by omega) hrsp_ge hw)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c3Bytes_size]; exact hk
      have hd32 : ∀ k < c3Bytes.size, ¬Within (s.regs.get .rsp - 32#64).toNat 8 (c3Base + BitVec.ofNat 64 k) := by
        intro k hk hw; rw [c3Bytes_size] at hk; apply hStackNoC3 _ (within_sub_56 _ _ 32 (by omega) (by omega) hrsp_ge hw)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c3Bytes_size]; exact hk
      have hd48 : ∀ k < c3Bytes.size, ¬Within (s.regs.get .rsp - 48#64).toNat 8 (c3Base + BitVec.ofNat 64 k) := by
        intro k hk hw; rw [c3Bytes_size] at hk; apply hStackNoC3 _ (within_sub_56 _ _ 48 (by omega) (by omega) hrsp_ge hw)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c3Bytes_size]; exact hk
      have hd24 : ∀ k < c3Bytes.size, ¬Within (s.regs.get .rsp - 24#64).toNat 8 (c3Base + BitVec.ofNat 64 k) := by
        intro k hk hw; rw [c3Bytes_size] at hk; apply hStackNoC3 _ (within_sub_56 _ _ 24 (by omega) (by omega) hrsp_ge hw)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c3Bytes_size]; exact hk
      exact writeN_preserves_bytesLoaded hfit24 (writeN_preserves_bytesLoaded hfit48
        (writeN_preserves_bytesLoaded hfit32 (writeN_preserves_bytesLoaded hfit40 hload3 hd40) hd32) hd48) hd24
    obtain ⟨f, trT, hrunT, hclT, hlivef, hlenT, hreadsT, hwritesT, hcallsT, hrspT⟩ :=
      run_exec_tail_slow hc2sz hc2le hc2i0 hc2i4 hc2lt hj1 hDisj23 hExecFetch hC2Agree
        (by rw [hmem_p3]; exact hload0_fc1) hload2_p3 hload3_p3 hlive_p3 hpc_p3 hrsp_p3
        hmem_p3' hfitOut hrsp_ge hrsp_le hStackNoCode hStackNoC2 hStackNoC3 hDisjOutCode hDisjOutC3
        hDisjOutStack hcanonRet hCallee2
    let postTr := [(fc1.rip, x23), (p1.rip, x28), (p2.rip, x31)] ++ trT
    let tr := [(s.rip, x0), (s1.rip, x4), (s2.rip, x8), (s3.rip, x13), (s4.rip, x18 d1)] ++ (trC1 ++ postTr)
    have hclPost : closes 0 postTr = true := by
      simp only [postTr, List.cons_append]
      rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl]
      exact hclT
    have hrunPost : Run execEnv.fetch fc1 postTr f :=
      .step hfc1_live hf_fc1 (hp1_eq ▸ .step hlive_p1 hf_p1 (hp2_eq ▸ .step hlive_p2 hf_p2 (hp3_eq ▸ hrunT)))
    have hrun : Run execEnv.fetch s tr f :=
      .step hlive hf0 (hs1_eq ▸ .step hlive1 hf1 (hs2_eq ▸ .step hlive2 hf2
        (hs3_eq ▸ .step hlive3 hf3 (hs4_eq ▸ .step hlive4 hf4
          (by rw [← hs5_eq]; exact @run_append execEnv.fetch s5 fc1 f trC1 postTr hrunC1_lifted hrunPost)))))
    have hcl : closes 0 tr = true := by
      simp only [tr, List.cons_append]
      rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl]
      exact @closes_call_append (s4.rip) (x18 d1) trC1 postTr rfl rfl hclC1 hclPost
    have hobs_all : observe s (tr.map Prod.snd) =
        [(s, x0), (s1, x4), (s2, x8), (s3, x13), (s4, x18 d1)] ++ observe s5 (trC1.map Prod.snd) ++
        [(fc1, x23), (p1, x28), (p2, x31)] ++ observe p3 (trT.map Prod.snd) := by
      have hm : tr.map Prod.snd = [x0, x4, x8, x13, x18 d1] ++ (trC1.map Prod.snd ++ ([x23, x28, x31] ++ trT.map Prod.snd)) := by
        simp [tr, postTr, List.map_append, List.map_cons]
      rw [hm, observe_append, observe_append, observe_append]
      have hb : List.foldl (fun st i => X86.step i st) s [x0, x4, x8, x13, x18 d1] = s5 := by
        dsimp only [List.foldl]; rw [← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq]
      have hc : observe fc1 [x23, x28, x31] = [(fc1, x23), (p1, x28), (p2, x31)] := by simp [observe, hp1_eq, hp2_eq]
      have hd : List.foldl (fun st i => X86.step i st) fc1 [x23, x28, x31] = p3 := by
        simp [List.foldl, ← hp1_eq, ← hp2_eq, ← hp3_eq]
      rw [hobs_pre, hb, hfc1_obs, hc, hd]; simp only [List.append_assoc]
    refine ⟨f, tr, hrun, hcl, hlivef, by simp [tr, postTr, hlenC1, hlenT, hbF], ?_, ?_, ?_, ?_⟩
    · rw [hobs_all, hacc, hacc, hacc]; simp only [List.filter_append, hbF, Bool.false_eq_true, ↓reduceIte]
      rw [hreads_pre, hreadsC1, hreads_mid, hreadsT, hrdi5, hrsp5]; rfl
    · rw [hobs_all, hacc, hacc, hacc]; simp only [List.filter_append, hbF, Bool.false_eq_true, ↓reduceIte]
      rw [hwrites_pre, hwritesC1, hwrites_mid, hwritesT, hrsi5, addr_self, ← hrsi]; rfl
    · rw [hobs_all, calls_append, calls_append, calls_append, hcalls_pre, hcalls_c1, hcalls_mid, hcallsT, hbF]; rfl
    · intro x hx; rw [hobs_all] at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (((rfl | rfl | rfl | rfl | rfl) | hxC1) | (rfl | rfl | rfl)) | hxT
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hrsp1)
      · exact Or.inr (Or.inl hrsp2)
      · exact Or.inr (Or.inl hrsp3)
      · exact Or.inr (Or.inl hrsp4)
      · exact Or.inr (Or.inr ((hrspC1 x hxC1).trans hrsp5))
      · exact Or.inr (Or.inl hfc1_rsp40)
      · exact Or.inr (Or.inl hrsp_p1)
      · exact Or.inr (Or.inl hrsp_p2)
      · rcases hrspT x hxT with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

private theorem exec_trace_info {execEnv : Contract.Env} {outAddr : Nat}
    {s f : Cpu} {tr : List (Val × Instr)}
    (hFix : Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.fixEnv execEnv)
    (hload : execEnv.loaded s.mem)
    (hlive : s.ms = none)
    (hpc : s.rip = execEnv.base)
    (hrsi : s.regs.get .rsi = addr outAddr)
    (hfitOut : Fits outAddr 8)
    (hrsp_ge : 48 ≤ (s.regs.get .rsp).toNat)
    (hrsp_le : (s.regs.get .rsp).toNat ≤ 2 ^ 64 - 8)
    (hStackNoCode : ∀ p, Within (s.regs.get .rsp - 48#64).toNat 56 p → ¬((p - execEnv.base).toNat < execBytes.size))
    (hWriteStack : ∀ p, Within (s.regs.get .rsp - 48#64).toNat 56 p → execEnv.authority.writable p)
    (hDisjOutCode : ∀ k < 67, ¬Within outAddr 8 (execEnv.base + BitVec.ofNat 64 k))
    (hDisjOutC3 : ∀ c3Base : Val, (∀ p, (p - c3Base).toNat < c3Bytes.size → ¬execEnv.authority.writable p) →
      (∀ p, Within outAddr 8 p → execEnv.authority.writable p) →
      ∀ k < 14, ¬Within outAddr 8 (c3Base + BitVec.ofNat 64 k))
    (hWriteOut : ∀ p, Within outAddr 8 p → execEnv.authority.writable p)
    (hDisjOutStack : ∀ p, Within (s.regs.get .rsp - 48#64).toNat 56 p → ¬Within outAddr 8 p)
    (hDisjRdi48 : ¬Within (s.regs.get .rsp - 48#64).toNat 56 (s.regs.get .rdi + 48#64))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hrun : Run execEnv.fetch s tr f)
    (hcl : closes 0 tr = true) :
    f.ms = none ∧
    tr.length = (if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then 19 else 27) ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
      (if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then
        [⟨false, s.regs.get .rdi + 48#64, 1⟩, ⟨false, s.regs.get .rsp - 48#64, 8⟩,
         ⟨false, s.regs.get .rsp - 24#64, 8⟩, ⟨false, s.regs.get .rsp - 32#64, 8⟩,
         ⟨false, s.regs.get .rsp, 8⟩]
      else
        [⟨false, s.regs.get .rdi + 48#64, 1⟩, ⟨false, s.regs.get .rsp - 48#64, 8⟩,
         ⟨false, s.regs.get .rsp - 24#64, 8⟩, ⟨false, s.regs.get .rsp - 40#64, 8⟩,
         ⟨false, s.regs.get .rsp - 32#64, 8⟩, ⟨false, s.regs.get .rdi + 48#64, 1⟩,
         ⟨false, s.regs.get .rsp - 48#64, 8⟩, ⟨false, s.regs.get .rsp, 8⟩]) ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) =
      (if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then
        [⟨true, s.regs.get .rsp - 40#64, 8⟩, ⟨true, s.regs.get .rsp - 32#64, 8⟩,
         ⟨true, s.regs.get .rsp - 48#64, 8⟩, ⟨true, s.regs.get .rsp - 24#64, 8⟩,
         ⟨true, s.regs.get .rsi, 8⟩]
      else
        [⟨true, s.regs.get .rsp - 40#64, 8⟩, ⟨true, s.regs.get .rsp - 32#64, 8⟩,
         ⟨true, s.regs.get .rsp - 48#64, 8⟩, ⟨true, s.regs.get .rsp - 24#64, 8⟩,
         ⟨true, s.regs.get .rsp - 48#64, 8⟩, ⟨true, s.regs.get .rsi, 8⟩]) ∧
    calls execEnv (observe s (tr.map Prod.snd)) =
      (if s.mem.read (s.regs.get .rdi + 48#64) == 1#8 then
        ["lantern_has_eth1_withdrawal_credential"]
      else
        ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential"]) ∧
    (∀ x ∈ observe s (tr.map Prod.snd),
      x.1.regs.get .rsp = s.regs.get .rsp ∨
      x.1.regs.get .rsp = s.regs.get .rsp - 40#64 ∨
      x.1.regs.get .rsp = s.regs.get .rsp - 48#64) := by
  rcases hFix with ⟨_, _, hText, c1Base, c2Base, c3Base, _, _, hC1Name, hC2Name, hC1Auth, hC3Auth,
    hDisj01, hDisj03, hDisj13, hBranch⟩
  have hStackNoC1 : ∀ p, Within (s.regs.get .rsp - 48#64).toNat 56 p → ¬((p - c1Base).toNat < c1Bytes.size) :=
    fun p hst hc => (hC1Auth p hc).2.2 (hWriteStack p hst)
  have hStackNoC3 : ∀ p, Within (s.regs.get .rsp - 48#64).toNat 56 p → ¬((p - c3Base).toNat < c3Bytes.size) :=
    fun p hst hc => (hC3Auth p hc).2.2 (hWriteStack p hst)
  have hDisjOutC3' : ∀ k < 14, ¬Within outAddr 8 (c3Base + BitVec.ofNat 64 k) :=
    hDisjOutC3 c3Base (fun p hp => (hC3Auth p (by simpa [c3Bytes_size] using hp)).2.2) hWriteOut
  rcases hBranch with
    ⟨htarget0, hC2Auth0, hDisj02_0, hDisj12_0, hDisj23_0, hFetch0, hLoad0⟩ |
    ⟨_, hC2Auth1, hDisj02_1, hDisj12_1, hDisj23_1, hFetch1, hLoad1⟩
  · rw [hLoad0] at hload
    have hStackNoC2 : ∀ p, Within (s.regs.get .rsp - 48#64).toNat 56 p → ¬((p - c2Base).toNat < c2Bytes0.size) :=
      fun p hst hc => (hC2Auth0 p hc).2.2 (hWriteStack p hst)
    have hj1 : ∃ disp, (⟨.jmp (.rel (-22#64)), 2⟩ : Instr) = ⟨.jmp (.rel disp), 2⟩ ∧
        c2Base + 4#64 + BitVec.ofNat 64 2 + disp = c3Base :=
      ⟨-22#64, rfl, by rw [htarget0]; bv_omega⟩
    obtain ⟨f', tr', hrun', hcl', hlive', hlen', hreads', hwrites', hcalls', hrsp'⟩ :=
      run_exec_fwd_core (c2Bytes := c2Bytes0) (c2InstrAt := c2InstrAt0) (j1 := ⟨.jmp (.rel (-22#64)), 2⟩)
        (by decide) (by decide) rfl rfl (fun _ _ hi => c2InstrAt0_lt hi) hj1
        (fun p hp => hDisj01 p (by change (p - execEnv.base).toNat < execEnv.textSize; rw [hText]; exact hp))
        (fun p hp => hDisj02_0 p (by change (p - execEnv.base).toNat < execEnv.textSize; rw [hText]; exact hp))
        (fun p hp => hDisj03 p (by change (p - execEnv.base).toNat < execEnv.textSize; rw [hText]; exact hp))
        hDisj12_0 hDisj13 hDisj23_0 hFetch0 hload.1 hload.2.1 hload.2.2.1 hload.2.2.2
        hlive hpc hrsi hfitOut hrsp_ge hrsp_le hStackNoCode hStackNoC1 hStackNoC2 hStackNoC3
        hDisjOutCode hDisjOutC3' hDisjOutStack hDisjRdi48 hcanonRet hC1Name hC2Name
    obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
    exact ⟨hlive', hlen', hreads', hwrites', hcalls', hrsp'⟩
  · rw [hLoad1] at hload
    have hStackNoC2 : ∀ p, Within (s.regs.get .rsp - 48#64).toNat 56 p →
        ¬((p - c2Base).toNat < (c2LinkedBytes1 (c3Base - (c2Base + 9#64))).size) :=
      fun p hst hc => (hC2Auth1 p (by simpa [c2LinkedBytes1_size, c2Bytes1_size] using hc)).2.2 (hWriteStack p hst)
    have hj1 : ∃ disp, (⟨.jmp (.rel (c3Base - (c2Base + 9#64))), 5⟩ : Instr) = ⟨.jmp (.rel disp), 5⟩ ∧
        c2Base + 4#64 + BitVec.ofNat 64 5 + disp = c3Base :=
      ⟨c3Base - (c2Base + 9#64), rfl, by bv_omega⟩
    obtain ⟨f', tr', hrun', hcl', hlive', hlen', hreads', hwrites', hcalls', hrsp'⟩ :=
      run_exec_fwd_core (c2Bytes := c2LinkedBytes1 (c3Base - (c2Base + 9#64)))
        (c2InstrAt := c2InstrAt1 (c3Base - (c2Base + 9#64)))
        (j1 := ⟨.jmp (.rel (c3Base - (c2Base + 9#64))), 5⟩)
        (by rw [c2LinkedBytes1_size]) (by rw [c2LinkedBytes1_size]; decide) rfl rfl
        (fun _ _ hi => by rw [c2LinkedBytes1_size, ← c2Bytes1_size]; exact c2InstrAt1_lt hi) hj1
        (fun p hp => hDisj01 p (by change (p - execEnv.base).toNat < execEnv.textSize; rw [hText]; exact hp))
        (fun p hp => hDisj02_1 p (by change (p - execEnv.base).toNat < execEnv.textSize; rw [hText]; exact hp))
        (fun p hp => hDisj03 p (by change (p - execEnv.base).toNat < execEnv.textSize; rw [hText]; exact hp))
        (fun p hp1 hp2 => hDisj12_1 p hp1 (by simpa [c2LinkedBytes1_size, c2Bytes1_size] using hp2))
        hDisj13
        (fun p hp => hDisj23_1 p (by simpa [c2LinkedBytes1_size, c2Bytes1_size] using hp))
        hFetch1 hload.1 hload.2.1 hload.2.2.1 hload.2.2.2
        hlive hpc hrsi hfitOut hrsp_ge hrsp_le hStackNoCode hStackNoC1 hStackNoC2 hStackNoC3
        hDisjOutCode hDisjOutC3' hDisjOutStack hDisjRdi48 hcanonRet hC1Name hC2Name
    obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
    exact ⟨hlive', hlen', hreads', hwrites', hcalls', hrsp'⟩

private theorem val_sub56_add8 (rsp : Val) : rsp - 56#64 + 8#64 = rsp - 48#64 := by bv_omega
private theorem val_sub56_add16 (rsp : Val) : rsp - 56#64 + 16#64 = rsp - 40#64 := by bv_omega
private theorem val_sub56_add24 (rsp : Val) : rsp - 56#64 + 24#64 = rsp - 32#64 := by bv_omega
private theorem val_sub56_add32 (rsp : Val) : rsp - 56#64 + 32#64 = rsp - 24#64 := by bv_omega
private theorem val_sub56_add56 (rsp : Val) : rsp - 56#64 + 56#64 = rsp := by bv_omega
private theorem val_sub56_sub8 (rsp : Val) : rsp - 56#64 - 8#64 = rsp - 64#64 := by bv_omega

private theorem val_stack_120_of_sub (rsp p : Val) (k : Nat) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hk : k ≤ 112) (hw : Within (rsp - BitVec.ofNat 64 k).toNat 8 p) :
    (p - (rsp + 8 - BitVec.ofNat 64 120)).toNat < 120 := by
  unfold Within at hw; bv_omega

private theorem val_stack_120_of_rsp (rsp p : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (j : Nat) (hj : j < 8) (hp : p = rsp + BitVec.ofNat 64 j) :
    (p - (rsp + 8 - BitVec.ofNat 64 120)).toNat < 120 := by
  subst hp; bv_omega

private theorem val_stack_120_sub40_of_gmb (rsp p : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hw : Within (rsp - 64#64 - 32#64).toNat 40 p) :
    (p - (rsp + 8 - BitVec.ofNat 64 120)).toNat < 120 := by
  unfold Within at hw; bv_omega

private theorem val_stack_120_sub56_of_exec (rsp p : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hw : Within (rsp - 64#64 - 48#64).toNat 56 p) :
    (p - (rsp + 8 - BitVec.ofNat 64 120)).toNat < 120 := by
  unfold Within at hw; bv_omega

private theorem val_disj_120_sub (rsp : Val) (a : Nat) (hge : 112 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (ha : a ≤ 112) (p : Val) (hnot : ¬((p - (rsp + 8 - BitVec.ofNat 64 120)).toNat < 120)) :
    ¬Within (rsp - BitVec.ofNat 64 a).toNat 8 p := by
  intro hw; apply hnot; exact val_stack_120_of_sub rsp p a hge hle ha hw

private theorem val_disj_sub_120_self (rsp : Val) (a : Nat) (hge : 112 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (ha8 : 8 ≤ a) (ha : a ≤ 112) (j : Nat) (hj : j < 8) :
    ¬Within (rsp - BitVec.ofNat 64 a).toNat 8 (rsp + BitVec.ofNat 64 j) := by
  intro hw; unfold Within at hw
  have hle_a : BitVec.ofNat 64 a ≤ rsp := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  rw [BitVec.toNat_sub_of_le hle_a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw
  have hadd : (rsp + BitVec.ofNat 64 j).toNat = rsp.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem val_add_tail (b : Val) (t o : Nat) :
    b + BitVec.ofNat 64 t + BitVec.ofNat 64 o = b + BitVec.ofNat 64 (t + o) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem eval_tail (e : Contract.Env) (m : Memory) (a : Args)
    (callerBytes : ByteArray) (callerInstrAt : Nat → Option Instr) (tailOff : Nat)
    (credVal : Bool) (maxEff : Nat) (hmaxLt : maxEff < 2 ^ 64)
    (hText : e.textSize = callerBytes.size)
    (hLen : callerBytes.size = tailOff + 51)
    (hSizeLt : callerBytes.size < 2 ^ 64)
    (hFetchSub : ∀ s i, fetchAt callerBytes callerInstrAt e.base s = some i → e.fetch s = some i)
    (hi0 : callerInstrAt (tailOff + 0) = some i_ld_rdi0)
    (hi4 : callerInstrAt (tailOff + 4) = some i_ld_rsi8)
    (hi9 : callerInstrAt (tailOff + 9) = some i_ld_rax32)
    (hi14 : callerInstrAt (tailOff + 14) = some i_ld_rdx24)
    (hi19 : callerInstrAt (tailOff + 19) = some i_xor_ecx)
    (hi21 : callerInstrAt (tailOff + 21) = some i_cmp_eff)
    (hi25 : callerInstrAt (tailOff + 25) = some i_cmovne)
    (hi29 : callerInstrAt (tailOff + 29) = some i_cmp_bal)
    (hi32 : callerInstrAt (tailOff + 32) = some i_cmovbe)
    (hi36 : callerInstrAt (tailOff + 36) = some i_ld_rdx16)
    (hi41 : callerInstrAt (tailOff + 41) = some i_st_out)
    (hi44 : callerInstrAt (tailOff + 44) = some i_xor_eax)
    (hi46 : callerInstrAt (tailOff + 46) = some i_add56)
    (hi50 : callerInstrAt (tailOff + 50) = some i_ret)
    (he : spec.entry m a) (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 120)
    (st : Cpu) (hst_live : st.ms = none)
    (hst_pc : st.rip = e.base + BitVec.ofNat 64 tailOff)
    (hst_rsp : st.regs.get .rsp = e.cpu.regs.get .rsp - 56#64)
    (hst_df : st.flags.df = false)
    (hst_saved : ∀ g ∈ sysvCalleeSaved, st.regs.get g = e.cpu.regs.get g)
    (hst_load : bytesLoaded callerBytes e.base st.mem)
    (hst_slot0 : st.mem.readSize .q (e.cpu.regs.get .rsp - 56#64) = addr a.validator)
    (hst_slot8 : st.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = addr a.balance)
    (hst_slot16 : st.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.out)
    (hst_slot24 : st.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = BitVec.ofNat 64 maxEff)
    (hst_slot32 : st.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = if credVal then 1#64 else 0#64)
    (hst_ret : st.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hst_mem : ∀ p, ¬stack e p → st.mem.read p = m p) :
    let resBool := credVal && decide (u64At m (a.validator + 80) = maxEff) && decide (maxEff < u64At m a.balance)
    ∃ f trT, Run e.fetch st trT f ∧ closes 0 trT = true ∧ trT.length = 14 ∧
      Returned e f ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      HoldsU64 f.mem.read a.out (if resBool then 1 else 0) ∧
      (∀ p, ¬stack e p → ¬Within a.out 8 p → f.mem.read p = m p) ∧
      (accessList (observe st (trT.map Prod.snd))).filter (·.write == false) =
        [⟨false, e.cpu.regs.get .rsp - 56#64, 8⟩,
         ⟨false, e.cpu.regs.get .rsp - 48#64, 8⟩,
         ⟨false, e.cpu.regs.get .rsp - 24#64, 8⟩,
         ⟨false, e.cpu.regs.get .rsp - 32#64, 8⟩,
         ⟨false, addr (a.validator + 80), 8⟩,
         ⟨false, addr a.balance, 8⟩,
         ⟨false, e.cpu.regs.get .rsp - 40#64, 8⟩,
         ⟨false, e.cpu.regs.get .rsp, 8⟩] ∧
      (accessList (observe st (trT.map Prod.snd))).filter (·.write == true) =
        [⟨true, addr a.out, 8⟩] ∧
      calls e (observe st (trT.map Prod.snd)) = [] ∧
      (∀ x ∈ observe st (trT.map Prod.snd),
        x.1.regs.get .rsp = e.cpu.regs.get .rsp ∨ x.1.regs.get .rsp = e.cpu.regs.get .rsp - 56#64) := by
  have hrsp_ge : 112 ≤ (e.cpu.regs.get .rsp).toNat := by have := hadm.stackFits; rw [hbound] at this; omega
  have hrsp_le : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8 := by have := hadm.stackFits; omega
  have hf0 : e.fetch st = some i_ld_rdi0 := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base st (tailOff + 0) i_ld_rdi0 hst_load (by simpa using hst_pc) hi0 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  obtain ⟨q1, hq1_eq⟩ : ∃ q1 : Cpu, q1 = X86.step i_ld_rdi0 st := ⟨_, rfl⟩
  have hq1 := step_mov_load_mem st .rdi .rsp 0#64 4 hst_live
  have hq1_eq' : q1 = X86.step ⟨.mov .q (.reg .rdi false) (.mem { base := some .rsp, disp := 0#64 }), 4⟩ st := hq1_eq
  rw [← hq1_eq'] at hq1
  have hrdi_q1 : q1.regs.get .rdi = addr a.validator := by
    rw [hq1.2.2.2.2.1, hst_rsp, BitVec.add_zero]; exact hst_slot0
  have hrsp_q1 : q1.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hq1.2.2.2.2.2 .rsp (by decide), hst_rsp]
  have hpc_q1 : q1.rip = e.base + BitVec.ofNat 64 (tailOff + 4) := by rw [hq1.2.2.1, hst_pc]; exact val_add_tail _ _ _
  have hf1 : e.fetch q1 = some i_ld_rsi8 := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base q1 (tailOff + 4) i_ld_rsi8 (by rw [hq1.2.1]; exact hst_load) hpc_q1 hi4 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  obtain ⟨q2, hq2_eq⟩ : ∃ q2 : Cpu, q2 = X86.step i_ld_rsi8 q1 := ⟨_, rfl⟩
  have hq2 := step_mov_load_mem q1 .rsi .rsp 8#64 5 hq1.1
  rw [← hq2_eq] at hq2
  have hrsi_q2 : q2.regs.get .rsi = addr a.balance := by
    rw [hq2.2.2.2.2.1, hq1.2.1, hrsp_q1, val_sub56_add8]; exact hst_slot8
  have hrdi_q2 : q2.regs.get .rdi = addr a.validator := by rw [hq2.2.2.2.2.2 .rdi (by decide), hrdi_q1]
  have hrsp_q2 : q2.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hq2.2.2.2.2.2 .rsp (by decide), hrsp_q1]
  have hpc_q2 : q2.rip = e.base + BitVec.ofNat 64 (tailOff + 9) := by rw [hq2.2.2.1, hpc_q1]; exact val_add_tail _ _ _
  have hf2 : e.fetch q2 = some i_ld_rax32 := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base q2 (tailOff + 9) i_ld_rax32 (by rw [hq2.2.1, hq1.2.1]; exact hst_load) hpc_q2 hi9 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  obtain ⟨q3, hq3_eq⟩ : ∃ q3 : Cpu, q3 = X86.step i_ld_rax32 q2 := ⟨_, rfl⟩
  have hq3 := step_mov_load_mem q2 .rax .rsp 32#64 5 hq2.1
  rw [← hq3_eq] at hq3
  have hrax_q3 : q3.regs.get .rax = if credVal then 1#64 else 0#64 := by
    rw [hq3.2.2.2.2.1, hq2.2.1, hq1.2.1, hrsp_q2, val_sub56_add32]; exact hst_slot32
  have hrdi_q3 : q3.regs.get .rdi = addr a.validator := by rw [hq3.2.2.2.2.2 .rdi (by decide), hrdi_q2]
  have hrsi_q3 : q3.regs.get .rsi = addr a.balance := by rw [hq3.2.2.2.2.2 .rsi (by decide), hrsi_q2]
  have hrsp_q3 : q3.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hq3.2.2.2.2.2 .rsp (by decide), hrsp_q2]
  have hpc_q3 : q3.rip = e.base + BitVec.ofNat 64 (tailOff + 14) := by rw [hq3.2.2.1, hpc_q2]; exact val_add_tail _ _ _
  have hf3 : e.fetch q3 = some i_ld_rdx24 := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base q3 (tailOff + 14) i_ld_rdx24 (by rw [hq3.2.1, hq2.2.1, hq1.2.1]; exact hst_load) hpc_q3 hi14 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  obtain ⟨q4, hq4_eq⟩ : ∃ q4 : Cpu, q4 = X86.step i_ld_rdx24 q3 := ⟨_, rfl⟩
  have hq4 := step_mov_load_mem q3 .rdx .rsp 24#64 5 hq3.1
  rw [← hq4_eq] at hq4
  have hrdx_q4 : q4.regs.get .rdx = BitVec.ofNat 64 maxEff := by
    rw [hq4.2.2.2.2.1, hq3.2.1, hq2.2.1, hq1.2.1, hrsp_q3, val_sub56_add24]; exact hst_slot24
  have hrax_q4 : q4.regs.get .rax = if credVal then 1#64 else 0#64 := by rw [hq4.2.2.2.2.2 .rax (by decide), hrax_q3]
  have hrdi_q4 : q4.regs.get .rdi = addr a.validator := by rw [hq4.2.2.2.2.2 .rdi (by decide), hrdi_q3]
  have hrsi_q4 : q4.regs.get .rsi = addr a.balance := by rw [hq4.2.2.2.2.2 .rsi (by decide), hrsi_q3]
  have hrsp_q4 : q4.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hq4.2.2.2.2.2 .rsp (by decide), hrsp_q3]
  have hpc_q4 : q4.rip = e.base + BitVec.ofNat 64 (tailOff + 19) := by rw [hq4.2.2.1, hpc_q3]; exact val_add_tail _ _ _
  have hf4 : e.fetch q4 = some i_xor_ecx := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base q4 (tailOff + 19) i_xor_ecx (by rw [hq4.2.1, hq3.2.1, hq2.2.1, hq1.2.1]; exact hst_load) hpc_q4 hi19 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  obtain ⟨q5, hq5_eq⟩ : ∃ q5 : Cpu, q5 = X86.step i_xor_ecx q4 := ⟨_, rfl⟩
  have hq5 := step_xor_d_self q4 .rcx 2 hq4.1
  rw [← hq5_eq] at hq5
  have hrcx_q5 : q5.regs.get .rcx = 0#64 := hq5.2.2.2.2.1
  have hrdx_q5 : q5.regs.get .rdx = BitVec.ofNat 64 maxEff := by rw [hq5.2.2.2.2.2 .rdx (by decide), hrdx_q4]
  have hrax_q5 : q5.regs.get .rax = if credVal then 1#64 else 0#64 := by rw [hq5.2.2.2.2.2 .rax (by decide), hrax_q4]
  have hrdi_q5 : q5.regs.get .rdi = addr a.validator := by rw [hq5.2.2.2.2.2 .rdi (by decide), hrdi_q4]
  have hrsi_q5 : q5.regs.get .rsi = addr a.balance := by rw [hq5.2.2.2.2.2 .rsi (by decide), hrsi_q4]
  have hrsp_q5 : q5.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hq5.2.2.2.2.2 .rsp (by decide), hrsp_q4]
  have hpc_q5 : q5.rip = e.base + BitVec.ofNat 64 (tailOff + 21) := by rw [hq5.2.2.1, hpc_q4]; exact val_add_tail _ _ _
  have hmem_q5 : q5.mem = st.mem := by rw [hq5.2.1, hq4.2.1, hq3.2.1, hq2.2.1, hq1.2.1]
  have hf5 : e.fetch q5 = some i_cmp_eff := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base q5 (tailOff + 21) i_cmp_eff (by rw [hmem_q5]; exact hst_load) hpc_q5 hi21 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  obtain ⟨q6, hq6_eq⟩ : ∃ q6 : Cpu, q6 = X86.step i_cmp_eff q5 := ⟨_, rfl⟩
  have hq6 := step_cmp_q_mem_reg q5 .rdi 0x50#64 .rdx 4 hq5.1
  rw [← hq6_eq] at hq6
  have hmem_q6 : q6.mem = st.mem := hq6.2.1.trans hmem_q5
  have hrcx_q6 : q6.regs.get .rcx = 0#64 := by rw [hq6.2.2.2.2.2, hrcx_q5]
  have hrdx_q6 : q6.regs.get .rdx = BitVec.ofNat 64 maxEff := by rw [hq6.2.2.2.2.2, hrdx_q5]
  have hrax_q6 : q6.regs.get .rax = if credVal then 1#64 else 0#64 := by rw [hq6.2.2.2.2.2, hrax_q5]
  have hrsi_q6 : q6.regs.get .rsi = addr a.balance := by rw [hq6.2.2.2.2.2, hrsi_q5]
  have hrsp_q6 : q6.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hq6.2.2.2.2.2, hrsp_q5]
  have hpc_q6 : q6.rip = e.base + BitVec.ofNat 64 (tailOff + 25) := by rw [hq6.2.2.1, hpc_q5]; exact val_add_tail _ _ _
  have hv_fit : Fits a.validator 128 := he.2.2.1
  have hv80_fit : Fits (a.validator + 80) 8 := by unfold Fits at hv_fit ⊢; omega
  have hrdi80_eq : q5.regs.get .rdi + 0x50#64 = addr (a.validator + 80) := by
    rw [hrdi_q5]; exact addr_add_nat a.validator 80 (by unfold Fits at hv_fit; omega)
  have hread_eff : q5.mem.readSize .q (q5.regs.get .rdi + 0x50#64) = e.cpu.mem.readSize .q (addr (a.validator + 80)) := by
    rw [hrdi80_eq, hmem_q5]
    apply readSize_q_eq_of_bytes
    intro j hj
    have hns : ¬stack e (addr (a.validator + 80) + BitVec.ofNat 64 j) := by
      intro hs; apply (hadm.stackApart _ hs).2.1; left
      rw [← addr_add_nat a.validator 80 (by unfold Fits at hv_fit; omega), BitVec.add_assoc, ← BitVec.ofNat_add]
      exact within_of_add hv_fit (by omega)
    rw [hst_mem _ hns, hadm.memory]
  have hread_eff_nat : (q5.mem.readSize .q (q5.regs.get .rdi + 0x50#64)).toNat = u64At m (a.validator + 80) := by
    rw [hread_eff]; exact u64At_eq_readSize_q e.cpu.mem m hadm.memory (a.validator + 80) hv80_fit
  have heff_bv : (q5.mem.readSize .q (q5.regs.get .rdi + 0x50#64) == BitVec.ofNat 64 maxEff) =
      decide (u64At m (a.validator + 80) = maxEff) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, ← hread_eff_nat]
    constructor
    · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmaxLt]
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmaxLt]
  have hne_q6 : Cc.eval .ne q6.flags = !decide (u64At m (a.validator + 80) = maxEff) := by
    rw [hq6.2.2.2.2.1, hrdx_q5, cc_ne_cmp_q]
    apply Bool.eq_iff_iff.mpr
    have hb : (q5.mem.readSize .q (q5.regs.get .rdi + 0x50#64) = BitVec.ofNat 64 maxEff) ↔
        (u64At m (a.validator + 80) = maxEff) := by
      rw [← beq_iff_eq, heff_bv]; simp
    simp [hb]
  have hf6 : e.fetch q6 = some i_cmovne := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base q6 (tailOff + 25) i_cmovne (by rw [hmem_q6]; exact hst_load) hpc_q6 hi25 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  obtain ⟨q7, hq7_eq⟩ : ∃ q7 : Cpu, q7 = X86.step i_cmovne q6 := ⟨_, rfl⟩
  have hq7 := step_cmov_q q6 .ne .rax .rcx 4 hq6.1
  rw [← hq7_eq] at hq7
  have hmem_q7 : q7.mem = st.mem := hq7.2.1.trans hmem_q6
  have hrax_q7 : q7.regs.get .rax =
      if credVal && decide (u64At m (a.validator + 80) = maxEff) then 1#64 else 0#64 := by
    rw [hq7.2.2.2.2.1, hne_q6, hrcx_q6, hrax_q6]
    cases credVal <;> cases decide (u64At m (a.validator + 80) = maxEff) <;> rfl
  have hrcx_q7 : q7.regs.get .rcx = 0#64 := by rw [hq7.2.2.2.2.2 .rcx (by decide), hrcx_q6]
  have hrdx_q7 : q7.regs.get .rdx = BitVec.ofNat 64 maxEff := by rw [hq7.2.2.2.2.2 .rdx (by decide), hrdx_q6]
  have hrsi_q7 : q7.regs.get .rsi = addr a.balance := by rw [hq7.2.2.2.2.2 .rsi (by decide), hrsi_q6]
  have hrsp_q7 : q7.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hq7.2.2.2.2.2 .rsp (by decide), hrsp_q6]
  have hpc_q7 : q7.rip = e.base + BitVec.ofNat 64 (tailOff + 29) := by rw [hq7.2.2.1, hpc_q6]; exact val_add_tail _ _ _
  have hf7 : e.fetch q7 = some i_cmp_bal := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base q7 (tailOff + 29) i_cmp_bal (by rw [hmem_q7]; exact hst_load) hpc_q7 hi29 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  obtain ⟨q8, hq8_eq⟩ : ∃ q8 : Cpu, q8 = X86.step i_cmp_bal q7 := ⟨_, rfl⟩
  have hq8 := step_cmp_q_mem_reg q7 .rsi 0#64 .rdx 3 hq7.1
  have hq8_eq' : q8 = X86.step ⟨.bin .cmp .q (.mem { base := some .rsi, disp := 0#64 }) (.reg .rdx false), 3⟩ q7 := hq8_eq
  rw [← hq8_eq'] at hq8
  have hmem_q8 : q8.mem = st.mem := hq8.2.1.trans hmem_q7
  have hrcx_q8 : q8.regs.get .rcx = 0#64 := by rw [hq8.2.2.2.2.2, hrcx_q7]
  have hrax_q8 : q8.regs.get .rax =
      if credVal && decide (u64At m (a.validator + 80) = maxEff) then 1#64 else 0#64 := by rw [hq8.2.2.2.2.2, hrax_q7]
  have hrsp_q8 : q8.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hq8.2.2.2.2.2, hrsp_q7]
  have hpc_q8 : q8.rip = e.base + BitVec.ofNat 64 (tailOff + 32) := by rw [hq8.2.2.1, hpc_q7]; exact val_add_tail _ _ _
  have hb_fit : Fits a.balance 8 := he.2.2.2.2.1
  have hread_bal : q7.mem.readSize .q (q7.regs.get .rsi + 0#64) = e.cpu.mem.readSize .q (addr a.balance) := by
    rw [hrsi_q7, BitVec.add_zero, hmem_q7]
    apply readSize_q_eq_of_bytes
    intro j hj
    have hns : ¬stack e (addr a.balance + BitVec.ofNat 64 j) := by
      intro hs; apply (hadm.stackApart _ hs).2.1; right
      exact within_of_add hb_fit hj
    rw [hst_mem _ hns, hadm.memory]
  have hread_bal_nat : (q7.mem.readSize .q (q7.regs.get .rsi + 0#64)).toNat = u64At m a.balance := by
    rw [hread_bal]; exact u64At_eq_readSize_q e.cpu.mem m hadm.memory a.balance hb_fit
  have hbe_q8 : Cc.eval .be q8.flags = !decide (maxEff < u64At m a.balance) := by
    rw [hq8.2.2.2.2.1, hrdx_q7, cc_be_cmp_q, hread_bal_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmaxLt]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  have hf8 : e.fetch q8 = some i_cmovbe := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base q8 (tailOff + 32) i_cmovbe (by rw [hmem_q8]; exact hst_load) hpc_q8 hi32 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  obtain ⟨q9, hq9_eq⟩ : ∃ q9 : Cpu, q9 = X86.step i_cmovbe q8 := ⟨_, rfl⟩
  have hq9 := step_cmov_q q8 .be .rax .rcx 4 hq8.1
  rw [← hq9_eq] at hq9
  have hmem_q9 : q9.mem = st.mem := hq9.2.1.trans hmem_q8
  have hrax_q9 : q9.regs.get .rax =
      if credVal && decide (u64At m (a.validator + 80) = maxEff) && decide (maxEff < u64At m a.balance) then 1#64 else 0#64 := by
    rw [hq9.2.2.2.2.1, hbe_q8, hrcx_q8, hrax_q8]
    cases credVal <;> cases decide (u64At m (a.validator + 80) = maxEff) <;> cases decide (maxEff < u64At m a.balance) <;> rfl
  have hrsp_q9 : q9.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hq9.2.2.2.2.2 .rsp (by decide), hrsp_q8]
  have hpc_q9 : q9.rip = e.base + BitVec.ofNat 64 (tailOff + 36) := by rw [hq9.2.2.1, hpc_q8]; exact val_add_tail _ _ _
  have hf9 : e.fetch q9 = some i_ld_rdx16 := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base q9 (tailOff + 36) i_ld_rdx16 (by rw [hmem_q9]; exact hst_load) hpc_q9 hi36 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  obtain ⟨q10, hq10_eq⟩ : ∃ q10 : Cpu, q10 = X86.step i_ld_rdx16 q9 := ⟨_, rfl⟩
  have hq10 := step_mov_load_mem q9 .rdx .rsp 16#64 5 hq9.1
  rw [← hq10_eq] at hq10
  have hmem_q10 : q10.mem = st.mem := hq10.2.1.trans hmem_q9
  have hrdx_q10 : q10.regs.get .rdx = addr a.out := by
    rw [hq10.2.2.2.2.1, hmem_q9, hrsp_q9, val_sub56_add16]; exact hst_slot16
  have hrax_q10 : q10.regs.get .rax =
      if credVal && decide (u64At m (a.validator + 80) = maxEff) && decide (maxEff < u64At m a.balance) then 1#64 else 0#64 := by
    rw [hq10.2.2.2.2.2 .rax (by decide), hrax_q9]
  have hrsp_q10 : q10.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hq10.2.2.2.2.2 .rsp (by decide), hrsp_q9]
  have hpc_q10 : q10.rip = e.base + BitVec.ofNat 64 (tailOff + 41) := by rw [hq10.2.2.1, hpc_q9]; exact val_add_tail _ _ _
  have hf10 : e.fetch q10 = some i_st_out := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base q10 (tailOff + 41) i_st_out (by rw [hmem_q10]; exact hst_load) hpc_q10 hi41 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  obtain ⟨q11, hq11_eq⟩ : ∃ q11 : Cpu, q11 = X86.step i_st_out q10 := ⟨_, rfl⟩
  have hq11 := step_mov_store_mem q10 .rdx 0#64 .rax 3 hq10.1
  have hq11_eq' : q11 = X86.step ⟨.mov .q (.mem { base := some .rdx, disp := 0#64 }) (.reg .rax false), 3⟩ q10 := hq11_eq
  rw [← hq11_eq'] at hq11
  have hout_fit : Fits a.out 8 := he.2.2.2.2.2.2.1
  have hmem_q11 : q11.mem = st.mem.writeN (addr a.out) (q10.regs.get .rax) 8 := by
    rw [hq11.2.1, hrdx_q10, BitVec.add_zero, hmem_q10]
  have hrsp_q11 : q11.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hq11.2.2.2.2, hrsp_q10]
  have hpc_q11 : q11.rip = e.base + BitVec.ofNat 64 (tailOff + 44) := by rw [hq11.2.2.1, hpc_q10]; exact val_add_tail _ _ _
  have hdisj_out_code : ∀ k < callerBytes.size, ¬Within a.out 8 (e.base + BitVec.ofNat 64 k) := by
    intro k hk hw; apply hadm.dataApart _ hw
    change ((e.base + BitVec.ofNat 64 k) - e.base).toNat < e.textSize
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hText]; exact hk
  have hload_q11 : bytesLoaded callerBytes e.base q11.mem := by
    rw [hmem_q11]; exact writeN_preserves_bytesLoaded hout_fit hst_load hdisj_out_code
  have hf11 : e.fetch q11 = some i_xor_eax := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base q11 (tailOff + 44) i_xor_eax hload_q11 hpc_q11 hi44 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  obtain ⟨q12, hq12_eq⟩ : ∃ q12 : Cpu, q12 = X86.step i_xor_eax q11 := ⟨_, rfl⟩
  have hq12 := step_xor_d_self q11 .rax 2 hq11.1
  rw [← hq12_eq] at hq12
  have hmem_q12 : q12.mem = q11.mem := hq12.2.1
  have hrax_q12 : q12.regs.get .rax = 0#64 := hq12.2.2.2.2.1
  have hrsp_q12 : q12.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hq12.2.2.2.2.2 .rsp (by decide), hrsp_q11]
  have hpc_q12 : q12.rip = e.base + BitVec.ofNat 64 (tailOff + 46) := by rw [hq12.2.2.1, hpc_q11]; exact val_add_tail _ _ _
  have hload_q12 : bytesLoaded callerBytes e.base q12.mem := by rw [hmem_q12]; exact hload_q11
  have hf12 : e.fetch q12 = some i_add56 := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base q12 (tailOff + 46) i_add56 hload_q12 hpc_q12 hi46 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  obtain ⟨q13, hq13_eq⟩ : ∃ q13 : Cpu, q13 = X86.step i_add56 q12 := ⟨_, rfl⟩
  have hq13 := step_add_rsp q12 56#64 4 hq12.1
  rw [← hq13_eq] at hq13
  have hmem_q13 : q13.mem = q11.mem := hq13.2.1.trans hmem_q12
  have hrsp_q13 : q13.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hq13.2.2.2.2.1, hrsp_q12, val_sub56_add56]
  have hpc_q13 : q13.rip = e.base + BitVec.ofNat 64 (tailOff + 50) := by rw [hq13.2.2.1, hpc_q12]; exact val_add_tail _ _ _
  have hload_q13 : bytesLoaded callerBytes e.base q13.mem := by rw [hmem_q13]; exact hload_q11
  have hf13 : e.fetch q13 = some i_ret := hFetchSub _ _
    (fetchAt_of_loaded callerBytes callerInstrAt e.base q13 (tailOff + 50) i_ret hload_q13 hpc_q13 hi50 (by rw [hLen]; dsimp only [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff, i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret]; omega))
  have hdisj_out_rsp : ∀ j < 8, ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw; apply (hadm.stackApart _ ?_).2.2; exact hw
    unfold stack stackLow; rw [hbound]; exact val_stack_120_of_rsp (e.cpu.regs.get .rsp) _ hrsp_ge hrsp_le j hj rfl
  have hret_q13 : q13.mem.readSize .q (q13.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hrsp_q13, hmem_q13, hmem_q11, readN_writeN_outside_eq _ _ a.out hout_fit _ hdisj_out_rsp, hst_ret]
  have hcanon_q13 : canonical (q13.mem.readSize .q (q13.regs.get .rsp)) = true := by
    rw [hret_q13]; exact hadm.returnCanonical
  let f := X86.step i_ret q13
  have hsf := step_ret q13 hq13.1 hcanon_q13
  have hrunT : Run e.fetch st
      [(st.rip, i_ld_rdi0), (q1.rip, i_ld_rsi8), (q2.rip, i_ld_rax32), (q3.rip, i_ld_rdx24),
       (q4.rip, i_xor_ecx), (q5.rip, i_cmp_eff), (q6.rip, i_cmovne), (q7.rip, i_cmp_bal),
       (q8.rip, i_cmovbe), (q9.rip, i_ld_rdx16), (q10.rip, i_st_out), (q11.rip, i_xor_eax),
       (q12.rip, i_add56), (q13.rip, i_ret)] f :=
    .step hst_live hf0 (hq1_eq ▸ .step hq1.1 hf1 (hq2_eq ▸ .step hq2.1 hf2
      (hq3_eq ▸ .step hq3.1 hf3 (hq4_eq ▸ .step hq4.1 hf4 (hq5_eq ▸ .step hq5.1 hf5
      (hq6_eq ▸ .step hq6.1 hf6 (hq7_eq ▸ .step hq7.1 hf7 (hq8_eq ▸ .step hq8.1 hf8
      (hq9_eq ▸ .step hq9.1 hf9 (hq10_eq ▸ .step hq10.1 hf10 (hq11_eq ▸ .step hq11.1 hf11
      (hq12_eq ▸ .step hq12.1 hf12 (hq13_eq ▸ .step hq13.1 hf13 (.nil f))))))))))))))
  have hobsT : observe st [i_ld_rdi0, i_ld_rsi8, i_ld_rax32, i_ld_rdx24, i_xor_ecx, i_cmp_eff,
      i_cmovne, i_cmp_bal, i_cmovbe, i_ld_rdx16, i_st_out, i_xor_eax, i_add56, i_ret] =
      [(st, i_ld_rdi0), (q1, i_ld_rsi8), (q2, i_ld_rax32), (q3, i_ld_rdx24), (q4, i_xor_ecx),
       (q5, i_cmp_eff), (q6, i_cmovne), (q7, i_cmp_bal), (q8, i_cmovbe), (q9, i_ld_rdx16),
       (q10, i_st_out), (q11, i_xor_eax), (q12, i_add56), (q13, i_ret)] := by
    simp [observe, hq1_eq, hq2_eq, hq3_eq, hq4_eq, hq5_eq, hq6_eq, hq7_eq, hq8_eq, hq9_eq,
      hq10_eq, hq11_eq, hq12_eq, hq13_eq]
  have hSaved : ∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne_rsp : g ≠ .rsp := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hne_rax : g ≠ .rax := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hne_rdi : g ≠ .rdi := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hne_rsi : g ≠ .rsi := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hne_rdx : g ≠ .rdx := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hne_rcx : g ≠ .rcx := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have s14 : f.regs.get g = q13.regs.get g := hsf.2.2.2.2.2 g hne_rsp
    have s13 : q13.regs.get g = q12.regs.get g := hq13.2.2.2.2.2 g hne_rsp
    have s12 : q12.regs.get g = q11.regs.get g := hq12.2.2.2.2.2 g hne_rax
    have s11 : q11.regs.get g = q10.regs.get g := by rw [hq11.2.2.2.2]
    have s10 : q10.regs.get g = q9.regs.get g := hq10.2.2.2.2.2 g hne_rdx
    have s9  : q9.regs.get g = q8.regs.get g := hq9.2.2.2.2.2 g hne_rax
    have s8  : q8.regs.get g = q7.regs.get g := by rw [hq8.2.2.2.2.2]
    have s7  : q7.regs.get g = q6.regs.get g := hq7.2.2.2.2.2 g hne_rax
    have s6  : q6.regs.get g = q5.regs.get g := by rw [hq6.2.2.2.2.2]
    have s5  : q5.regs.get g = q4.regs.get g := hq5.2.2.2.2.2 g hne_rcx
    have s4  : q4.regs.get g = q3.regs.get g := hq4.2.2.2.2.2 g hne_rdx
    have s3  : q3.regs.get g = q2.regs.get g := hq3.2.2.2.2.2 g hne_rax
    have s2  : q2.regs.get g = q1.regs.get g := hq2.2.2.2.2.2 g hne_rsi
    have s1  : q1.regs.get g = st.regs.get g := hq1.2.2.2.2.2 g hne_rdi
    rw [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; exact hst_saved g hg
  have hRet : Returned e f := by
    refine ⟨?_, ?_, hSaved, ?_⟩
    · rw [hsf.2.2.1, hret_q13]
    · rw [hsf.2.2.2.2.1, hrsp_q13]; rfl
    · rw [hsf.2.2.2.1, hq13.2.2.2.1, hq12.2.2.2.1, hq11.2.2.2.1, hq10.2.2.2.1, hq9.2.2.2.1,
        hq8.2.2.2.1, hq7.2.2.2.1, hq6.2.2.2.1, hq5.2.2.2.1, hq4.2.2.2.1, hq3.2.2.2.1, hq2.2.2.2.1, hq1.2.2.2.1, hst_df]
  have hOk : (f.regs.get .rax).toNat = Status.OK := by
    have ha14 : f.regs.get .rax = q13.regs.get .rax := hsf.2.2.2.2.2 .rax (by decide)
    have ha13 : q13.regs.get .rax = q12.regs.get .rax := hq13.2.2.2.2.2 .rax (by decide)
    rw [ha14, ha13, hrax_q12]; rfl
  have hOutHold : HoldsU64 f.mem.read a.out
      (if credVal && decide (u64At m (a.validator + 80) = maxEff) && decide (maxEff < u64At m a.balance) then 1 else 0) := by
    have hmf : f.mem = st.mem.writeN (addr a.out)
        (BitVec.ofNat 64 (if credVal && decide (u64At m (a.validator + 80) = maxEff) && decide (maxEff < u64At m a.balance) then 1 else 0)) 8 := by
      rw [hsf.2.1, hmem_q13, hmem_q11, hrax_q10]
      congr 1
      cases credVal <;> cases decide (u64At m (a.validator + 80) = maxEff) <;> cases decide (maxEff < u64At m a.balance) <;> rfl
    refine ⟨by split <;> decide, ?_⟩
    rw [hmf]
    have hle := readLE_write8 st.mem a.out
      (BitVec.ofNat 64 (if credVal && decide (u64At m (a.validator + 80) = maxEff) && decide (maxEff < u64At m a.balance) then 1 else 0))
      (by unfold Fits at hout_fit; exact hout_fit)
    change readLE (st.mem.writeN (addr a.out) _ 8).read a.out 8 = _
    rw [hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> decide)]
  have hUnch : ∀ p, ¬stack e p → ¬Within a.out 8 p → f.mem.read p = m p := by
    intro p hns hnw
    rw [hsf.2.1, hmem_q13, hmem_q11, writeN_read_outside_within _ _ 8 a.out hout_fit p hnw, hst_mem p hns]
  refine ⟨f, _, hrunT, rfl, rfl, hRet, hOk, hOutHold, hUnch, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, hobsT, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hval80 : addr a.validator + 80#64 = addr (a.validator + 80) :=
      addr_add_nat a.validator 80 (by unfold Fits at hv_fit; omega)
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hst_rsp, hrsp_q1, hrsp_q2, hrsp_q3,
      hrsp_q9, hrsp_q13, hrdi_q5, hrsi_q7, BitVec.add_zero, val_sub56_add8,
      val_sub56_add16, val_sub56_add24, val_sub56_add32, hval80]
  · simp only [List.map_cons, List.map_nil, hobsT, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrdx_q10, BitVec.add_zero]
  · simp only [calls, List.map_cons, List.map_nil, hobsT, List.filterMap_cons, List.filterMap_nil, callName]
  · intro x hx; simp only [List.map_cons, List.map_nil, hobsT, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr hst_rsp
    · exact Or.inr hrsp_q1
    · exact Or.inr hrsp_q2
    · exact Or.inr hrsp_q3
    · exact Or.inr hrsp_q4
    · exact Or.inr hrsp_q5
    · exact Or.inr hrsp_q6
    · exact Or.inr hrsp_q7
    · exact Or.inr hrsp_q8
    · exact Or.inr hrsp_q9
    · exact Or.inr hrsp_q10
    · exact Or.inr hrsp_q11
    · exact Or.inr hrsp_q12
    · exact Or.inl hrsp_q13

/-! ### Pre-Call & Composition Helpers -/

private theorem val_sub56_sub8_eq (rsp : Val) : rsp - 56#64 - 8#64 = rsp - 64#64 := by bv_omega
private theorem val_sub64_add8_eq (rsp : Val) : rsp - 64#64 + 8#64 = rsp - 56#64 := by bv_omega
private theorem val_sub64_exec_ge48 (rsp : Val) (hge : 112 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    48 ≤ (rsp - 64#64).toNat := by
  have hlt := rsp.isLt; bv_omega
private theorem val_sub64_exec_le (rsp : Val) (hge : 112 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp - 64#64).toNat ≤ 2 ^ 64 - 8 := by
  have hlt := rsp.isLt; bv_omega
private theorem val_add_23_5_sub (b c : Val) : b + BitVec.ofNat 64 23 + 5#64 + (c - (b + 28#64)) = c := by bv_omega
private theorem val_add_37_5_sub (b c : Val) : b + BitVec.ofNat 64 37 + 5#64 + (c - (b + 42#64)) = c := by bv_omega
private theorem val_add_42_5_sub (b c : Val) : b + BitVec.ofNat 64 42 + 5#64 + (c - (b + 47#64)) = c := by bv_omega

private theorem addr_sub_toNat (rsp : Val) (a : Nat) : addr (rsp - BitVec.ofNat 64 a).toNat = rsp - BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq; simp [addr]

private theorem readSize_q_write8 (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    (mem.writeN (addr a) v 8).readSize .q (addr a) = v := by
  apply BitVec.eq_of_toNat_eq
  have h1 := readSize_q_u64At (mem.writeN (addr a) v 8) (mem.writeN (addr a) v 8).read a (fun _ => rfl) hfit
  have h2 := readLE_write8 mem a v hfit
  unfold u64At at h1
  rw [h1, h2]

private theorem apart_of_disjoint (a n b k : Nat) (hn : 0 < n) (hk : 0 < k) (hfa : Fits a n) (hfb : Fits b k)
    (h : ∀ p : Val, Within a n p → ¬Within b k p) : Apart a n b k := by
  apply Classical.byContradiction
  intro hnot
  unfold Apart at hnot
  unfold Fits at hfa hfb
  rcases Nat.le_total a b with hab | hab
  · have hwa : Within a n (addr a + BitVec.ofNat 64 (b - a)) := within_of_add hfa (by omega)
    have hwb : Within b k (addr b + BitVec.ofNat 64 0) := within_of_add hfb (by omega)
    have heq : addr a + BitVec.ofNat 64 (b - a) = addr b + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq; simp [addr]; omega
    rw [← heq] at hwb; exact h _ hwa hwb
  · have hwa : Within a n (addr a + BitVec.ofNat 64 0) := within_of_add hfa (by omega)
    have hwb : Within b k (addr b + BitVec.ofNat 64 (a - b)) := within_of_add hfb (by omega)
    have heq : addr a + BitVec.ofNat 64 0 = addr b + BitVec.ofNat 64 (a - b) := by
      apply BitVec.eq_of_toNat_eq; simp [addr]; omega
    rw [← heq] at hwb; exact h _ hwa hwb

private theorem val_sub_fits8 (rsp : Val) (a : Nat) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (_ha : a ≤ 112) : Fits (rsp - BitVec.ofNat 64 a).toNat 8 := by
  unfold Fits; bv_omega

private theorem val_sub_aligned8 (rsp : Val) (a : Nat) (_hge : 112 ≤ rsp.toNat)
    (hal : rsp.toNat % 16 = 8) (ha8 : a % 8 = 0) (_ha : a ≤ 112) :
    (rsp - BitVec.ofNat 64 a).toNat % 8 = 0 := by
  bv_omega

private theorem val_sub64_stackFits (rsp : Val) (b : Nat) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hb : b ≤ 56) : b ≤ (rsp - 64#64).toNat + 8 ∧ (rsp - 64#64).toNat + 8 ≤ 2 ^ 64 := by
  bv_omega

private theorem val_sub64_aligned (rsp : Val) (_hge : 112 ≤ rsp.toNat) (hal : rsp.toNat % 16 = 8) :
    (rsp - 64#64).toNat % 16 = 8 := by
  bv_omega

private theorem val_stack_c1_in_120 (rsp p : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hw : (p - (rsp - 64#64 + 8 - BitVec.ofNat 64 8)).toNat < 8) :
    (p - (rsp + 8 - BitVec.ofNat 64 120)).toNat < 120 := by
  bv_omega

private theorem val_stack_gmb_in_120 (rsp p : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hw : (p - (rsp - 64#64 + 8 - BitVec.ofNat 64 40)).toNat < 40) :
    (p - (rsp + 8 - BitVec.ofNat 64 120)).toNat < 120 := by
  bv_omega

private theorem val_stack_exec_in_120 (rsp p : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hw : (p - (rsp - 64#64 + 8 - BitVec.ofNat 64 56)).toNat < 56) :
    (p - (rsp + 8 - BitVec.ofNat 64 120)).toNat < 120 := by
  bv_omega

private theorem val_disj_sub_c1_stack (rsp : Val) (a : Nat) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (ha : a ≤ 56) (p : Val) (hw : Within (rsp - BitVec.ofNat 64 a).toNat 8 p) :
    ¬((p - (rsp - 64#64 + 8 - BitVec.ofNat 64 8)).toNat < 8) := by
  unfold Within at hw; bv_omega

private theorem val_disj_sub_gmb_stack (rsp : Val) (a : Nat) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (ha : a ≤ 56) (p : Val) (hw : Within (rsp - BitVec.ofNat 64 a).toNat 8 p) :
    ¬((p - (rsp - 64#64 + 8 - BitVec.ofNat 64 40)).toNat < 40) := by
  unfold Within at hw; bv_omega

private theorem val_disj_sub_exec_stack (rsp : Val) (a : Nat) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (ha : a ≤ 56) (p : Val) (hw : Within (rsp - BitVec.ofNat 64 a).toNat 8 p) :
    ¬((p - (rsp - 64#64 + 8 - BitVec.ofNat 64 56)).toNat < 56) := by
  unfold Within at hw; bv_omega

private theorem val_disj_sub_rsp_c1_stack (rsp : Val) (j : Nat) (hj : j < 8) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    ¬((rsp + BitVec.ofNat 64 j - (rsp - 64#64 + 8 - BitVec.ofNat 64 8)).toNat < 8) := by
  bv_omega

private theorem val_disj_sub_rsp_gmb_stack (rsp : Val) (j : Nat) (hj : j < 8) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    ¬((rsp + BitVec.ofNat 64 j - (rsp - 64#64 + 8 - BitVec.ofNat 64 40)).toNat < 40) := by
  bv_omega

private theorem val_disj_sub_rsp_exec_stack (rsp : Val) (j : Nat) (hj : j < 8) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    ¬((rsp + BitVec.ofNat 64 j - (rsp - 64#64 + 8 - BitVec.ofNat 64 56)).toNat < 56) := by
  bv_omega

private theorem val_disj_stack_c1_within (rsp p : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hw : (p - (rsp - 64#64 + 8 - BitVec.ofNat 64 8)).toNat < 8) :
    ¬Within (rsp - 24#64).toNat 8 p := by
  unfold Within; bv_omega

private theorem val_disj_stack_gmb_within (rsp p : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hw : (p - (rsp - 64#64 + 8 - BitVec.ofNat 64 40)).toNat < 40) :
    ¬Within (rsp - 32#64).toNat 8 p := by
  unfold Within; bv_omega

private theorem val_disj_stack_exec_within (rsp p : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hw : (p - (rsp - 64#64 + 8 - BitVec.ofNat 64 56)).toNat < 56) :
    ¬Within (rsp - 24#64).toNat 8 p := by
  unfold Within; bv_omega

private theorem val_disj_gmbStack_self (rsp : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (p : Val) (h : Within (rsp - 64#64 - 32#64).toNat 40 p) :
    ¬Within (rsp - 32#64).toNat 8 p := by
  unfold Within at *; bv_omega

private theorem val_disj_execStack_self (rsp : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (p : Val) (h : Within (rsp - 64#64 - 48#64).toNat 56 p) :
    ¬Within (rsp - 24#64).toNat 8 p := by
  unfold Within at *; bv_omega

private theorem val_disj_rsp_slot_j (rsp : Val) (a : Nat) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (ha8 : 8 ≤ a) (ha : a ≤ 112) (j : Nat) (hj : j < 8) :
    ¬Within (rsp - BitVec.ofNat 64 a).toNat 8 (rsp + BitVec.ofNat 64 j) := by
  unfold Within; bv_omega

private theorem val_disj_sub_self_j (rsp : Val) (a b : Nat) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (hab : a + 8 ≤ b) (hb : b ≤ 112) (j : Nat) (hj : j < 8) :
    ¬Within (rsp - BitVec.ofNat 64 a).toNat 8 ((rsp - BitVec.ofNat 64 b) + BitVec.ofNat 64 j) := by
  unfold Within; bv_omega

private theorem val_disj_sub64_sub_j (rsp : Val) (a : Nat) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (ha : a ≤ 56) (j : Nat) (hj : j < 8) :
    ¬Within (rsp - BitVec.ofNat 64 a).toNat 8 ((rsp - 64#64) + BitVec.ofNat 64 j) := by
  unfold Within; bv_omega

private theorem val_disj_slot_64_j (rsp : Val) (aOff : Nat) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8)
    (ha : aOff ≤ 56) (j : Nat) (hj : j < 8) :
    ¬Within (rsp - 64#64).toNat 8 ((rsp - BitVec.ofNat 64 aOff) + BitVec.ofNat 64 j) := by
  unfold Within; bv_omega

private theorem val_sub_diff_8 (rsp : Val) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp + 8 - rsp).toNat = 8 := by bv_omega

private theorem val_sub_diff_64 (rsp : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp + 8 - (rsp - 56#64)).toNat = 64 := by bv_omega

private theorem val_sub_diff_72 (rsp : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp + 8 - (rsp - 64#64)).toNat = 72 := by bv_omega

private theorem val_sub_diff_96 (rsp : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp + 8 - (rsp - 64#64 - 24#64)).toNat = 96 := by bv_omega

private theorem val_sub_diff_104 (rsp : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp + 8 - (rsp - 64#64 - 32#64)).toNat = 104 := by bv_omega

private theorem val_sub_diff_112 (rsp : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp + 8 - (rsp - 64#64 - 40#64)).toNat = 112 := by bv_omega

private theorem val_sub_diff_120 (rsp : Val) (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp + 8 - (rsp - 64#64 - 48#64)).toNat = 120 := by bv_omega

private theorem bytesLoaded_writeN_sub {bs : ByteArray} {e : Env} {mem : Mem} {rsp : Val} {a : Nat} {v : Val}
    (hText : e.textSize = bs.size) (hSizeLt : bs.size < 2 ^ 64)
    (hge : 112 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8) (_ha8 : 8 ≤ a) (ha112 : a ≤ 112)
    (hStackNoCode : ∀ p, stack e p → ¬code e p) (hbd : e.bound = 120) (hrsp : rsp = e.cpu.regs.get .rsp)
    (hload : bytesLoaded bs e.base mem) :
    bytesLoaded bs e.base (mem.writeN (rsp - BitVec.ofNat 64 a) v 8) := by
  have hfit := val_sub_fits8 rsp a hge hle ha112
  rw [← addr_sub_toNat rsp a]
  refine writeN_preserves_bytesLoaded hfit hload ?_
  intro k hk hw
  apply hStackNoCode (e.base + BitVec.ofNat 64 k)
  · unfold stack stackLow; rw [hbd, ← hrsp]; exact val_stack_120_of_sub rsp _ a hge hle ha112 hw
  · change ((e.base + BitVec.ofNat 64 k) - e.base).toNat < e.textSize
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hText]
    exact hk

private theorem writeN_sub_outside_eq (mem : Mem) (rsp v : Val) (a : Nat)
    (hge : 112 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8) (ha : a ≤ 112)
    (p : Val) (hdisj : ¬Within (rsp - BitVec.ofNat 64 a).toNat 8 p) :
    (mem.writeN (rsp - BitVec.ofNat 64 a) v 8).read p = mem.read p := by
  rw [← addr_sub_toNat rsp a]
  exact writeN_read_outside_within mem v 8 _ (val_sub_fits8 rsp a hge hle ha) p hdisj

private theorem readN_writeN_sub_outside_eq (mem : Mem) (rsp v : Val) (a : Nat)
    (hge : 112 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8) (ha : a ≤ 112)
    (p : Val) (hdisj : ∀ j < 8, ¬Within (rsp - BitVec.ofNat 64 a).toNat 8 (p + BitVec.ofNat 64 j)) :
    (mem.writeN (rsp - BitVec.ofNat 64 a) v 8).readSize .q p = mem.readSize .q p := by
  rw [← addr_sub_toNat rsp a]
  exact readN_writeN_outside_eq mem v _ (val_sub_fits8 rsp a hge hle ha) p hdisj

private theorem readSize_q_write8_sub (mem : Mem) (rsp v : Val) (a : Nat)
    (hge : 112 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8) (ha : a ≤ 112) :
    (mem.writeN (rsp - BitVec.ofNat 64 a) v 8).readSize .q (rsp - BitVec.ofNat 64 a) = v := by
  rw [← addr_sub_toNat rsp a]
  exact readSize_q_write8 mem _ v (val_sub_fits8 rsp a hge hle ha)

private theorem instrAt0_lt {d : Val} {n : Nat} {i : Instr} (h : instrAt0 d n = some i) :
    n < (linkedBytes0 d).size := by
  by_cases hlt : n < 98
  · rw [linkedBytes0_size]; exact hlt
  · exfalso; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt); simp [instrAt0] at h

private theorem instrAt1_lt {d1 d2 : Val} {n : Nat} {i : Instr} (h : instrAt1 d1 d2 n = some i) :
    n < (linkedBytes1 d1 d2).size := by
  by_cases hlt : n < 93
  · rw [linkedBytes1_size]; exact hlt
  · exfalso; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt); simp [instrAt1] at h

private theorem fetchAt_lt_size {bs : ByteArray} {iat : Nat → Option Instr} {base : Val} {s : Cpu} {i : Instr}
    (hlt : ∀ n ins, iat n = some ins → n < bs.size) (h : fetchAt bs iat base s = some i) :
    (s.rip - base).toNat < bs.size := by
  dsimp only [fetchAt] at h
  cases hiat : iat (s.rip - base).toNat with
  | none => rw [hiat] at h; simp at h
  | some ins => exact hlt _ _ hiat

private theorem fetchAt_combinedFetch0_agree {disp1 : Val} {callerBase c1Base : Val}
    (hDisj : ∀ p, (p - callerBase).toNat < (linkedBytes0 disp1).size → ¬((p - c1Base).toNat < c1Bytes.size))
    {s : Cpu} {i : Instr} (hf : fetchAt c1Bytes c1InstrAt c1Base s = some i) :
    combinedFetch0 (linkedBytes0 disp1) (instrAt0 disp1) callerBase c1Base s = some i := by
  unfold combinedFetch0
  cases hc : fetchAt (linkedBytes0 disp1) (instrAt0 disp1) callerBase s with
  | none => exact hf
  | some j =>
    exfalso
    exact hDisj s.rip (fetchAt_lt_size (fun _ _ => instrAt0_lt) hc) (fetchAt_lt_size (fun _ _ => c1InstrAt_lt) hf)

private theorem fetchAt_combinedFetch1_gmb_agree {disp1 disp2 : Val} {callerBase : Val}
    {gmbFetch execFetch : Cpu → Option Instr}
    (hDisj : ∀ s ins, gmbFetch s = some ins → ¬((s.rip - callerBase).toNat < (linkedBytes1 disp1 disp2).size))
    {s : Cpu} {i : Instr} (hf : gmbFetch s = some i) :
    combinedFetch1 (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) callerBase gmbFetch execFetch s = some i := by
  unfold combinedFetch1
  cases hc : fetchAt (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) callerBase s with
  | none => rw [hf]
  | some j =>
    exfalso
    exact hDisj s i hf (fetchAt_lt_size (fun _ _ => instrAt1_lt) hc)

private theorem fetchAt_combinedFetch1_exec_agree {disp1 disp2 : Val} {callerBase : Val}
    {gmbFetch execFetch : Cpu → Option Instr}
    (hDisj : ∀ s ins, execFetch s = some ins →
      ¬((s.rip - callerBase).toNat < (linkedBytes1 disp1 disp2).size) ∧ (gmbFetch s = none ∨ gmbFetch s = some ins))
    {s : Cpu} {i : Instr} (hf : execFetch s = some i) :
    combinedFetch1 (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) callerBase gmbFetch execFetch s = some i := by
  unfold combinedFetch1
  have hd := hDisj s i hf
  cases hc : fetchAt (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) callerBase s with
  | none =>
    rcases hd.2 with hg | hg
    · rw [hg, hf]
    · rw [hg]
  | some j =>
    exfalso
    exact hd.1 (fetchAt_lt_size (fun _ _ => instrAt1_lt) hc)

private theorem val48_within (v : Nat) (hfit : Fits v 128) : Within v 128 (addr (v + 48)) := by
  have h48 := within_of_add hfit (by omega : 48 < 128)
  rwa [addr_add_nat v 48 (by unfold Fits at hfit; omega)] at h48

private theorem c1_readable_agree (m1 m2 : Lantern.Reference.Memory) (v o1 o2 : Nat)
    (hfit : Fits v 128) (h : ∀ p, Within v 128 p → m1 p = m2 p) :
    HasEth1WithdrawalCredential.hasEth1Bool m1 ⟨v, o1⟩ =
    HasEth1WithdrawalCredential.hasEth1Bool m2 ⟨v, o2⟩ := by
  simp only [HasEth1WithdrawalCredential.hasEth1Bool_eq, h _ (val48_within v hfit)]

private theorem gmb_readable_agree (pr : Preset) (m1 m2 : Lantern.Reference.Memory) (v : Nat)
    (hfit : Fits v 128) (h : ∀ p, Within v 128 p → m1 p = m2 p) :
    GetMaxEffectiveBalance.maxEffectiveBalance pr m1 v =
    GetMaxEffectiveBalance.maxEffectiveBalance pr m2 v := by
  rw [GetMaxEffectiveBalance.maxEffectiveBalance_eq pr m1 v 0,
      GetMaxEffectiveBalance.maxEffectiveBalance_eq pr m2 v 0,
      HasCompoundingWithdrawalCredential.hasCompoundingBool_eq,
      HasCompoundingWithdrawalCredential.hasCompoundingBool_eq,
      h _ (val48_within v hfit)]

private theorem exec_readable_agree (m1 m2 : Lantern.Reference.Memory) (v o1 o2 : Nat)
    (hfit : Fits v 128) (h : ∀ p, Within v 128 p → m1 p = m2 p) :
    HasExecutionWithdrawalCredential.hasExecutionBool m1 ⟨v, o1⟩ =
    HasExecutionWithdrawalCredential.hasExecutionBool m2 ⟨v, o2⟩ := by
  simp only [HasExecutionWithdrawalCredential.hasExecutionBool_eq, h _ (val48_within v hfit)]

private theorem filter_sub_stack_false (e : Env) (hbd : e.bound = 120)
    (hge : 112 ≤ (e.cpu.regs.get .rsp).toNat) (hle : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8)
    (p : Val) (a : Nat) (ha : a ≤ 112) (hw : Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 a).toNat 8 p) :
    (!decide (stack e p) && !decide (code e p)) = false := by
  have hst : stack e p := by
    unfold stack stackLow; rw [hbd]; exact val_stack_120_of_sub _ p a hge hle ha hw
  simp [hst]

private theorem filter_rsp_stack_false (e : Env) (hbd : e.bound = 120)
    (hge : 112 ≤ (e.cpu.regs.get .rsp).toNat) (hle : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8)
    (j : Nat) (hj : j < 8) :
    (!decide (stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j)) &&
     !decide (code e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j))) = false := by
  have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    unfold stack stackLow; rw [hbd]; exact val_stack_120_of_rsp _ _ hge hle j hj rfl
  simp [hst]

private theorem filter_sub_stack_nil (e : Env) (hbd : e.bound = 120)
    (hge : 112 ≤ (e.cpu.regs.get .rsp).toNat) (hle : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8)
    (a : Nat) (ha : a ≤ 112) :
    (((⟨false, e.cpu.regs.get .rsp - BitVec.ofNat 64 a, 8⟩ : DataAccess).addresses).filter
      (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have hw : Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 a).toNat 8 (e.cpu.regs.get .rsp - BitVec.ofNat 64 a + BitVec.ofNat 64 j) := by
    have := within_of_add (val_sub_fits8 _ a hge hle ha) hj
    rwa [addr_sub_toNat] at this
  rw [filter_sub_stack_false e hbd hge hle _ a ha hw]; decide

private theorem filter_sub_stack_write_nil (e : Env) (hbd : e.bound = 120)
    (hge : 112 ≤ (e.cpu.regs.get .rsp).toNat) (hle : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8)
    (a : Nat) (ha : a ≤ 112) :
    (((⟨true, e.cpu.regs.get .rsp - BitVec.ofNat 64 a, 8⟩ : DataAccess).addresses).filter
      (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have hw : Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 a).toNat 8 (e.cpu.regs.get .rsp - BitVec.ofNat 64 a + BitVec.ofNat 64 j) := by
    have := within_of_add (val_sub_fits8 _ a hge hle ha) hj
    rwa [addr_sub_toNat] at this
  rw [filter_sub_stack_false e hbd hge hle _ a ha hw]; decide

private theorem filter_rsp_stack_nil (e : Env) (hbd : e.bound = 120)
    (hge : 112 ≤ (e.cpu.regs.get .rsp).toNat) (hle : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8) :
    (((⟨false, e.cpu.regs.get .rsp, 8⟩ : DataAccess).addresses).filter
      (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  rw [filter_rsp_stack_false e hbd hge hle j hj]
  decide

private theorem filter_sub64_sub_stack_nil (e : Env) (hbd : e.bound = 120)
    (hge : 112 ≤ (e.cpu.regs.get .rsp).toNat) (hle : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8)
    (w : Bool) (a : Nat) (ha : a ≤ 48) :
    (((⟨w, e.cpu.regs.get .rsp - 64#64 - BitVec.ofNat 64 a, 8⟩ : DataAccess).addresses).filter
      (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
  have heq : e.cpu.regs.get .rsp - 64#64 - BitVec.ofNat 64 a = e.cpu.regs.get .rsp - BitVec.ofNat 64 (64 + a) := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add]
  rw [heq]
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have hw : Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 (64 + a)).toNat 8
      (e.cpu.regs.get .rsp - BitVec.ofNat 64 (64 + a) + BitVec.ofNat 64 j) := by
    have := within_of_add (val_sub_fits8 _ (64 + a) hge hle (by omega)) hj
    rwa [addr_sub_toNat] at this
  rw [filter_sub_stack_false e hbd hge hle _ (64 + a) (by omega) hw]; decide

private theorem eval_branch0_c1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi0 : HasImage0 e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 120) (hoff : e.entryOffset = 0) (he : spec.entry m a) :
    ∃ (c1Base : Val) (f1 : Cpu) (trPre tr1 : List (Val × Instr)),
      e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential" ∧
      e.fetch = combinedFetch0 (linkedBytes0 (c1Base - (e.base + 47#64))) (instrAt0 (c1Base - (e.base + 47#64))) e.base c1Base ∧
      Run e.fetch e.cpu (trPre ++ tr1) f1 ∧
      (∀ trRest, closes 0 tr1 = true → closes 0 trRest = true →
        closes 0 ((trPre ++ tr1) ++ trRest) = true) ∧
      closes 0 tr1 = true ∧
      trPre.length = 9 ∧
      tr1.length = 6 ∧
      f1.ms = none ∧
      f1.rip = e.base + BitVec.ofNat 64 47 ∧
      f1.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 ∧
      f1.flags.df = false ∧
      (∀ g ∈ sysvCalleeSaved, f1.regs.get g = e.cpu.regs.get g) ∧
      bytesLoaded (linkedBytes0 (c1Base - (e.base + 47#64))) e.base f1.mem ∧
      f1.mem.readSize .q (e.cpu.regs.get .rsp - 56#64) = addr a.validator ∧
      f1.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = addr a.balance ∧
      f1.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.out ∧
      f1.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = BitVec.ofNat 64 32000000000 ∧
      f1.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1#64 else 0#64) ∧
      f1.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      (∀ p, ¬stack e p → f1.mem.read p = m p) ∧
      dataBytes e false (observe e.cpu ((trPre ++ tr1).map Prod.snd)) =
        ((⟨false, addr (a.validator + 48), 1⟩ : DataAccess).addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu ((trPre ++ tr1).map Prod.snd)) = [] ∧
      calls e (observe e.cpu ((trPre ++ tr1).map Prod.snd)) =
        ["lantern_has_eth1_withdrawal_credential"] ∧
      (∀ x ∈ observe e.cpu ((trPre ++ tr1).map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120) := by
  rcases hi0 with ⟨hText, c1Base, hdisp1, hc1Name, hc1Auth, hc1DisjCode, hFetch0, hLoad0⟩
  let disp1 := c1Base - (e.base + 47#64)
  have hrsp_ge : 112 ≤ (e.cpu.regs.get .rsp).toNat := by have := hadm.stackFits; rw [hbound] at this; omega
  have hrsp_le : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8 := by have := hadm.stackFits; omega
  have hStackNoCode : ∀ p, stack e p → ¬code e p := fun p hs => (hadm.stackApart p hs).1
  have hload_base : bytesLoaded (linkedBytes0 disp1) e.base e.cpu.mem ∧ bytesLoaded c1Bytes c1Base e.cpu.mem := by
    have h := hadm.loaded; rw [hLoad0] at h; exact h
  have hFetchSub : ∀ s i, fetchAt (linkedBytes0 disp1) (instrAt0 disp1) e.base s = some i → e.fetch s = some i := by
    intro s i hf; rw [hFetch0]; unfold combinedFetch0; rw [hf]
  have hSizeLt : (linkedBytes0 disp1).size < 2 ^ 64 := by rw [linkedBytes0_size]; omega
  have harg0 : e.cpu.regs.get .rdi = addr a.validator := by
    have h := hadm.argValues 0 (by simp [argsList]); simpa [argsList, sysvArgRegs] using h
  have harg1 : e.cpu.regs.get .rsi = addr a.balance := by
    have h := hadm.argValues 1 (by simp [argsList]); simpa [argsList, sysvArgRegs] using h
  have harg2 : e.cpu.regs.get .rdx = addr a.out := by
    have h := hadm.argValues 2 (by simp [argsList]); simpa [argsList, sysvArgRegs] using h
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hoff] using hadm.pc
  have hf0 : e.fetch e.cpu = some i_sub56 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes0 disp1) (instrAt0 disp1) e.base e.cpu 0 i_sub56 hload_base.1
      hpc0 rfl (by rw [linkedBytes0_size]; decide))
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i_sub56 e.cpu := ⟨_, rfl⟩
  have hs1 := step_sub_rsp e.cpu 56#64 4 hadm.live
  rw [← hs1_eq] at hs1
  have hrsp_s1 : s1.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := hs1.2.2.2.2.1
  have hrdi_s1 : s1.regs.get .rdi = addr a.validator := by rw [hs1.2.2.2.2.2 .rdi (by decide), harg0]
  have hrsi_s1 : s1.regs.get .rsi = addr a.balance := by rw [hs1.2.2.2.2.2 .rsi (by decide), harg1]
  have hrdx_s1 : s1.regs.get .rdx = addr a.out := by rw [hs1.2.2.2.2.2 .rdx (by decide), harg2]
  have hpc_s1 : s1.rip = e.base + BitVec.ofNat 64 4 := by
    rw [hs1.2.2.1, hpc0]; exact val_add_tail _ _ _
  have hf1 : e.fetch s1 = some i_st_rdi0 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes0 disp1) (instrAt0 disp1) e.base s1 4 i_st_rdi0
      (by rw [hs1.2.1]; exact hload_base.1) hpc_s1 rfl (by rw [linkedBytes0_size]; decide))
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i_st_rdi0 s1 := ⟨_, rfl⟩
  have hs2 := step_mov_store_mem s1 .rsp 0#64 .rdi 4 hs1.1
  have hs2_eq' : s2 = X86.step ⟨.mov .q (.mem { base := some .rsp, disp := 0#64 }) (.reg .rdi false), 4⟩ s1 := hs2_eq
  rw [← hs2_eq'] at hs2
  have hmem_s2 : s2.mem = e.cpu.mem.writeN (e.cpu.regs.get .rsp - 56#64) (addr a.validator) 8 := by
    rw [hs2.2.1, hs1.2.1, hrsp_s1, BitVec.add_zero, hrdi_s1]
  have hrsp_s2 : s2.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hs2.2.2.2.2, hrsp_s1]
  have hrsi_s2 : s2.regs.get .rsi = addr a.balance := by rw [hs2.2.2.2.2, hrsi_s1]
  have hrdx_s2 : s2.regs.get .rdx = addr a.out := by rw [hs2.2.2.2.2, hrdx_s1]
  have hpc_s2 : s2.rip = e.base + BitVec.ofNat 64 8 := by rw [hs2.2.2.1, hpc_s1]; exact val_add_tail _ _ _
  have hload_s2 : bytesLoaded (linkedBytes0 disp1) e.base s2.mem := by
    rw [hmem_s2]; exact bytesLoaded_writeN_sub hText hSizeLt hrsp_ge hrsp_le (by omega) (by omega) hStackNoCode hbound rfl hload_base.1
  have hf2 : e.fetch s2 = some i_st_rsi8 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes0 disp1) (instrAt0 disp1) e.base s2 8 i_st_rsi8 hload_s2 hpc_s2 rfl (by rw [linkedBytes0_size]; decide))
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i_st_rsi8 s2 := ⟨_, rfl⟩
  have hs3 := step_mov_store_mem s2 .rsp 8#64 .rsi 5 hs2.1
  rw [← hs3_eq] at hs3
  have hmem_s3 : s3.mem = s2.mem.writeN (e.cpu.regs.get .rsp - 48#64) (addr a.balance) 8 := by
    rw [hs3.2.1, hrsp_s2, val_sub56_add8, hrsi_s2]
  have hrsp_s3 : s3.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hs3.2.2.2.2, hrsp_s2]
  have hrdx_s3 : s3.regs.get .rdx = addr a.out := by rw [hs3.2.2.2.2, hrdx_s2]
  have hpc_s3 : s3.rip = e.base + BitVec.ofNat 64 13 := by rw [hs3.2.2.1, hpc_s2]; exact val_add_tail _ _ _
  have hload_s3 : bytesLoaded (linkedBytes0 disp1) e.base s3.mem := by
    rw [hmem_s3]; exact bytesLoaded_writeN_sub hText hSizeLt hrsp_ge hrsp_le (by omega) (by omega) hStackNoCode hbound rfl hload_s2
  have hf3 : e.fetch s3 = some i_st_rdx16 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes0 disp1) (instrAt0 disp1) e.base s3 13 i_st_rdx16 hload_s3 hpc_s3 rfl (by rw [linkedBytes0_size]; decide))
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i_st_rdx16 s3 := ⟨_, rfl⟩
  have hs4 := step_mov_store_mem s3 .rsp 16#64 .rdx 5 hs3.1
  rw [← hs4_eq] at hs4
  have hmem_s4 : s4.mem = s3.mem.writeN (e.cpu.regs.get .rsp - 40#64) (addr a.out) 8 := by
    rw [hs4.2.1, hrsp_s3, val_sub56_add16, hrdx_s3]
  have hrsp_s4 : s4.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hs4.2.2.2.2, hrsp_s3]
  have hpc_s4 : s4.rip = e.base + BitVec.ofNat 64 18 := by rw [hs4.2.2.1, hpc_s3]; exact val_add_tail _ _ _
  have hload_s4 : bytesLoaded (linkedBytes0 disp1) e.base s4.mem := by
    rw [hmem_s4]; exact bytesLoaded_writeN_sub hText hSizeLt hrsp_ge hrsp_le (by omega) (by omega) hStackNoCode hbound rfl hload_s3
  have hf4 : e.fetch s4 = some i_mov_max := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes0 disp1) (instrAt0 disp1) e.base s4 18 i_mov_max hload_s4 hpc_s4 rfl (by rw [linkedBytes0_size]; decide))
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i_mov_max s4 := ⟨_, rfl⟩
  have hs5 := step_mov_imm_rax s4 0x773594000#64 10 hs4.1
  rw [← hs5_eq] at hs5
  have hmem_s5 : s5.mem = s4.mem := hs5.2.1
  have hrax_s5 : s5.regs.get .rax = 0x773594000#64 := hs5.2.2.2.2.1
  have hrsp_s5 : s5.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hs5.2.2.2.2.2 .rsp (by decide), hrsp_s4]
  have hpc_s5 : s5.rip = e.base + BitVec.ofNat 64 28 := by rw [hs5.2.2.1, hpc_s4]; exact val_add_tail _ _ _
  have hf5 : e.fetch s5 = some i_st_rax24 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes0 disp1) (instrAt0 disp1) e.base s5 28 i_st_rax24 (by rw [hmem_s5]; exact hload_s4) hpc_s5 rfl (by rw [linkedBytes0_size]; decide))
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i_st_rax24 s5 := ⟨_, rfl⟩
  have hs6 := step_mov_store_mem s5 .rsp 24#64 .rax 5 hs5.1
  rw [← hs6_eq] at hs6
  have hmem_s6 : s6.mem = s4.mem.writeN (e.cpu.regs.get .rsp - 32#64) 0x773594000#64 8 := by
    rw [hs6.2.1, hmem_s5, hrsp_s5, val_sub56_add24, hrax_s5]
  have hrsp_s6 : s6.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hs6.2.2.2.2, hrsp_s5]
  have hpc_s6 : s6.rip = e.base + BitVec.ofNat 64 33 := by rw [hs6.2.2.1, hpc_s5]; exact val_add_tail _ _ _
  have hload_s6 : bytesLoaded (linkedBytes0 disp1) e.base s6.mem := by
    rw [hmem_s6]; exact bytesLoaded_writeN_sub hText hSizeLt hrsp_ge hrsp_le (by omega) (by omega) hStackNoCode hbound rfl hload_s4
  have hf6 : e.fetch s6 = some i_ld_rdi0 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes0 disp1) (instrAt0 disp1) e.base s6 33 i_ld_rdi0 hload_s6 hpc_s6 rfl (by rw [linkedBytes0_size]; decide))
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i_ld_rdi0 s6 := ⟨_, rfl⟩
  have hs7 := step_mov_load_mem s6 .rdi .rsp 0#64 4 hs6.1
  have hs7_eq' : s7 = X86.step ⟨.mov .q (.reg .rdi false) (.mem { base := some .rsp, disp := 0#64 }), 4⟩ s6 := hs7_eq
  rw [← hs7_eq'] at hs7
  have hslot0_s6 : s6.mem.readSize .q (e.cpu.regs.get .rsp - 56#64) = addr a.validator := by
    rw [hmem_s6, readN_writeN_sub_outside_eq _ _ _ 32 hrsp_ge hrsp_le (by omega) _
          (val_disj_sub_self_j _ 32 56 hrsp_ge hrsp_le (by omega) (by omega)),
        hmem_s4, readN_writeN_sub_outside_eq _ _ _ 40 hrsp_ge hrsp_le (by omega) _
          (val_disj_sub_self_j _ 40 56 hrsp_ge hrsp_le (by omega) (by omega)),
        hmem_s3, readN_writeN_sub_outside_eq _ _ _ 48 hrsp_ge hrsp_le (by omega) _
          (val_disj_sub_self_j _ 48 56 hrsp_ge hrsp_le (by omega) (by omega)),
        hmem_s2]
    exact readSize_q_write8_sub _ _ _ 56 hrsp_ge hrsp_le (by omega)
  have hrdi_s7 : s7.regs.get .rdi = addr a.validator := by
    rw [hs7.2.2.2.2.1, hrsp_s6, BitVec.add_zero]; exact hslot0_s6
  have hrsp_s7 : s7.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hs7.2.2.2.2.2 .rsp (by decide), hrsp_s6]
  have hpc_s7 : s7.rip = e.base + BitVec.ofNat 64 37 := by rw [hs7.2.2.1, hpc_s6]; exact val_add_tail _ _ _
  have hf7 : e.fetch s7 = some i_lea_rsi32 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes0 disp1) (instrAt0 disp1) e.base s7 37 i_lea_rsi32 (by rw [hs7.2.1]; exact hload_s6) hpc_s7 rfl (by rw [linkedBytes0_size]; decide))
  obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step i_lea_rsi32 s7 := ⟨_, rfl⟩
  have hs8 := step_lea_rsp s7 .rsi 32#64 5 hs7.1
  rw [← hs8_eq] at hs8
  have hrsi_s8 : s8.regs.get .rsi = e.cpu.regs.get .rsp - 24#64 := by rw [hs8.2.2.2.2.1, hrsp_s7, val_sub56_add32]
  have hrdi_s8 : s8.regs.get .rdi = addr a.validator := by rw [hs8.2.2.2.2.2 .rdi (by decide), hrdi_s7]
  have hrsp_s8 : s8.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hs8.2.2.2.2.2 .rsp (by decide), hrsp_s7]
  have hpc_s8 : s8.rip = e.base + BitVec.ofNat 64 42 := by rw [hs8.2.2.1, hpc_s7]; exact val_add_tail _ _ _
  have hmem_s8 : s8.mem = s6.mem := hs8.2.1.trans hs7.2.1
  have hf8 : e.fetch s8 = some (i_call disp1) := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes0 disp1) (instrAt0 disp1) e.base s8 42 (i_call disp1)
      (by rw [hmem_s8]; exact hload_s6) hpc_s8 rfl (by rw [linkedBytes0_size]; dsimp only [i_call]; omega))
  have hc1_canon : canonical (s8.rip + 5#64 + disp1) = true := by
    rw [hpc_s8, val_add_42_5_sub]
    have hc := (hload_base.2.2 ⟨0, by rw [c1Bytes_size]; decide⟩).1
    simpa using hc
  obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step (i_call disp1) s8 := ⟨_, rfl⟩
  have hs9 := step_call_rel s8 disp1 hs8.1 hc1_canon
  rw [← hs9_eq] at hs9
  have hmem_s9 : s9.mem = s6.mem.writeN (e.cpu.regs.get .rsp - 64#64) (e.base + 47#64) 8 := by
    rw [hs9.2.1, hmem_s8, hrsp_s8, val_sub56_sub8_eq, hpc_s8, val_add_tail]
  have hpc_s9 : s9.rip = c1Base := by rw [hs9.2.2.1, hpc_s8]; exact val_add_42_5_sub _ _
  have hrsp_s9 : s9.regs.get .rsp = e.cpu.regs.get .rsp - 64#64 := by rw [hs9.2.2.2.2.1, hrsp_s8, val_sub56_sub8_eq]
  have hrdi_s9 : s9.regs.get .rdi = addr a.validator := by rw [hs9.2.2.2.2.2 .rdi (by decide), hrdi_s8]
  have hrsi_s9 : s9.regs.get .rsi = e.cpu.regs.get .rsp - 24#64 := by rw [hs9.2.2.2.2.2 .rsi (by decide), hrsi_s8]
  have hdf_s9 : s9.flags.df = false := by
    rw [hs9.2.2.2.1, hs8.2.2.2.1, hs7.2.2.2.1, hs6.2.2.2.1, hs5.2.2.2.1, hs4.2.2.2.1, hs3.2.2.2.1, hs2.2.2.2.1, hs1.2.2.2.1, hadm.direction]
  have hload_s9 : bytesLoaded (linkedBytes0 disp1) e.base s9.mem := by
    rw [hmem_s9]; exact bytesLoaded_writeN_sub hText hSizeLt hrsp_ge hrsp_le (by omega) (by omega) hStackNoCode hbound rfl hload_s6
  have hc1_nw : ∀ k : Fin c1Bytes.size, ¬e.authority.writable (c1Base + BitVec.ofNat 64 k.val) := fun k =>
    (hc1Auth _ (offset_lt_of_lt k.isLt (by rw [c1Bytes_size]; omega))).2.2
  have hs9_eq_outside : ∀ p, (∀ k : Nat, 8 ≤ k → k ≤ 112 → ¬Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 k).toNat 8 p) →
      s9.mem.read p = e.cpu.mem.read p := by
    intro p hns
    rw [hmem_s9, writeN_sub_outside_eq _ _ _ 64 hrsp_ge hrsp_le (by omega) _ (hns 64 (by omega) (by omega)),
        hmem_s6, writeN_sub_outside_eq _ _ _ 32 hrsp_ge hrsp_le (by omega) _ (hns 32 (by omega) (by omega)),
        hmem_s4, writeN_sub_outside_eq _ _ _ 40 hrsp_ge hrsp_le (by omega) _ (hns 40 (by omega) (by omega)),
        hmem_s3, writeN_sub_outside_eq _ _ _ 48 hrsp_ge hrsp_le (by omega) _ (hns 48 (by omega) (by omega)),
        hmem_s2, writeN_sub_outside_eq _ _ _ 56 hrsp_ge hrsp_le (by omega) _ (hns 56 (by omega) (by omega))]
  have hc1_stack_agree : ∀ p, ¬e.authority.writable p → s9.mem.read p = e.cpu.mem.read p := by
    intro p hnw; apply hs9_eq_outside
    intro k _ hk hw; apply hnw; apply (hadm.stackPerm _ ?_).2
    unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p k hrsp_ge hrsp_le hk hw
  have hc1_load_s9 : bytesLoaded c1Bytes c1Base s9.mem :=
    bytesLoaded_mono hload_base.2 fun k => hc1_stack_agree _ (hc1_nw k)
  have hs9_mem_out : ∀ p, ¬stack e p → s9.mem.read p = m p := by
    intro p hns
    rw [hs9_eq_outside _ (fun k _ hk hw => hns (by unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p k hrsp_ge hrsp_le hk hw)),
        hadm.memory]
  let c1Env : Env :=
    { base := c1Base
      textSize := c1Bytes.size
      fetch := fetchAt c1Bytes c1InstrAt c1Base
      loaded := bytesLoaded c1Bytes c1Base
      valid := True
      calleeName := e.calleeName
      cpu := s9
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  let c1Args : Lantern.Reference.HasEth1WithdrawalCredential.Args :=
    ⟨a.validator, (e.cpu.regs.get .rsp - 24#64).toNat⟩
  have hc1Entry : Lantern.Reference.HasEth1WithdrawalCredential.spec.entry s9.mem.read c1Args := by
    refine ⟨he.2.1, he.2.2.1, val_sub_aligned8 _ 24 hrsp_ge hadm.aligned (by decide) (by omega),
            val_sub_fits8 _ 24 hrsp_ge hrsp_le (by omega), ?_⟩
    exact apart_of_disjoint c1Args.out 8 a.validator 128 (by decide) (by decide) (val_sub_fits8 _ 24 hrsp_ge hrsp_le (by omega)) he.2.2.1 fun p hw1 hw2 => by
      apply (hadm.stackApart _ ?_).2.1; left; exact hw2
      unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 24 hrsp_ge hrsp_le (by omega) hw1
  have hc1Adm : Lantern.X86_64.lantern_has_eth1_withdrawal_credential.machine.admissible c1Env s9.mem.read c1Args := by
    refine ⟨⟨⟨none, .mainnet, some .capella, 0⟩, by simp [Lantern.Models.X86_64.lantern_has_eth1_withdrawal_credential.variants],
              ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := hc1_load_s9
        live := hs9.1
        pc := by simpa [c1Env] using hpc_s9
        memory := fun _ => rfl
        argCount := by simp [Lantern.Reference.HasEth1WithdrawalCredential.argsList]
        argFit := by
          intro x hx
          simp only [Lantern.Reference.HasEth1WithdrawalCredential.argsList, c1Args, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · have hv := he.2.2.1; unfold Fits at hv; omega
          · exact BitVec.isLt _
        argValues := by
          intro i hi
          rcases i with _ | i
          · simp [c1Env, c1Args, sysvArgRegs, Lantern.Reference.HasEth1WithdrawalCredential.argsList, hrdi_s9]
          · rcases i with _ | i
            · change s9.regs.get .rsi = addr c1Args.out
              rw [hrsi_s9]; exact (addr_sub_toNat (e.cpu.regs.get .rsp) 24).symm
            · exfalso; simp [Lantern.Reference.HasEth1WithdrawalCredential.argsList] at hi; omega
        direction := hdf_s9
        aligned := by simpa [c1Env, hrsp_s9] using val_sub64_aligned _ hrsp_ge hadm.aligned
        stackFits := by simpa [c1Env, hrsp_s9] using val_sub64_stackFits _ 8 hrsp_ge hrsp_le (by omega)
        returnCanonical := by
          have hret : s9.mem.readSize .q (s9.regs.get .rsp) = e.base + 47#64 := by
            rw [hrsp_s9, hmem_s9]; exact readSize_q_write8_sub _ _ _ 64 hrsp_ge hrsp_le (by omega)
          rw [hret]; exact (hload_base.1.2 ⟨47, by rw [linkedBytes0_size]; omega⟩).1
        stackApart := by
          intro p hs
          unfold stack stackLow at hs
          simp only [c1Env, hrsp_s9] at hs
          have hst_e : stack e p := by
            unfold stack stackLow; rw [hbound]
            exact val_stack_c1_in_120 _ p hrsp_ge hrsp_le hs
          refine ⟨?_, ?_, ?_⟩
          · intro hc; exact (hc1Auth _ hc).2.2 (hadm.stackPerm _ hst_e).2
          · exact fun hr => (hadm.stackApart _ hst_e).2.1 (Or.inl hr)
          · exact val_disj_stack_c1_within _ p hrsp_ge hrsp_le hs
        dataApart := by
          intro p hw hc
          have hst_e : stack e p := by
            unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 24 hrsp_ge hrsp_le (by omega) hw
          exact (hc1Auth _ hc).2.2 (hadm.stackPerm _ hst_e).2
        codePerm := fun p hc => ⟨(hc1Auth _ hc).1, (hc1Auth _ hc).2.1⟩
        stackPerm := by
          intro p hs; apply hadm.stackPerm
          unfold stack stackLow at hs ⊢; simp only [c1Env, hrsp_s9] at hs; rw [hbound]
          exact val_stack_c1_in_120 _ p hrsp_ge hrsp_le hs
        readPerm := fun p hr => hadm.readPerm p (Or.inl hr)
        writePerm := by
          intro p hw; apply hadm.stackPerm
          unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 24 hrsp_ge hrsp_le (by omega) hw }
  obtain ⟨⟨f1, r1, tr1, hrun1, hcl1, rfl⟩, hspec1⟩ :=
    Lantern.X86_64.lantern_has_eth1_withdrawal_credential.equal c1Env s9.mem.read c1Args hc1Entry hc1Adm
  have hexec1 := hspec1 f1 _ ⟨tr1, hrun1, hcl1, rfl⟩
  have hc1_out_hold : HoldsU64 f1.mem.read c1Args.out
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1 else 0) := by
    have h := hexec1.1.result.2
    rw [c1_readable_agree s9.mem.read m a.validator c1Args.out a.out he.2.2.1 (fun p hp => hs9_mem_out p fun hs => (hadm.stackApart _ hs).2.1 (Or.inl hp))] at h
    exact h
  have hrun1_e : Run e.fetch s9 tr1 f1 :=
    run_mono (fun s i hf => by rw [hFetch0]; exact fetchAt_combinedFetch0_agree (fun p hp => hc1DisjCode p (by change (p - e.base).toNat < e.textSize; rw [hText]; simpa [linkedBytes0_size, bytes0_size] using hp)) hf) hrun1
  have hc1_disj_out_code : ∀ k < 15, ¬Within c1Args.out 8 (c1Base + BitVec.ofNat 64 k) := by
    intro k hk hw; apply (hc1Auth _ (offset_lt_of_lt hk (by rw [c1Bytes_size]; omega))).2.2
    apply (hadm.stackPerm _ ?_).2
    unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ _ 24 hrsp_ge hrsp_le (by omega) hw
  have hc1_disj_out_stack : ∀ j < 8, ¬Within c1Args.out 8 (s9.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj; rw [hrsp_s9]; exact val_disj_sub64_sub_j _ 24 hrsp_ge hrsp_le (by omega) j hj
  have hc1_canon : canonical (s9.mem.readSize .q (s9.regs.get .rsp)) = true := by
    have hret : s9.mem.readSize .q (s9.regs.get .rsp) = e.base + 47#64 := by
      rw [hrsp_s9, hmem_s9]; exact readSize_q_write8_sub _ _ _ 64 hrsp_ge hrsp_le (by omega)
    rw [hret]; exact (hload_base.1.2 ⟨47, by rw [linkedBytes0_size]; omega⟩).1
  obtain ⟨hf1_live, _, hlen1, hreads1, hwrites1, hnocall1, hrsp1_obs⟩ :=
    eth1_trace_info hc1_load_s9 hs9.1 hpc_s9 (by simpa [c1Args] using (hrsi_s9.trans (addr_sub_toNat _ 24).symm))
      (val_sub_fits8 _ 24 hrsp_ge hrsp_le (by omega)) hc1_disj_out_code hc1_disj_out_stack hc1_canon hrun1 hcl1
  have hret1 := hexec1.2
  have hf1_unch : ∀ p, ¬Within c1Args.out 8 p → ¬stack c1Env p → f1.mem.read p = s9.mem.read p :=
    fun p hnw hns => hexec1.1.unchanged p hnw (fun h => False.elim h) hns
  have hf1_load : bytesLoaded (linkedBytes0 disp1) e.base f1.mem := by
    refine bytesLoaded_mono hload_s9 fun k => hf1_unch _ ?_ ?_
    · intro hw
      have hst_e : stack e (e.base + BitVec.ofNat 64 k.val) := by
        unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ _ 24 hrsp_ge hrsp_le (by omega) hw
      exact hStackNoCode _ hst_e (by
        change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [linkedBytes0_size] at k; omega), hText]
        simpa [linkedBytes0_size, bytes0_size] using k.isLt)
    · intro hst
      have hst_e : stack e (e.base + BitVec.ofNat 64 k.val) := by
        unfold stack stackLow at hst ⊢; simp only [c1Env, hrsp_s9] at hst; rw [hbound]
        exact val_stack_c1_in_120 _ _ hrsp_ge hrsp_le hst
      exact hStackNoCode _ hst_e (by
        change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [linkedBytes0_size] at k; omega), hText]
        simpa [linkedBytes0_size, bytes0_size] using k.isLt)
  have hf1_pc : f1.rip = e.base + BitVec.ofNat 64 47 := by
    rw [hret1.1, hrsp_s9, hmem_s9]; exact readSize_q_write8_sub _ _ _ 64 hrsp_ge hrsp_le (by omega)
  have hf1_rsp : f1.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by
    rw [hret1.2.1, hrsp_s9]; exact val_sub64_add8_eq _
  have hf1_df : f1.flags.df = false := hret1.2.2.2
  have hf1_saved : ∀ g ∈ sysvCalleeSaved, f1.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hret1.2.2.1 g hg]
    have hne_rsp : g ≠ .rsp := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hne_rdi : g ≠ .rdi := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hne_rsi : g ≠ .rsi := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hne_rax : g ≠ .rax := by intro h; subst h; simp [sysvCalleeSaved] at hg
    rw [hs9.2.2.2.2.2 g hne_rsp, hs8.2.2.2.2.2 g hne_rsi, hs7.2.2.2.2.2 g hne_rdi, hs6.2.2.2.2,
        hs5.2.2.2.2.2 g hne_rax, hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1.2.2.2.2.2 g hne_rsp]
  have hf1_slot_eq : ∀ (aOff : Nat), aOff ≤ 56 →
      (∀ j < 8, ¬Within c1Args.out 8 ((e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff) + BitVec.ofNat 64 j)) →
      f1.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff) = s6.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff) := by
    intro aOff haOff hdisjOut
    apply readSize_q_eq_of_bytes; intro j hj
    rw [hf1_unch _ (hdisjOut j hj) (fun hs => by
          unfold stack stackLow at hs; simp only [c1Env, hrsp_s9] at hs
          have hw : Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff).toNat 8
              ((e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff) + BitVec.ofNat 64 j) := by
            have := within_of_add (val_sub_fits8 _ aOff hrsp_ge hrsp_le (by omega)) hj
            rwa [addr_sub_toNat] at this
          exact val_disj_sub_c1_stack _ aOff hrsp_ge hrsp_le haOff _ hw hs)]
    rw [hmem_s9]; exact writeN_sub_outside_eq _ _ _ 64 hrsp_ge hrsp_le (by omega) _
          (val_disj_slot_64_j _ aOff hrsp_ge hrsp_le haOff j hj)
  have hf1_slot0 : f1.mem.readSize .q (e.cpu.regs.get .rsp - 56#64) = addr a.validator := by
    rw [hf1_slot_eq 56 (by omega) (val_disj_sub_self_j _ 24 56 hrsp_ge hrsp_le (by omega) (by omega))]; exact hslot0_s6
  have hf1_slot8 : f1.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = addr a.balance := by
    rw [hf1_slot_eq 48 (by omega) (val_disj_sub_self_j _ 24 48 hrsp_ge hrsp_le (by omega) (by omega))]
    rw [hmem_s6, readN_writeN_sub_outside_eq _ _ _ 32 hrsp_ge hrsp_le (by omega) _
          (val_disj_sub_self_j _ 32 48 hrsp_ge hrsp_le (by omega) (by omega)),
        hmem_s4, readN_writeN_sub_outside_eq _ _ _ 40 hrsp_ge hrsp_le (by omega) _
          (val_disj_sub_self_j _ 40 48 hrsp_ge hrsp_le (by omega) (by omega)),
        hmem_s3]
    exact readSize_q_write8_sub _ _ _ 48 hrsp_ge hrsp_le (by omega)
  have hf1_slot16 : f1.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.out := by
    rw [hf1_slot_eq 40 (by omega) (val_disj_sub_self_j _ 24 40 hrsp_ge hrsp_le (by omega) (by omega))]
    rw [hmem_s6, readN_writeN_sub_outside_eq _ _ _ 32 hrsp_ge hrsp_le (by omega) _
          (val_disj_sub_self_j _ 32 40 hrsp_ge hrsp_le (by omega) (by omega)),
        hmem_s4]
    exact readSize_q_write8_sub _ _ _ 40 hrsp_ge hrsp_le (by omega)
  have hf1_slot24 : f1.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = BitVec.ofNat 64 32000000000 := by
    rw [hf1_slot_eq 32 (by omega) (val_disj_sub_self_j _ 24 32 hrsp_ge hrsp_le (by omega) (by omega))]
    rw [hmem_s6]
    exact readSize_q_write8_sub _ _ _ 32 hrsp_ge hrsp_le (by omega)
  have hf1_slot32 : f1.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) =
      if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1#64 else 0#64 := by
    have h1 := hc1_out_hold.2
    have hread : f1.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) =
        BitVec.ofNat 64 (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1 else 0) := by
      have hm := readSize_q_u64At f1.mem f1.mem.read c1Args.out (fun _ => rfl) (val_sub_fits8 _ 24 hrsp_ge hrsp_le (by omega))
      rw [addr_sub_toNat] at hm
      apply BitVec.eq_of_toNat_eq
      rw [hm, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> decide)]
    rw [hread]
    cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> rfl
  have hf1_ret : f1.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    apply readSize_q_eq_of_bytes; intro j hj
    rw [hf1_unch _ (val_disj_rsp_slot_j _ 24 hrsp_ge hrsp_le (by omega) (by omega) j hj) (fun hs => by
          unfold stack stackLow at hs; simp only [c1Env, hrsp_s9] at hs
          exact val_disj_sub_rsp_c1_stack _ j hj hrsp_ge hrsp_le hs)]
    exact hs9_eq_outside _ fun k hk8 hk112 => val_disj_rsp_slot_j _ k hrsp_ge hrsp_le hk8 hk112 j hj
  have hf1_mem : ∀ p, ¬stack e p → f1.mem.read p = m p := by
    intro p hns
    rw [hf1_unch _ (fun hw => hns (by unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 24 hrsp_ge hrsp_le (by omega) hw))
          (fun hs => hns (by unfold stack stackLow at hs ⊢; simp only [c1Env, hrsp_s9] at hs; rw [hbound]; exact val_stack_c1_in_120 _ p hrsp_ge hrsp_le hs)),
        hs9_mem_out p hns]
  let trPre := [(e.cpu.rip, i_sub56), (s1.rip, i_st_rdi0), (s2.rip, i_st_rsi8), (s3.rip, i_st_rdx16),
                (s4.rip, i_mov_max), (s5.rip, i_st_rax24), (s6.rip, i_ld_rdi0), (s7.rip, i_lea_rsi32),
                (s8.rip, i_call disp1)]
  have hrunPre : Run e.fetch e.cpu trPre s9 :=
    .step hadm.live hf0 (hs1_eq ▸ .step hs1.1 hf1 (hs2_eq ▸ .step hs2.1 hf2
      (hs3_eq ▸ .step hs3.1 hf3 (hs4_eq ▸ .step hs4.1 hf4 (hs5_eq ▸ .step hs5.1 hf5
      (hs6_eq ▸ .step hs6.1 hf6 (hs7_eq ▸ .step hs7.1 hf7 (hs8_eq ▸ .step hs8.1 hf8 (hs9_eq ▸ .nil s9)))))))))
  have hobsPre : observe e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_mov_max, i_st_rax24, i_ld_rdi0, i_lea_rsi32, i_call disp1] =
      [(e.cpu, i_sub56), (s1, i_st_rdi0), (s2, i_st_rsi8), (s3, i_st_rdx16), (s4, i_mov_max),
       (s5, i_st_rax24), (s6, i_ld_rdi0), (s7, i_lea_rsi32), (s8, i_call disp1)] := by
    simp [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq, hs8_eq]
  have hobs_pre_c1 : observe e.cpu ((trPre ++ tr1).map Prod.snd) =
      observe e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_mov_max, i_st_rax24, i_ld_rdi0, i_lea_rsi32, i_call disp1] ++
      observe s9 (tr1.map Prod.snd) := by
    simp only [trPre, List.map_append, List.map_cons, List.map_nil]
    rw [observe_append]
    have hs9_st : List.foldl (fun acc x => X86.step x acc) e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_mov_max, i_st_rax24, i_ld_rdi0, i_lea_rsi32, i_call disp1] = s9 := by
      simp [hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq, hs8_eq, hs9_eq]
    rw [hs9_st]
  have hPre_reads : dataBytes e false (observe e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_mov_max, i_st_rax24, i_ld_rdi0, i_lea_rsi32, i_call disp1]) = [] := by
    unfold dataBytes
    have hflt : (accessList (observe e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_mov_max, i_st_rax24, i_ld_rdi0, i_lea_rsi32, i_call disp1])).filter (·.write == false) =
        [⟨false, e.cpu.regs.get .rsp - 56#64, 8⟩] := by
      rw [hobsPre]; simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrsp_s6, BitVec.add_zero]
    rw [hflt]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact filter_sub_stack_nil e hbound hrsp_ge hrsp_le 56 (by omega)
  have hPre_writes : dataBytes e true (observe e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_mov_max, i_st_rax24, i_ld_rdi0, i_lea_rsi32, i_call disp1]) = [] := by
    unfold dataBytes
    have hflt : (accessList (observe e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_mov_max, i_st_rax24, i_ld_rdi0, i_lea_rsi32, i_call disp1])).filter (·.write == true) =
        [⟨true, e.cpu.regs.get .rsp - 56#64, 8⟩, ⟨true, e.cpu.regs.get .rsp - 48#64, 8⟩,
         ⟨true, e.cpu.regs.get .rsp - 40#64, 8⟩, ⟨true, e.cpu.regs.get .rsp - 32#64, 8⟩,
         ⟨true, e.cpu.regs.get .rsp - 64#64, 8⟩] := by
      rw [hobsPre]; simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
        hrsp_s1, hrsp_s2, hrsp_s3, hrsp_s5, hrsp_s8, BitVec.add_zero, val_sub56_add8, val_sub56_add16, val_sub56_add24, val_sub56_sub8_eq]
    rw [hflt]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 56 (by omega),
        filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 48 (by omega),
        filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 40 (by omega),
        filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 32 (by omega),
        filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 64 (by omega)]; rfl
  have hc1_reads : dataBytes e false (observe s9 (tr1.map Prod.snd)) =
      ((⟨false, addr (a.validator + 48), 1⟩ : DataAccess).addresses).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    unfold dataBytes; rw [hreads1, hrdi_s9, hrsp_s9]
    have ha48 : addr a.validator + 48#64 = addr (a.validator + 48) :=
      addr_add_nat a.validator 48 (by have hv := he.2.2.1; unfold Fits at hv; omega)
    rw [ha48]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    have h64_nil : (((⟨false, e.cpu.regs.get .rsp - 64#64, 8⟩ : DataAccess).addresses).filter
        (fun p => !decide (stack e p) && !decide (code e p))) = [] :=
      filter_sub_stack_nil e hbound hrsp_ge hrsp_le 64 (by omega)
    rw [h64_nil, List.append_nil]
  have hc1_writes : dataBytes e true (observe s9 (tr1.map Prod.snd)) = [] := by
    unfold dataBytes; rw [hwrites1, hrsi_s9]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 24 (by omega)
  have hPre_calls : calls e (observe e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_mov_max, i_st_rax24, i_ld_rdi0, i_lea_rsi32, i_call disp1]) =
      ["lantern_has_eth1_withdrawal_credential"] := by
    rw [hobsPre]; simp only [calls, List.filterMap_cons, List.filterMap_nil, callName]
    have ht : s8.rip + BitVec.ofNat 64 5 + disp1 = c1Base := by rw [hpc_s8]; exact val_add_42_5_sub _ _
    change [e.calleeName (s8.rip + BitVec.ofNat 64 5 + disp1)] = _; rw [ht, hc1Name]
  have hc1_calls : calls e (observe s9 (tr1.map Prod.snd)) = [] := by
    apply List.filterMap_eq_nil_iff.mpr; intro x hx; exact callName_eq_none_of_isCall_false e x.1 x.2 (hnocall1 x hx)
  refine ⟨c1Base, f1, trPre, tr1, hc1Name, hFetch0, run_append hrunPre hrun1_e, ?_, hcl1, rfl, hlen1, hf1_live, hf1_pc, hf1_rsp, hf1_df,
    hf1_saved, hf1_load, hf1_slot0, hf1_slot8, hf1_slot16, hf1_slot24, hf1_slot32, hf1_ret, hf1_mem, ?_, ?_, ?_, ?_⟩
  · intro trRest h1 h2
    rw [List.append_assoc]
    simp only [trPre, List.cons_append, List.nil_append]
    rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl)]
    exact closes_call_append (by rfl) (by rfl) h1 h2
  · rw [hobs_pre_c1, dataBytes_append, hPre_reads, hc1_reads]; rfl
  · rw [hobs_pre_c1, dataBytes_append, hPre_writes, hc1_writes]; rfl
  · rw [hobs_pre_c1, calls_append, hPre_calls, hc1_calls]; rfl
  · intro x hx; rw [hobs_pre_c1, List.mem_append] at hx
    rcases hx with hxPre | hxc1
    · rw [hobsPre] at hxPre; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxPre
      rcases hxPre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := val_sub_diff_8 (e.cpu.regs.get .rsp) hrsp_le; rw [h]; decide
      · rw [hrsp_s1]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
      · rw [hrsp_s2]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
      · rw [hrsp_s3]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
      · rw [hrsp_s4]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
      · rw [hrsp_s5]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
      · rw [hrsp_s6]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
      · rw [hrsp_s7]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
      · rw [hrsp_s8]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
    · rw [hrsp1_obs x hxc1, hrsp_s9]
      have h := val_sub_diff_72 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide

private theorem eval_branch0 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi0 : HasImage0 e) (hfk : ¬(5 ≤ a.fork.number))
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 120) (hoff : e.entryOffset = 0) (he : spec.entry m a) :
    ∃ f tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧
      tr.length = 29 ∧
      Returned e f ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      HoldsU64 f.mem.read a.out (if isPartiallyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬stack e p → ¬Within a.out 8 p → f.mem.read p = m p) ∧
      dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
        ([(⟨false, addr (a.validator + 48), 1⟩ : DataAccess),
          ⟨false, addr (a.validator + 80), 8⟩,
          ⟨false, addr a.balance, 8⟩].flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu (tr.map Prod.snd)) =
        ((⟨true, addr a.out, 8⟩ : DataAccess).addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      calls e (observe e.cpu (tr.map Prod.snd)) =
        ["lantern_has_eth1_withdrawal_credential"] ∧
      stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 120 := by
  have hText : e.textSize = bytes0.size := by rcases hi0 with ⟨h, _⟩; exact h
  have hrsp_ge : 112 ≤ (e.cpu.regs.get .rsp).toNat := by have := hadm.stackFits; rw [hbound] at this; omega
  have hrsp_le : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8 := by have := hadm.stackFits; omega
  obtain ⟨c1Base, f1, trPre, tr1, _, hFetch0, hrun12, hclWrap, hcl1, hlenPre, hlen1,
    hf1_live, hf1_pc, hf1_rsp, hf1_df, hf1_saved, hf1_load, hf1_slot0, hf1_slot8,
    hf1_slot16, hf1_slot24, hf1_slot32, hf1_ret, hf1_mem, hReads12, hWrites12, hCalls12, hRsp12⟩ :=
    eval_branch0_c1 e m a hi0 hadm hbound hoff he
  let disp1 := c1Base - (e.base + 47#64)
  have hFetchSub : ∀ s i, fetchAt (linkedBytes0 disp1) (instrAt0 disp1) e.base s = some i → e.fetch s = some i := by
    intro s i hf; rw [hFetch0]; unfold combinedFetch0; rw [hf]
  obtain ⟨f, trT, hrunT, hclT, hlenT, hRetT, hOkT, hOutT, hUnchT, hReadsT, hWritesT, hCallsT, hRspT⟩ :=
    eval_tail e m a (linkedBytes0 disp1) (instrAt0 disp1) 47
      (HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩) 32000000000 (by decide)
      (by rw [hText, bytes0_size, linkedBytes0_size]) (by rw [linkedBytes0_size]) (by rw [linkedBytes0_size]; decide)
      hFetchSub rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      he hadm hbound f1 hf1_live hf1_pc hf1_rsp hf1_df hf1_saved hf1_load
      hf1_slot0 hf1_slot8 hf1_slot16 hf1_slot24 hf1_slot32 hf1_ret hf1_mem
  let tr := (trPre ++ tr1) ++ trT
  have hrun : Run e.fetch e.cpu tr f := run_append hrun12 hrunT
  have hcl : closes 0 tr = true := hclWrap trT hcl1 hclT
  have hlen : tr.length = 29 := by simp only [tr, List.length_append, hlenPre, hlen1, hlenT]
  have hobs_all : observe e.cpu (tr.map Prod.snd) =
      observe e.cpu ((trPre ++ tr1).map Prod.snd) ++ observe f1 (trT.map Prod.snd) := by
    simp only [tr, List.map_append]; rw [observe_append]
    have hf1_st := run_foldl_eq hrun12
    rw [← List.map_append, hf1_st]
  have hresEq :
      (HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ &&
        decide (u64At m (a.validator + 80) = 32000000000) &&
        decide (32000000000 < u64At m a.balance)) =
      isPartiallyWithdrawableBool m a := by
    rw [isPartiallyWithdrawableBool_eq, credFlag, maxEffVal]; simp [hfk]
  have hTail_reads : dataBytes e false (observe f1 (trT.map Prod.snd)) =
      ([(⟨false, addr (a.validator + 80), 8⟩ : DataAccess), ⟨false, addr a.balance, 8⟩].flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    unfold dataBytes; rw [hReadsT]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [filter_sub_stack_nil e hbound hrsp_ge hrsp_le 56 (by omega),
        filter_sub_stack_nil e hbound hrsp_ge hrsp_le 48 (by omega),
        filter_sub_stack_nil e hbound hrsp_ge hrsp_le 24 (by omega),
        filter_sub_stack_nil e hbound hrsp_ge hrsp_le 32 (by omega),
        filter_sub_stack_nil e hbound hrsp_ge hrsp_le 40 (by omega),
        filter_rsp_stack_nil e hbound hrsp_ge hrsp_le]
    simp
  have hTail_writes : dataBytes e true (observe f1 (trT.map Prod.snd)) =
      ((⟨true, addr a.out, 8⟩ : DataAccess).addresses).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    unfold dataBytes; rw [hWritesT]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hreads : dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
      ([(⟨false, addr (a.validator + 48), 1⟩ : DataAccess),
        ⟨false, addr (a.validator + 80), 8⟩,
        ⟨false, addr a.balance, 8⟩].flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs_all, dataBytes_append, hReads12, hTail_reads]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
  have hwrites : dataBytes e true (observe e.cpu (tr.map Prod.snd)) =
      ((⟨true, addr a.out, 8⟩ : DataAccess).addresses).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs_all, dataBytes_append, hWrites12, hTail_writes]; simp
  have hcalls : calls e (observe e.cpu (tr.map Prod.snd)) =
      ["lantern_has_eth1_withdrawal_credential"] := by
    rw [hobs_all, calls_append, hCalls12, hCallsT]; rfl
  have hstack : stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 120 := by
    rw [hobs_all]; apply stackUse_le_of_all; intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx12 | hxT
    · exact hRsp12 x hx12
    · rcases hRspT x hxT with h | h <;> rw [h]
      · have h8 := val_sub_diff_8 _ hrsp_le; omega
      · have h64 := val_sub_diff_64 _ hrsp_ge hrsp_le; omega
  rw [hresEq] at hOutT
  exact ⟨f, tr, hrun, hcl, hlen, hRetT, hOkT, hOutT, hUnchT, hreads, hwrites, hcalls, hstack⟩

private theorem eval_branch1_gmb (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi1 : HasImage1 e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 120) (hoff : e.entryOffset = 0) (he : spec.entry m a) :
    ∃ (gmbBase execBase : Val) (gmbFetch execFetch : Cpu → Option Instr)
      (_gmbLoaded execLoaded : Mem → Prop) (fGmb : Cpu) (trPre trGmb : List (Val × Instr)),
      let disp1 := gmbBase - (e.base + 28#64)
      let disp2 := execBase - (e.base + 42#64)
      disp1 = (disp1.setWidth 32).signExtend 64 ∧
      disp2 = (disp2.setWidth 32).signExtend 64 ∧
      e.calleeName gmbBase = "lantern_get_max_effective_balance" ∧
      e.calleeName execBase = "lantern_has_execution_withdrawal_credential" ∧
      Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.fixEnv
        { base := execBase, textSize := execBytes.size, fetch := execFetch, loaded := execLoaded,
          valid := True, calleeName := e.calleeName, cpu := default, authority := e.authority,
          bound := 56, entryOffset := 0 } ∧
      (∀ p, (p - execBase).toNat < execBytes.size →
        e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
      (∀ p, code e p → ¬((p - execBase).toNat < execBytes.size)) ∧
      (∀ s ins, execFetch s = some ins → ¬code e s.rip ∧ (gmbFetch s = none ∨ gmbFetch s = some ins)) ∧
      e.fetch = combinedFetch1 (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base gmbFetch execFetch ∧
      Run e.fetch e.cpu (trPre ++ trGmb) fGmb ∧
      (∀ trRest, closes 0 trGmb = true → closes 0 trRest = true →
        closes 0 ((trPre ++ trGmb) ++ trRest) = true) ∧
      closes 0 trGmb = true ∧
      trPre.length = 6 ∧
      trGmb.length = (if m (addr (a.validator + 48)) == 2#8 then 21 else 20) ∧
      fGmb.ms = none ∧
      fGmb.rip = e.base + BitVec.ofNat 64 28 ∧
      fGmb.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 ∧
      fGmb.flags.df = false ∧
      (∀ g ∈ sysvCalleeSaved, fGmb.regs.get g = e.cpu.regs.get g) ∧
      bytesLoaded (linkedBytes1 disp1 disp2) e.base fGmb.mem ∧
      execLoaded fGmb.mem ∧
      fGmb.mem.readSize .q (e.cpu.regs.get .rsp - 56#64) = addr a.validator ∧
      fGmb.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = addr a.balance ∧
      fGmb.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.out ∧
      fGmb.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) =
        BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) ∧
      (∀ j < 8, fGmb.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
        e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j)) ∧
      (∀ p, ¬stack e p → fGmb.mem.read p = m p) ∧
      dataBytes e false (observe e.cpu ((trPre ++ trGmb).map Prod.snd)) =
        ((⟨false, addr (a.validator + 48), 1⟩ : DataAccess).addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu ((trPre ++ trGmb).map Prod.snd)) = [] ∧
      calls e (observe e.cpu ((trPre ++ trGmb).map Prod.snd)) =
        ["lantern_get_max_effective_balance", "lantern_has_compounding_withdrawal_credential"] ∧
      (∀ x ∈ observe e.cpu ((trPre ++ trGmb).map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120) := by
  rcases hi1 with ⟨hText, gmbBase, execBase, gmbFetch, execFetch, gmbLoaded, execLoaded,
    hdisp1, hdisp2, hgmbName, hexecName, hGmbFix0, hExecFix0,
    hgmbAuth, hexecAuth, hgmbDisjCode, hexecDisjCode, hgmbFetchDisj, hexecFetchDisj, hFetch1, hLoad1⟩
  let disp1 := gmbBase - (e.base + 28#64)
  let disp2 := execBase - (e.base + 42#64)
  have hrsp_ge : 112 ≤ (e.cpu.regs.get .rsp).toNat := by have := hadm.stackFits; rw [hbound] at this; omega
  have hrsp_le : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8 := by have := hadm.stackFits; omega
  have hStackNoCode : ∀ p, stack e p → ¬code e p := fun p hs => (hadm.stackApart p hs).1
  have hload_base : bytesLoaded (linkedBytes1 disp1 disp2) e.base e.cpu.mem ∧ gmbLoaded e.cpu.mem ∧ execLoaded e.cpu.mem := by
    have h := hadm.loaded; rw [hLoad1] at h; exact h
  have hFetchSub : ∀ s i, fetchAt (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base s = some i → e.fetch s = some i := by
    intro s i hf; rw [hFetch1]; unfold combinedFetch1; rw [hf]
  have hSizeLt : (linkedBytes1 disp1 disp2).size < 2 ^ 64 := by rw [linkedBytes1_size]; omega
  have harg0 : e.cpu.regs.get .rdi = addr a.validator := by
    have h := hadm.argValues 0 (by simp [argsList]); simpa [argsList, sysvArgRegs] using h
  have harg1 : e.cpu.regs.get .rsi = addr a.balance := by
    have h := hadm.argValues 1 (by simp [argsList]); simpa [argsList, sysvArgRegs] using h
  have harg2 : e.cpu.regs.get .rdx = addr a.out := by
    have h := hadm.argValues 2 (by simp [argsList]); simpa [argsList, sysvArgRegs] using h
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hoff] using hadm.pc
  have hf0 : e.fetch e.cpu = some i_sub56 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base e.cpu 0 i_sub56 hload_base.1
      hpc0 rfl (by rw [linkedBytes1_size]; decide))
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i_sub56 e.cpu := ⟨_, rfl⟩
  have hs1 := step_sub_rsp e.cpu 56#64 4 hadm.live
  rw [← hs1_eq] at hs1
  have hrsp_s1 : s1.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := hs1.2.2.2.2.1
  have hrdi_s1 : s1.regs.get .rdi = addr a.validator := by rw [hs1.2.2.2.2.2 .rdi (by decide), harg0]
  have hrsi_s1 : s1.regs.get .rsi = addr a.balance := by rw [hs1.2.2.2.2.2 .rsi (by decide), harg1]
  have hrdx_s1 : s1.regs.get .rdx = addr a.out := by rw [hs1.2.2.2.2.2 .rdx (by decide), harg2]
  have hpc_s1 : s1.rip = e.base + BitVec.ofNat 64 4 := by
    rw [hs1.2.2.1, hpc0]; exact val_add_tail _ _ _
  have hf1 : e.fetch s1 = some i_st_rdi0 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base s1 4 i_st_rdi0
      (by rw [hs1.2.1]; exact hload_base.1) hpc_s1 rfl (by rw [linkedBytes1_size]; decide))
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i_st_rdi0 s1 := ⟨_, rfl⟩
  have hs2 := step_mov_store_mem s1 .rsp 0#64 .rdi 4 hs1.1
  have hs2_eq' : s2 = X86.step ⟨.mov .q (.mem { base := some .rsp, disp := 0#64 }) (.reg .rdi false), 4⟩ s1 := hs2_eq
  rw [← hs2_eq'] at hs2
  have hmem_s2 : s2.mem = e.cpu.mem.writeN (e.cpu.regs.get .rsp - 56#64) (addr a.validator) 8 := by
    rw [hs2.2.1, hs1.2.1, hrsp_s1, BitVec.add_zero, hrdi_s1]
  have hrsp_s2 : s2.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hs2.2.2.2.2, hrsp_s1]
  have hrdi_s2 : s2.regs.get .rdi = addr a.validator := by rw [hs2.2.2.2.2, hrdi_s1]
  have hrsi_s2 : s2.regs.get .rsi = addr a.balance := by rw [hs2.2.2.2.2, hrsi_s1]
  have hrdx_s2 : s2.regs.get .rdx = addr a.out := by rw [hs2.2.2.2.2, hrdx_s1]
  have hpc_s2 : s2.rip = e.base + BitVec.ofNat 64 8 := by rw [hs2.2.2.1, hpc_s1]; exact val_add_tail _ _ _
  have hload_s2 : bytesLoaded (linkedBytes1 disp1 disp2) e.base s2.mem := by
    rw [hmem_s2]; exact bytesLoaded_writeN_sub hText hSizeLt hrsp_ge hrsp_le (by omega) (by omega) hStackNoCode hbound rfl hload_base.1
  have hf2 : e.fetch s2 = some i_st_rsi8 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base s2 8 i_st_rsi8 hload_s2 hpc_s2 rfl (by rw [linkedBytes1_size]; decide))
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i_st_rsi8 s2 := ⟨_, rfl⟩
  have hs3 := step_mov_store_mem s2 .rsp 8#64 .rsi 5 hs2.1
  rw [← hs3_eq] at hs3
  have hmem_s3 : s3.mem = s2.mem.writeN (e.cpu.regs.get .rsp - 48#64) (addr a.balance) 8 := by
    rw [hs3.2.1, hrsp_s2, val_sub56_add8, hrsi_s2]
  have hrsp_s3 : s3.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hs3.2.2.2.2, hrsp_s2]
  have hrdi_s3 : s3.regs.get .rdi = addr a.validator := by rw [hs3.2.2.2.2, hrdi_s2]
  have hrdx_s3 : s3.regs.get .rdx = addr a.out := by rw [hs3.2.2.2.2, hrdx_s2]
  have hpc_s3 : s3.rip = e.base + BitVec.ofNat 64 13 := by rw [hs3.2.2.1, hpc_s2]; exact val_add_tail _ _ _
  have hload_s3 : bytesLoaded (linkedBytes1 disp1 disp2) e.base s3.mem := by
    rw [hmem_s3]; exact bytesLoaded_writeN_sub hText hSizeLt hrsp_ge hrsp_le (by omega) (by omega) hStackNoCode hbound rfl hload_s2
  have hf3 : e.fetch s3 = some i_st_rdx16 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base s3 13 i_st_rdx16 hload_s3 hpc_s3 rfl (by rw [linkedBytes1_size]; decide))
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i_st_rdx16 s3 := ⟨_, rfl⟩
  have hs4 := step_mov_store_mem s3 .rsp 16#64 .rdx 5 hs3.1
  rw [← hs4_eq] at hs4
  have hmem_s4 : s4.mem = s3.mem.writeN (e.cpu.regs.get .rsp - 40#64) (addr a.out) 8 := by
    rw [hs4.2.1, hrsp_s3, val_sub56_add16, hrdx_s3]
  have hrsp_s4 : s4.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hs4.2.2.2.2, hrsp_s3]
  have hrdi_s4 : s4.regs.get .rdi = addr a.validator := by rw [hs4.2.2.2.2, hrdi_s3]
  have hpc_s4 : s4.rip = e.base + BitVec.ofNat 64 18 := by rw [hs4.2.2.1, hpc_s3]; exact val_add_tail _ _ _
  have hload_s4 : bytesLoaded (linkedBytes1 disp1 disp2) e.base s4.mem := by
    rw [hmem_s4]; exact bytesLoaded_writeN_sub hText hSizeLt hrsp_ge hrsp_le (by omega) (by omega) hStackNoCode hbound rfl hload_s3
  have hf4 : e.fetch s4 = some i_lea_rsi24 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base s4 18 i_lea_rsi24 hload_s4 hpc_s4 rfl (by rw [linkedBytes1_size]; decide))
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i_lea_rsi24 s4 := ⟨_, rfl⟩
  have hs5 := step_lea_rsp s4 .rsi 24#64 5 hs4.1
  rw [← hs5_eq] at hs5
  have hrsi_s5 : s5.regs.get .rsi = e.cpu.regs.get .rsp - 32#64 := by rw [hs5.2.2.2.2.1, hrsp_s4, val_sub56_add24]
  have hrdi_s5 : s5.regs.get .rdi = addr a.validator := by rw [hs5.2.2.2.2.2 .rdi (by decide), hrdi_s4]
  have hrsp_s5 : s5.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hs5.2.2.2.2.2 .rsp (by decide), hrsp_s4]
  have hpc_s5 : s5.rip = e.base + BitVec.ofNat 64 23 := by rw [hs5.2.2.1, hpc_s4]; exact val_add_tail _ _ _
  have hmem_s5 : s5.mem = s4.mem := hs5.2.1
  have hf5 : e.fetch s5 = some (i_call disp1) := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base s5 23 (i_call disp1)
      (by rw [hmem_s5]; exact hload_s4) hpc_s5 rfl (by rw [linkedBytes1_size]; dsimp only [i_call]; omega))
  let gmbEnv0 : Env :=
    { base := gmbBase, textSize := gmbBytes.size, fetch := gmbFetch, loaded := gmbLoaded,
      valid := True, calleeName := e.calleeName, cpu := default, authority := e.authority,
      bound := 40, entryOffset := 0 }
  have hgmb_canon : canonical (s5.rip + 5#64 + disp1) = true := by
    rw [hpc_s5, val_add_23_5_sub]
    rcases hGmbFix0 with ⟨_, _, _, _, _, _, _, _, _, hVar⟩
    have hld0 : gmbEnv0.loaded e.cpu.mem := hload_base.2.1
    rcases hVar with ⟨_, _, _, _, _, hld⟩ | ⟨_, _, _, _, _, hld⟩ <;>
      · rw [hld] at hld0
        have hc := (hld0.1.2 ⟨0, by rw [gmbLinkedBytes_size]; decide⟩).1
        simpa using hc
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step (i_call disp1) s5 := ⟨_, rfl⟩
  have hs6 := step_call_rel s5 disp1 hs5.1 hgmb_canon
  rw [← hs6_eq] at hs6
  have hmem_s6 : s6.mem = s4.mem.writeN (e.cpu.regs.get .rsp - 64#64) (e.base + 28#64) 8 := by
    rw [hs6.2.1, hmem_s5, hrsp_s5, val_sub56_sub8_eq, hpc_s5, val_add_tail]
  have hpc_s6 : s6.rip = gmbBase := by rw [hs6.2.2.1, hpc_s5]; exact val_add_23_5_sub _ _
  have hrsp_s6 : s6.regs.get .rsp = e.cpu.regs.get .rsp - 64#64 := by rw [hs6.2.2.2.2.1, hrsp_s5, val_sub56_sub8_eq]
  have hrdi_s6 : s6.regs.get .rdi = addr a.validator := by rw [hs6.2.2.2.2.2 .rdi (by decide), hrdi_s5]
  have hrsi_s6 : s6.regs.get .rsi = e.cpu.regs.get .rsp - 32#64 := by rw [hs6.2.2.2.2.2 .rsi (by decide), hrsi_s5]
  have hdf_s6 : s6.flags.df = false := by
    rw [hs6.2.2.2.1, hs5.2.2.2.1, hs4.2.2.2.1, hs3.2.2.2.1, hs2.2.2.2.1, hs1.2.2.2.1, hadm.direction]
  have hload_s6 : bytesLoaded (linkedBytes1 disp1 disp2) e.base s6.mem := by
    rw [hmem_s6]; exact bytesLoaded_writeN_sub hText hSizeLt hrsp_ge hrsp_le (by omega) (by omega) hStackNoCode hbound rfl hload_s4
  have hs6_eq_outside : ∀ p, (∀ k : Nat, 8 ≤ k → k ≤ 112 → ¬Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 k).toNat 8 p) →
      s6.mem.read p = e.cpu.mem.read p := by
    intro p hns
    rw [hmem_s6, writeN_sub_outside_eq _ _ _ 64 hrsp_ge hrsp_le (by omega) _ (hns 64 (by omega) (by omega)),
        hmem_s4, writeN_sub_outside_eq _ _ _ 40 hrsp_ge hrsp_le (by omega) _ (hns 40 (by omega) (by omega)),
        hmem_s3, writeN_sub_outside_eq _ _ _ 48 hrsp_ge hrsp_le (by omega) _ (hns 48 (by omega) (by omega)),
        hmem_s2, writeN_sub_outside_eq _ _ _ 56 hrsp_ge hrsp_le (by omega) _ (hns 56 (by omega) (by omega))]
  have hs6_nw_agree : ∀ p, ¬e.authority.writable p → s6.mem.read p = e.cpu.mem.read p := by
    intro p hnw; apply hs6_eq_outside
    intro k _ hk hw; apply hnw; apply (hadm.stackPerm _ ?_).2
    unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p k hrsp_ge hrsp_le hk hw
  have hs6_mem_out : ∀ p, ¬stack e p → s6.mem.read p = m p := by
    intro p hns
    rw [hs6_eq_outside _ (fun k _ hk hw => hns (by unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p k hrsp_ge hrsp_le hk hw)),
        hadm.memory]
  let gmbEnv : Env := { gmbEnv0 with cpu := s6, bound := 40 }
  let gmbArgs : Lantern.Reference.GetMaxEffectiveBalance.Args :=
    ⟨a.preset, a.validator, (e.cpu.regs.get .rsp - 32#64).toNat⟩
  have hgmbEntry : Lantern.Reference.GetMaxEffectiveBalance.spec.entry s6.mem.read gmbArgs := by
    refine ⟨he.2.1, he.2.2.1, val_sub_aligned8 _ 32 hrsp_ge hadm.aligned (by decide) (by omega),
            val_sub_fits8 _ 32 hrsp_ge hrsp_le (by omega), ?_⟩
    exact apart_of_disjoint gmbArgs.out 8 a.validator 128 (by decide) (by decide) (val_sub_fits8 _ 32 hrsp_ge hrsp_le (by omega)) he.2.2.1 fun p hw1 hw2 => by
      apply (hadm.stackApart _ ?_).2.1; left; exact hw2
      unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 32 hrsp_ge hrsp_le (by omega) hw1
  have hgmbAuthCode : ∀ p, code gmbEnv p → gmbEnv.authority.readable p ∧ gmbEnv.authority.executable p ∧ ¬gmbEnv.authority.writable p := by
    intro p hc; apply hgmbAuth; simpa [gmbEnv, gmbEnv0, code, gmbBytes_size] using hc
  have hgmbLoad_s6 : gmbLoaded s6.mem :=
    gmb_loaded_mono hGmbFix0 hgmbAuthCode hload_base.2.1 hs6_nw_agree
  have hGmbFix : Lantern.X86_64.lantern_get_max_effective_balance.fixEnv gmbEnv := hGmbFix0
  have hgmbAdm : Lantern.X86_64.lantern_get_max_effective_balance.machine.admissible gmbEnv s6.mem.read gmbArgs := by
    refine ⟨hGmbFix, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := hgmbLoad_s6
        live := hs6.1
        pc := by simpa [gmbEnv, gmbEnv0] using hpc_s6
        memory := fun _ => rfl
        argCount := by simp [Lantern.X86_64.lantern_get_max_effective_balance.argsList, Lantern.Reference.GetMaxEffectiveBalance.argsList]
        argFit := by
          intro x hx
          simp only [Lantern.X86_64.lantern_get_max_effective_balance.argsList, Lantern.Reference.GetMaxEffectiveBalance.argsList, gmbArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · have hv := he.2.2.1; unfold Fits at hv; omega
          · exact BitVec.isLt _
        argValues := by
          intro i hi
          rcases i with _ | i
          · change s6.regs.get .rdi = addr gmbArgs.validator; exact hrdi_s6
          · rcases i with _ | i
            · change s6.regs.get .rsi = addr gmbArgs.out
              rw [hrsi_s6]; exact (addr_sub_toNat (e.cpu.regs.get .rsp) 32).symm
            · exfalso; simp [Lantern.X86_64.lantern_get_max_effective_balance.argsList, Lantern.Reference.GetMaxEffectiveBalance.argsList] at hi; omega
        direction := hdf_s6
        aligned := by simpa [gmbEnv, hrsp_s6] using val_sub64_aligned _ hrsp_ge hadm.aligned
        stackFits := by simpa [gmbEnv, hrsp_s6] using val_sub64_stackFits _ 40 hrsp_ge hrsp_le (by omega)
        returnCanonical := by
          have hret : s6.mem.readSize .q (s6.regs.get .rsp) = e.base + 28#64 := by
            rw [hrsp_s6, hmem_s6]; exact readSize_q_write8_sub _ _ _ 64 hrsp_ge hrsp_le (by omega)
          rw [hret]; exact (hload_base.1.2 ⟨28, by rw [linkedBytes1_size]; omega⟩).1
        stackApart := by
          intro p hs
          unfold stack stackLow at hs
          simp only [gmbEnv, hrsp_s6] at hs
          have hst_e : stack e p := by
            unfold stack stackLow; rw [hbound]
            exact val_stack_gmb_in_120 _ p hrsp_ge hrsp_le hs
          refine ⟨?_, ?_, ?_⟩
          · intro hc; exact (hgmbAuthCode p hc).2.2 (hadm.stackPerm _ hst_e).2
          · exact fun hr => (hadm.stackApart _ hst_e).2.1 (Or.inl hr)
          · exact val_disj_stack_gmb_within _ p hrsp_ge hrsp_le hs
        dataApart := by
          intro p hw hc
          have hst_e : stack e p := by
            unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 32 hrsp_ge hrsp_le (by omega) hw
          exact (hgmbAuthCode p hc).2.2 (hadm.stackPerm _ hst_e).2
        codePerm := fun p hc => ⟨(hgmbAuthCode p hc).1, (hgmbAuthCode p hc).2.1⟩
        stackPerm := by
          intro p hs; apply hadm.stackPerm
          unfold stack stackLow at hs ⊢; simp only [gmbEnv, hrsp_s6] at hs; rw [hbound]
          exact val_stack_gmb_in_120 _ p hrsp_ge hrsp_le hs
        readPerm := fun p hr => hadm.readPerm p (Or.inl hr)
        writePerm := by
          intro p hw; apply hadm.stackPerm
          unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 32 hrsp_ge hrsp_le (by omega) hw }
  obtain ⟨⟨fGmb, rGmb, trGmb, hrunGmb, hclGmb, rfl⟩, hspecGmb⟩ :=
    Lantern.X86_64.lantern_get_max_effective_balance.equal gmbEnv s6.mem.read gmbArgs hgmbEntry hgmbAdm
  have hexecGmb := hspecGmb fGmb _ ⟨trGmb, hrunGmb, hclGmb, rfl⟩
  have hgmb_out_hold : HoldsU64 fGmb.mem.read gmbArgs.out
      (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) := by
    have h := hexecGmb.1.result.2
    rw [gmb_readable_agree a.preset s6.mem.read m a.validator he.2.2.1 (fun p hp => hs6_mem_out p fun hs => (hadm.stackApart _ hs).2.1 (Or.inl hp))] at h
    exact h
  have hrunGmb_e : Run e.fetch s6 trGmb fGmb := by
    refine run_mono (fun s i hf => ?_) hrunGmb
    rw [hFetch1]
    exact fetchAt_combinedFetch1_gmb_agree (fun s ins hfg hc => by
      apply hgmbFetchDisj s ins hfg
      change ((s.rip - e.base).toNat < e.textSize)
      rw [hText, bytes1_size, ← linkedBytes1_size disp1 disp2]; exact hc) hf
  have hGmbStackNoCode : ∀ p, Within (s6.regs.get .rsp - 32#64).toNat 40 p → ¬((p - gmbEnv.base).toNat < gmbBytes.size) := by
    intro p hw hc; apply (hgmbAuthCode p (by simpa [gmbEnv, gmbEnv0, code, gmbBytes_size] using hc)).2.2
    apply (hadm.stackPerm _ ?_).2; unfold stack stackLow; rw [hbound]; rw [hrsp_s6] at hw
    have hw' : (p - (e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 40)).toNat < 40 := by unfold Within at hw; bv_omega
    exact val_stack_gmb_in_120 _ p hrsp_ge hrsp_le hw'
  have hGmbWriteStack : ∀ p, Within (s6.regs.get .rsp - 32#64).toNat 40 p → gmbEnv.authority.writable p := by
    intro p hw; change e.authority.writable p; apply (hadm.stackPerm _ ?_).2
    unfold stack stackLow; rw [hbound]; rw [hrsp_s6] at hw
    have hw' : (p - (e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 40)).toNat < 40 := by unfold Within at hw; bv_omega
    exact val_stack_gmb_in_120 _ p hrsp_ge hrsp_le hw'
  have hGmbDisjOutCode : ∀ k < 60, ¬Within gmbArgs.out 8 (gmbEnv.base + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hcode : code gmbEnv (gmbEnv.base + BitVec.ofNat 64 k) := by
      change ((gmbEnv.base + BitVec.ofNat 64 k) - gmbEnv.base).toNat < gmbEnv.textSize
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
    have hst : stack e (gmbEnv.base + BitVec.ofNat 64 k) := by
      unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ _ 32 hrsp_ge hrsp_le (by omega) hw
    exact (hgmbAuthCode _ hcode).2.2 (hadm.stackPerm _ hst).2
  have hGmbDisjOutStack : ∀ p, Within (s6.regs.get .rsp - 32#64).toNat 40 p → ¬Within gmbArgs.out 8 p := by
    intro p hw; rw [hrsp_s6] at hw; exact val_disj_gmbStack_self _ hrsp_ge hrsp_le p hw
  have hGmbDisjRdi48 : ¬Within (s6.regs.get .rsp - 32#64).toNat 40 (s6.regs.get .rdi + 48#64) := by
    intro hw; apply (hadm.stackApart (s6.regs.get .rdi + 48#64) ?_).2.1; left
    rw [hrdi_s6, addr_add_nat a.validator 48 (by have hv := he.2.2.1; unfold Fits at hv; omega)]
    exact val48_within a.validator he.2.2.1
    unfold stack stackLow; rw [hbound]; rw [hrsp_s6] at hw
    have hw' : (s6.regs.get .rdi + 48#64 - (e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 40)).toNat < 40 := by
      unfold Within at hw; bv_omega
    exact val_stack_gmb_in_120 _ _ hrsp_ge hrsp_le hw'
  have hGmbCanon : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by
    have hret : s6.mem.readSize .q (s6.regs.get .rsp) = e.base + 28#64 := by
      rw [hrsp_s6, hmem_s6]; exact readSize_q_write8_sub _ _ _ 64 hrsp_ge hrsp_le (by omega)
    rw [hret]; exact (hload_base.1.2 ⟨28, by rw [linkedBytes1_size]; omega⟩).1
  obtain ⟨hfGmb_live, hlenGmb, hreadsGmb, hwritesGmb, hcallsGmb, hrspGmb_obs⟩ :=
    gmb_trace_info hGmbFix hgmbLoad_s6 hs6.1 (by simpa [gmbEnv, gmbEnv0] using hpc_s6)
      (by simpa [gmbArgs] using (hrsi_s6.trans (addr_sub_toNat _ 32).symm)) (val_sub_fits8 _ 32 hrsp_ge hrsp_le (by omega))
      (by rw [hrsp_s6]; bv_omega) (by rw [hrsp_s6]; bv_omega)
      hGmbStackNoCode hGmbWriteStack hGmbDisjOutCode hGmbDisjOutStack hGmbDisjRdi48 hGmbCanon hrunGmb hclGmb
  have hretGmb := hexecGmb.2
  have hfGmb_unch : ∀ p, ¬Within gmbArgs.out 8 p → ¬stack gmbEnv p → fGmb.mem.read p = s6.mem.read p :=
    fun p hnw hns => hexecGmb.1.unchanged p hnw (fun h => False.elim h) hns
  have hfGmb_nw : ∀ p, ¬e.authority.writable p → fGmb.mem.read p = s6.mem.read p := by
    intro p hnw; apply hfGmb_unch
    · intro hw; apply hnw; apply (hadm.stackPerm _ ?_).2
      unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 32 hrsp_ge hrsp_le (by omega) hw
    · intro hs; apply hnw; apply (hadm.stackPerm _ ?_).2
      unfold stack stackLow at hs ⊢; simp only [gmbEnv, hrsp_s6] at hs; rw [hbound]
      exact val_stack_gmb_in_120 _ p hrsp_ge hrsp_le hs
  have hfGmb_load : bytesLoaded (linkedBytes1 disp1 disp2) e.base fGmb.mem := by
    refine bytesLoaded_mono hload_s6 fun k => hfGmb_unch _ ?_ ?_
    · intro hw
      have hst_e : stack e (e.base + BitVec.ofNat 64 k.val) := by
        unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ _ 32 hrsp_ge hrsp_le (by omega) hw
      exact hStackNoCode _ hst_e (by
        change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [linkedBytes1_size] at k; omega), hText]
        simpa [linkedBytes1_size, bytes1_size] using k.isLt)
    · intro hst
      have hst_e : stack e (e.base + BitVec.ofNat 64 k.val) := by
        unfold stack stackLow at hst ⊢; simp only [gmbEnv, hrsp_s6] at hst; rw [hbound]
        exact val_stack_gmb_in_120 _ _ hrsp_ge hrsp_le hst
      exact hStackNoCode _ hst_e (by
        change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [linkedBytes1_size] at k; omega), hText]
        simpa [linkedBytes1_size, bytes1_size] using k.isLt)
  let execEnv0 : Env :=
    { base := execBase, textSize := execBytes.size, fetch := execFetch, loaded := execLoaded,
      valid := True, calleeName := e.calleeName, cpu := default, authority := e.authority,
      bound := 56, entryOffset := 0 }
  have hexecAuthCode : ∀ p, code execEnv0 p →
      execEnv0.authority.readable p ∧ execEnv0.authority.executable p ∧ ¬execEnv0.authority.writable p := by
    intro p hc; apply hexecAuth; simpa [execEnv0, code, execBytes_size] using hc
  have hfGmb_execLoad : execLoaded fGmb.mem :=
    exec_loaded_mono (eX := execEnv0) hExecFix0 hexecAuthCode
      (exec_loaded_mono (eX := execEnv0) hExecFix0 hexecAuthCode hload_base.2.2 hs6_nw_agree)
      hfGmb_nw
  have hfGmb_pc : fGmb.rip = e.base + BitVec.ofNat 64 28 := by
    rw [hretGmb.1, hrsp_s6, hmem_s6]; exact readSize_q_write8_sub _ _ _ 64 hrsp_ge hrsp_le (by omega)
  have hfGmb_rsp : fGmb.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by
    rw [hretGmb.2.1, hrsp_s6]; exact val_sub64_add8_eq _
  have hfGmb_df : fGmb.flags.df = false := hretGmb.2.2.2
  have hfGmb_saved : ∀ g ∈ sysvCalleeSaved, fGmb.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hretGmb.2.2.1 g hg]
    have hne_rsp : g ≠ .rsp := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hne_rsi : g ≠ .rsi := by intro h; subst h; simp [sysvCalleeSaved] at hg
    rw [hs6.2.2.2.2.2 g hne_rsp, hs5.2.2.2.2.2 g hne_rsi, hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1.2.2.2.2.2 g hne_rsp]
  have hfGmb_slot_eq : ∀ (aOff : Nat), aOff ≤ 56 →
      (∀ j < 8, ¬Within gmbArgs.out 8 ((e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff) + BitVec.ofNat 64 j)) →
      fGmb.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff) = s4.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff) := by
    intro aOff haOff hdisjOut
    apply readSize_q_eq_of_bytes; intro j hj
    rw [hfGmb_unch _ (hdisjOut j hj) (fun hs => by
          unfold stack stackLow at hs; simp only [gmbEnv, hrsp_s6] at hs
          have hw : Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff).toNat 8
              ((e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff) + BitVec.ofNat 64 j) := by
            have := within_of_add (val_sub_fits8 _ aOff hrsp_ge hrsp_le (by omega)) hj
            rwa [addr_sub_toNat] at this
          exact val_disj_sub_gmb_stack _ aOff hrsp_ge hrsp_le haOff _ hw hs)]
    rw [hmem_s6]; exact writeN_sub_outside_eq _ _ _ 64 hrsp_ge hrsp_le (by omega) _
          (val_disj_slot_64_j _ aOff hrsp_ge hrsp_le haOff j hj)
  have hfGmb_slot0 : fGmb.mem.readSize .q (e.cpu.regs.get .rsp - 56#64) = addr a.validator := by
    rw [hfGmb_slot_eq 56 (by omega) (val_disj_sub_self_j _ 32 56 hrsp_ge hrsp_le (by omega) (by omega)),
        hmem_s4, readN_writeN_sub_outside_eq _ _ _ 40 hrsp_ge hrsp_le (by omega) _
          (val_disj_sub_self_j _ 40 56 hrsp_ge hrsp_le (by omega) (by omega)),
        hmem_s3, readN_writeN_sub_outside_eq _ _ _ 48 hrsp_ge hrsp_le (by omega) _
          (val_disj_sub_self_j _ 48 56 hrsp_ge hrsp_le (by omega) (by omega)),
        hmem_s2]
    exact readSize_q_write8_sub _ _ _ 56 hrsp_ge hrsp_le (by omega)
  have hfGmb_slot8 : fGmb.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = addr a.balance := by
    rw [hfGmb_slot_eq 48 (by omega) (val_disj_sub_self_j _ 32 48 hrsp_ge hrsp_le (by omega) (by omega)),
        hmem_s4, readN_writeN_sub_outside_eq _ _ _ 40 hrsp_ge hrsp_le (by omega) _
          (val_disj_sub_self_j _ 40 48 hrsp_ge hrsp_le (by omega) (by omega)),
        hmem_s3]
    exact readSize_q_write8_sub _ _ _ 48 hrsp_ge hrsp_le (by omega)
  have hfGmb_slot16 : fGmb.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.out := by
    rw [hfGmb_slot_eq 40 (by omega) (val_disj_sub_self_j _ 32 40 hrsp_ge hrsp_le (by omega) (by omega)),
        hmem_s4]
    exact readSize_q_write8_sub _ _ _ 40 hrsp_ge hrsp_le (by omega)
  have hfGmb_slot24 : fGmb.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) =
      BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) := by
    have hm := readSize_q_u64At fGmb.mem fGmb.mem.read gmbArgs.out (fun _ => rfl) (val_sub_fits8 _ 32 hrsp_ge hrsp_le (by omega))
    rw [addr_sub_toNat] at hm
    apply BitVec.eq_of_toNat_eq
    rw [hm, hgmb_out_hold.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetMaxEffectiveBalance.maxEffectiveBalance_lt _ _ _)]
  have hfGmb_ret : ∀ j < 8, fGmb.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
      e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj
    rw [hfGmb_unch _ (val_disj_rsp_slot_j _ 32 hrsp_ge hrsp_le (by omega) (by omega) j hj) (fun hs => by
          unfold stack stackLow at hs; simp only [gmbEnv, hrsp_s6] at hs
          exact val_disj_sub_rsp_gmb_stack _ j hj hrsp_ge hrsp_le hs)]
    exact hs6_eq_outside _ fun k hk8 hk112 => val_disj_rsp_slot_j _ k hrsp_ge hrsp_le hk8 hk112 j hj
  have hfGmb_mem : ∀ p, ¬stack e p → fGmb.mem.read p = m p := by
    intro p hns
    rw [hfGmb_unch _ (fun hw => hns (by unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 32 hrsp_ge hrsp_le (by omega) hw))
          (fun hs => hns (by unfold stack stackLow at hs ⊢; simp only [gmbEnv, hrsp_s6] at hs; rw [hbound]; exact val_stack_gmb_in_120 _ p hrsp_ge hrsp_le hs)),
        hs6_mem_out p hns]
  let trPre :=
    [(e.cpu.rip, i_sub56), (s1.rip, i_st_rdi0), (s2.rip, i_st_rsi8),
     (s3.rip, i_st_rdx16), (s4.rip, i_lea_rsi24), (s5.rip, i_call disp1)]
  have hrunPre : Run e.fetch e.cpu trPre s6 :=
    .step hadm.live hf0 (hs1_eq ▸ .step hs1.1 hf1 (hs2_eq ▸ .step hs2.1 hf2
      (hs3_eq ▸ .step hs3.1 hf3 (hs4_eq ▸ .step hs4.1 hf4 (hs5_eq ▸ .step hs5.1 hf5 (hs6_eq ▸ .nil s6))))))
  have hobsPre : observe e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_lea_rsi24, i_call disp1] =
      [(e.cpu, i_sub56), (s1, i_st_rdi0), (s2, i_st_rsi8), (s3, i_st_rdx16), (s4, i_lea_rsi24), (s5, i_call disp1)] := by
    simp [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq]
  have hobs_pre_gmb : observe e.cpu ((trPre ++ trGmb).map Prod.snd) =
      observe e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_lea_rsi24, i_call disp1] ++
      observe s6 (trGmb.map Prod.snd) := by
    simp only [trPre, List.map_append, List.map_cons, List.map_nil]
    rw [observe_append]
    have hs6_st : List.foldl (fun acc x => X86.step x acc) e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_lea_rsi24, i_call disp1] = s6 := by
      simp [hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
    rw [hs6_st]
  have hm48_s6 : s6.mem.read (s6.regs.get .rdi + 48#64) = m (addr (a.validator + 48)) := by
    rw [hrdi_s6, addr_add_nat a.validator 48 (by have hv := he.2.2.1; unfold Fits at hv; omega)]
    exact hs6_mem_out _ fun hs => (hadm.stackApart _ hs).2.1 (Or.inl (val48_within a.validator he.2.2.1))
  have hPre_reads : dataBytes e false (observe e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_lea_rsi24, i_call disp1]) = [] := by
    unfold dataBytes; rw [hobsPre]; rfl
  have hPre_writes : dataBytes e true (observe e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_lea_rsi24, i_call disp1]) = [] := by
    unfold dataBytes
    have hflt : (accessList (observe e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_lea_rsi24, i_call disp1])).filter (·.write == true) =
        [⟨true, e.cpu.regs.get .rsp - 56#64, 8⟩, ⟨true, e.cpu.regs.get .rsp - 48#64, 8⟩,
         ⟨true, e.cpu.regs.get .rsp - 40#64, 8⟩, ⟨true, e.cpu.regs.get .rsp - 64#64, 8⟩] := by
      rw [hobsPre]
      simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
        hrsp_s1, hrsp_s2, hrsp_s3, hrsp_s5, BitVec.add_zero, val_sub56_add8, val_sub56_add16, val_sub56_sub8_eq]
    rw [hflt]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 56 (by omega),
        filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 48 (by omega),
        filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 40 (by omega),
        filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 64 (by omega)]; rfl
  have hGmb_reads : dataBytes e false (observe s6 (trGmb.map Prod.snd)) =
      ((⟨false, addr (a.validator + 48), 1⟩ : DataAccess).addresses).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    unfold dataBytes; rw [hreadsGmb, hrdi_s6, hrsp_s6]
    rw [addr_add_nat a.validator 48 (by have hv := he.2.2.1; unfold Fits at hv; omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le false 32 (by omega),
        filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le false 16 (by omega),
        filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le false 24 (by omega),
        filter_sub_stack_nil e hbound hrsp_ge hrsp_le 64 (by omega)]; simp
  have hGmb_writes : dataBytes e true (observe s6 (trGmb.map Prod.snd)) = [] := by
    unfold dataBytes; rw [hwritesGmb, hrsi_s6, hrsp_s6]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le true 24 (by omega),
        filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le true 32 (by omega),
        filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le true 16 (by omega),
        filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 32 (by omega)]; rfl
  have hGmb_calls_e : calls e (observe s6 (trGmb.map Prod.snd)) = ["lantern_has_compounding_withdrawal_credential"] := by
    have heq : calls e (observe s6 (trGmb.map Prod.snd)) = calls gmbEnv (observe s6 (trGmb.map Prod.snd)) := rfl
    rw [heq, hcallsGmb]
  have hPre_calls : calls e (observe e.cpu [i_sub56, i_st_rdi0, i_st_rsi8, i_st_rdx16, i_lea_rsi24, i_call disp1]) =
      ["lantern_get_max_effective_balance"] := by
    rw [hobsPre]; simp only [calls, List.filterMap_cons, List.filterMap_nil, callName]
    have ht : s5.rip + BitVec.ofNat 64 5 + disp1 = gmbBase := by rw [hpc_s5]; exact val_add_23_5_sub _ _
    change [e.calleeName (s5.rip + BitVec.ofNat 64 5 + disp1)] = _; rw [ht, hgmbName]
  refine ⟨gmbBase, execBase, gmbFetch, execFetch, gmbLoaded, execLoaded, fGmb, trPre, trGmb,
    hdisp1, hdisp2, hgmbName, hexecName, hExecFix0, hexecAuth, hexecDisjCode, hexecFetchDisj, hFetch1,
    run_append hrunPre hrunGmb_e, ?_, hclGmb, rfl, ?_, hfGmb_live, hfGmb_pc, hfGmb_rsp, hfGmb_df, hfGmb_saved,
    hfGmb_load, hfGmb_execLoad, hfGmb_slot0, hfGmb_slot8, hfGmb_slot16, hfGmb_slot24, hfGmb_ret, hfGmb_mem,
    ?_, ?_, ?_, ?_⟩
  · intro trRest h1 h2
    rw [List.append_assoc]
    simp only [trPre, List.cons_append, List.nil_append]
    rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl)]
    exact closes_call_append (by rfl) (by rfl) h1 h2
  · rw [hlenGmb, hm48_s6]
  · rw [hobs_pre_gmb, dataBytes_append, hPre_reads, hGmb_reads]; rfl
  · rw [hobs_pre_gmb, dataBytes_append, hPre_writes, hGmb_writes]; rfl
  · rw [hobs_pre_gmb, calls_append, hPre_calls, hGmb_calls_e]; rfl
  · intro x hx; rw [hobs_pre_gmb, List.mem_append] at hx
    rcases hx with hxPre | hxG
    · rw [hobsPre] at hxPre; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxPre
      rcases hxPre with rfl | rfl | rfl | rfl | rfl | rfl
      · have h := val_sub_diff_8 (e.cpu.regs.get .rsp) hrsp_le; rw [h]; decide
      · rw [hrsp_s1]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
      · rw [hrsp_s2]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
      · rw [hrsp_s3]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
      · rw [hrsp_s4]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
      · rw [hrsp_s5]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
    · rcases hrspGmb_obs x hxG with h | h | h <;> rw [h, hrsp_s6]
      · have h72 := val_sub_diff_72 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h72]; decide
      · have h96 := val_sub_diff_96 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h96]; decide
      · have h104 := val_sub_diff_104 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h104]; decide

private theorem eval_branch1_exec_call (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textSize = bytes1.size)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 120) (he : spec.entry m a)
    {gmbBase execBase : Val} {gmbFetch execFetch : Cpu → Option Instr}
    {execLoaded : Mem → Prop}
    {fGmb : Cpu}
    (hexecName : e.calleeName execBase = "lantern_has_execution_withdrawal_credential")
    (hExecFix0 : Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.fixEnv
        { base := execBase, textSize := execBytes.size, fetch := execFetch, loaded := execLoaded,
          valid := True, calleeName := e.calleeName, cpu := default, authority := e.authority,
          bound := 56, entryOffset := 0 })
    (hexecAuth : ∀ p, (p - execBase).toNat < execBytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p)
    (hexecFetchDisj : ∀ s ins, execFetch s = some ins → ¬code e s.rip ∧ (gmbFetch s = none ∨ gmbFetch s = some ins))
    (hFetch1 : e.fetch = combinedFetch1 (linkedBytes1 (gmbBase - (e.base + 28#64)) (execBase - (e.base + 42#64)))
        (instrAt1 (gmbBase - (e.base + 28#64)) (execBase - (e.base + 42#64))) e.base gmbFetch execFetch)
    (hfGmb_live : fGmb.ms = none)
    (hfGmb_pc : fGmb.rip = e.base + BitVec.ofNat 64 28)
    (hfGmb_rsp : fGmb.regs.get .rsp = e.cpu.regs.get .rsp - 56#64)
    (hfGmb_df : fGmb.flags.df = false)
    (hfGmb_saved : ∀ g ∈ sysvCalleeSaved, fGmb.regs.get g = e.cpu.regs.get g)
    (hfGmb_load : bytesLoaded (linkedBytes1 (gmbBase - (e.base + 28#64)) (execBase - (e.base + 42#64))) e.base fGmb.mem)
    (hfGmb_execLoad : execLoaded fGmb.mem)
    (hfGmb_slot0 : fGmb.mem.readSize .q (e.cpu.regs.get .rsp - 56#64) = addr a.validator)
    (hfGmb_slot8 : fGmb.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = addr a.balance)
    (hfGmb_slot16 : fGmb.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.out)
    (hfGmb_slot24 : fGmb.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) =
      BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator))
    (hfGmb_ret : ∀ j < 8, fGmb.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
      e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j))
    (hfGmb_mem : ∀ p, ¬stack e p → fGmb.mem.read p = m p) :
    ∃ (fExec : Cpu) (trMid trExec : List (Val × Instr)),
      Run e.fetch fGmb (trMid ++ trExec) fExec ∧
      (∀ trRest, closes 0 trExec = true → closes 0 trRest = true →
        closes 0 (trMid ++ (trExec ++ trRest)) = true) ∧
      closes 0 trExec = true ∧
      trMid.length = 3 ∧
      trExec.length = (if m (addr (a.validator + 48)) == 1#8 then 19 else 27) ∧
      fExec.ms = none ∧
      fExec.rip = e.base + BitVec.ofNat 64 42 ∧
      fExec.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 ∧
      fExec.flags.df = false ∧
      (∀ g ∈ sysvCalleeSaved, fExec.regs.get g = e.cpu.regs.get g) ∧
      bytesLoaded (linkedBytes1 (gmbBase - (e.base + 28#64)) (execBase - (e.base + 42#64))) e.base fExec.mem ∧
      fExec.mem.readSize .q (e.cpu.regs.get .rsp - 56#64) = addr a.validator ∧
      fExec.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = addr a.balance ∧
      fExec.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.out ∧
      fExec.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) =
        BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) ∧
      fExec.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) =
        (if HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ then 1#64 else 0#64) ∧
      fExec.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      (∀ p, ¬stack e p → fExec.mem.read p = m p) ∧
      dataBytes e false (observe fGmb ((trMid ++ trExec).map Prod.snd)) =
        ((if m (addr (a.validator + 48)) == 1#8 then
            [(⟨false, addr (a.validator + 48), 1⟩ : DataAccess)]
          else
            [(⟨false, addr (a.validator + 48), 1⟩ : DataAccess), (⟨false, addr (a.validator + 48), 1⟩ : DataAccess)]).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe fGmb ((trMid ++ trExec).map Prod.snd)) = [] ∧
      calls e (observe fGmb ((trMid ++ trExec).map Prod.snd)) =
        "lantern_has_execution_withdrawal_credential" ::
        (if m (addr (a.validator + 48)) == 1#8 then
          ["lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential"]) ∧
      (∀ x ∈ observe fGmb ((trMid ++ trExec).map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120) := by
  let disp1 := gmbBase - (e.base + 28#64)
  let disp2 := execBase - (e.base + 42#64)
  have hrsp_ge : 112 ≤ (e.cpu.regs.get .rsp).toNat := by have := hadm.stackFits; rw [hbound] at this; omega
  have hrsp_le : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8 := by have := hadm.stackFits; omega
  have hStackNoCode : ∀ p, stack e p → ¬code e p := fun p hs => (hadm.stackApart p hs).1
  have hSizeLt : (linkedBytes1 disp1 disp2).size < 2 ^ 64 := by rw [linkedBytes1_size]; omega
  have hFetchSub : ∀ s i, fetchAt (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base s = some i → e.fetch s = some i := by
    intro s i hf; rw [hFetch1]; unfold combinedFetch1; rw [hf]
  have hf6 : e.fetch fGmb = some i_ld_rdi0 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base fGmb 28 i_ld_rdi0 hfGmb_load hfGmb_pc rfl (by rw [linkedBytes1_size]; decide))
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i_ld_rdi0 fGmb := ⟨_, rfl⟩
  have hs7 := step_mov_load_mem fGmb .rdi .rsp 0#64 4 hfGmb_live
  have hs7_eq' : s7 = X86.step ⟨.mov .q (.reg .rdi false) (.mem { base := some .rsp, disp := 0#64 }), 4⟩ fGmb := hs7_eq
  rw [← hs7_eq'] at hs7
  have hrdi_s7 : s7.regs.get .rdi = addr a.validator := by
    rw [hs7.2.2.2.2.1, hfGmb_rsp, BitVec.add_zero]; exact hfGmb_slot0
  have hrsp_s7 : s7.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hs7.2.2.2.2.2 .rsp (by decide), hfGmb_rsp]
  have hpc_s7 : s7.rip = e.base + BitVec.ofNat 64 32 := by rw [hs7.2.2.1, hfGmb_pc]; exact val_add_tail _ _ _
  have hf7 : e.fetch s7 = some i_lea_rsi32 := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base s7 32 i_lea_rsi32 (by rw [hs7.2.1]; exact hfGmb_load) hpc_s7 rfl (by rw [linkedBytes1_size]; decide))
  obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step i_lea_rsi32 s7 := ⟨_, rfl⟩
  have hs8 := step_lea_rsp s7 .rsi 32#64 5 hs7.1
  rw [← hs8_eq] at hs8
  have hrsi_s8 : s8.regs.get .rsi = e.cpu.regs.get .rsp - 24#64 := by rw [hs8.2.2.2.2.1, hrsp_s7, val_sub56_add32]
  have hrdi_s8 : s8.regs.get .rdi = addr a.validator := by rw [hs8.2.2.2.2.2 .rdi (by decide), hrdi_s7]
  have hrsp_s8 : s8.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by rw [hs8.2.2.2.2.2 .rsp (by decide), hrsp_s7]
  have hpc_s8 : s8.rip = e.base + BitVec.ofNat 64 37 := by rw [hs8.2.2.1, hpc_s7]; exact val_add_tail _ _ _
  have hmem_s8 : s8.mem = fGmb.mem := hs8.2.1.trans hs7.2.1
  have hf8 : e.fetch s8 = some (i_call disp2) := hFetchSub _ _
    (fetchAt_of_loaded (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base s8 37 (i_call disp2)
      (by rw [hmem_s8]; exact hfGmb_load) hpc_s8 rfl (by rw [linkedBytes1_size]; dsimp only [i_call]; omega))
  let execEnv0 : Env :=
    { base := execBase, textSize := execBytes.size, fetch := execFetch, loaded := execLoaded,
      valid := True, calleeName := e.calleeName, cpu := default, authority := e.authority,
      bound := 56, entryOffset := 0 }
  have hexec_canon : canonical (s8.rip + 5#64 + disp2) = true := by
    rw [hpc_s8, val_add_37_5_sub]
    rcases hExecFix0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVar⟩
    have hld0 : execEnv0.loaded fGmb.mem := hfGmb_execLoad
    rcases hVar with ⟨_, _, _, _, _, _, hld⟩ | ⟨_, _, _, _, _, _, hld⟩ <;>
      · rw [hld] at hld0
        have hc := (hld0.1.2 ⟨0, by rw [execLinkedBytes_size]; decide⟩).1
        simpa using hc
  obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step (i_call disp2) s8 := ⟨_, rfl⟩
  have hs9 := step_call_rel s8 disp2 hs8.1 hexec_canon
  rw [← hs9_eq] at hs9
  have hmem_s9 : s9.mem = fGmb.mem.writeN (e.cpu.regs.get .rsp - 64#64) (e.base + 42#64) 8 := by
    rw [hs9.2.1, hmem_s8, hrsp_s8, val_sub56_sub8_eq, hpc_s8, val_add_tail]
  have hpc_s9 : s9.rip = execBase := by rw [hs9.2.2.1, hpc_s8]; exact val_add_37_5_sub _ _
  have hrsp_s9 : s9.regs.get .rsp = e.cpu.regs.get .rsp - 64#64 := by rw [hs9.2.2.2.2.1, hrsp_s8, val_sub56_sub8_eq]
  have hrdi_s9 : s9.regs.get .rdi = addr a.validator := by rw [hs9.2.2.2.2.2 .rdi (by decide), hrdi_s8]
  have hrsi_s9 : s9.regs.get .rsi = e.cpu.regs.get .rsp - 24#64 := by rw [hs9.2.2.2.2.2 .rsi (by decide), hrsi_s8]
  have hdf_s9 : s9.flags.df = false := by rw [hs9.2.2.2.1, hs8.2.2.2.1, hs7.2.2.2.1, hfGmb_df]
  have hload_s9 : bytesLoaded (linkedBytes1 disp1 disp2) e.base s9.mem := by
    rw [hmem_s9]; exact bytesLoaded_writeN_sub hText hSizeLt hrsp_ge hrsp_le (by omega) (by omega) hStackNoCode hbound rfl hfGmb_load
  have hs9_nw_agree : ∀ p, ¬e.authority.writable p → s9.mem.read p = fGmb.mem.read p := by
    intro p hnw; rw [hmem_s9]
    refine writeN_sub_outside_eq _ _ _ 64 hrsp_ge hrsp_le (by omega) _ ?_
    intro hw; apply hnw; apply (hadm.stackPerm _ ?_).2
    unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 64 hrsp_ge hrsp_le (by omega) hw
  have hs9_mem_out : ∀ p, ¬stack e p → s9.mem.read p = m p := by
    intro p hns; rw [hmem_s9]
    rw [writeN_sub_outside_eq _ _ _ 64 hrsp_ge hrsp_le (by omega) _
          (fun hw => hns (by unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 64 hrsp_ge hrsp_le (by omega) hw)),
        hfGmb_mem p hns]
  let execEnv : Env := { execEnv0 with cpu := s9, bound := 56 }
  let execArgs : Lantern.Reference.HasExecutionWithdrawalCredential.Args :=
    ⟨a.validator, (e.cpu.regs.get .rsp - 24#64).toNat⟩
  have hexecEntry : Lantern.Reference.HasExecutionWithdrawalCredential.spec.entry s9.mem.read execArgs := by
    refine ⟨he.2.1, he.2.2.1, val_sub_aligned8 _ 24 hrsp_ge hadm.aligned (by decide) (by omega),
            val_sub_fits8 _ 24 hrsp_ge hrsp_le (by omega), ?_⟩
    exact apart_of_disjoint execArgs.out 8 a.validator 128 (by decide) (by decide) (val_sub_fits8 _ 24 hrsp_ge hrsp_le (by omega)) he.2.2.1 fun p hw1 hw2 => by
      apply (hadm.stackApart _ ?_).2.1; left; exact hw2
      unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 24 hrsp_ge hrsp_le (by omega) hw1
  have hexecAuthCode : ∀ p, code execEnv p → execEnv.authority.readable p ∧ execEnv.authority.executable p ∧ ¬execEnv.authority.writable p := by
    intro p hc; apply hexecAuth; simpa [execEnv, execEnv0, code, execBytes_size] using hc
  have hexecLoad_s9 : execLoaded s9.mem :=
    exec_loaded_mono (eX := execEnv) hExecFix0 hexecAuthCode hfGmb_execLoad hs9_nw_agree
  have hExecFix : Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.fixEnv execEnv := hExecFix0
  have hexecAdm : Lantern.X86_64.lantern_has_execution_withdrawal_credential.machine.admissible execEnv s9.mem.read execArgs := by
    refine ⟨hExecFix, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := hexecLoad_s9
        live := hs9.1
        pc := by simpa [execEnv, execEnv0] using hpc_s9
        memory := fun _ => rfl
        argCount := by simp [Lantern.Reference.HasExecutionWithdrawalCredential.argsList]
        argFit := by
          intro x hx
          simp only [Lantern.Reference.HasExecutionWithdrawalCredential.argsList, execArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · have hv := he.2.2.1; unfold Fits at hv; omega
          · exact BitVec.isLt _
        argValues := by
          intro i hi
          rcases i with _ | i
          · simp [execEnv, execArgs, sysvArgRegs, Lantern.Reference.HasExecutionWithdrawalCredential.argsList, hrdi_s9]
          · rcases i with _ | i
            · change s9.regs.get .rsi = addr execArgs.out
              rw [hrsi_s9]; exact (addr_sub_toNat (e.cpu.regs.get .rsp) 24).symm
            · exfalso; simp [Lantern.Reference.HasExecutionWithdrawalCredential.argsList] at hi; omega
        direction := hdf_s9
        aligned := by simpa [execEnv, hrsp_s9] using val_sub64_aligned _ hrsp_ge hadm.aligned
        stackFits := by simpa [execEnv, hrsp_s9] using val_sub64_stackFits _ 56 hrsp_ge hrsp_le (by omega)
        returnCanonical := by
          have hret : s9.mem.readSize .q (s9.regs.get .rsp) = e.base + 42#64 := by
            rw [hrsp_s9, hmem_s9]; exact readSize_q_write8_sub _ _ _ 64 hrsp_ge hrsp_le (by omega)
          rw [hret]; exact (hfGmb_load.2 ⟨42, by rw [linkedBytes1_size]; omega⟩).1
        stackApart := by
          intro p hs
          unfold stack stackLow at hs
          simp only [execEnv, hrsp_s9] at hs
          have hst_e : stack e p := by
            unfold stack stackLow; rw [hbound]
            exact val_stack_exec_in_120 _ p hrsp_ge hrsp_le hs
          refine ⟨?_, ?_, ?_⟩
          · intro hc; exact (hexecAuthCode p hc).2.2 (hadm.stackPerm _ hst_e).2
          · exact fun hr => (hadm.stackApart _ hst_e).2.1 (Or.inl hr)
          · exact val_disj_stack_exec_within _ p hrsp_ge hrsp_le hs
        dataApart := by
          intro p hw hc
          have hst_e : stack e p := by
            unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 24 hrsp_ge hrsp_le (by omega) hw
          exact (hexecAuthCode p hc).2.2 (hadm.stackPerm _ hst_e).2
        codePerm := fun p hc => ⟨(hexecAuthCode p hc).1, (hexecAuthCode p hc).2.1⟩
        stackPerm := by
          intro p hs; apply hadm.stackPerm
          unfold stack stackLow at hs ⊢; simp only [execEnv, hrsp_s9] at hs; rw [hbound]
          exact val_stack_exec_in_120 _ p hrsp_ge hrsp_le hs
        readPerm := fun p hr => hadm.readPerm p (Or.inl hr)
        writePerm := by
          intro p hw; apply hadm.stackPerm
          unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 24 hrsp_ge hrsp_le (by omega) hw }
  obtain ⟨⟨fExec, rExec, trExec, hrunExec, hclExec, rfl⟩, hspecExec⟩ :=
    Lantern.X86_64.lantern_has_execution_withdrawal_credential.equal execEnv s9.mem.read execArgs hexecEntry hexecAdm
  have hexecExec := hspecExec fExec _ ⟨trExec, hrunExec, hclExec, rfl⟩
  have hexec_out_hold : HoldsU64 fExec.mem.read execArgs.out
      (if HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ then 1 else 0) := by
    have h := hexecExec.1.result.2
    rw [exec_readable_agree s9.mem.read m a.validator execArgs.out a.out he.2.2.1 (fun p hp => hs9_mem_out p fun hs => (hadm.stackApart _ hs).2.1 (Or.inl hp))] at h
    exact h
  have hrunExec_e : Run e.fetch s9 trExec fExec := by
    refine run_mono (fun s i hf => ?_) hrunExec
    rw [hFetch1]
    exact fetchAt_combinedFetch1_exec_agree (fun s ins hfx => by
      have hd := hexecFetchDisj s ins hfx
      refine ⟨fun hc => hd.1 ?_, hd.2⟩
      change ((s.rip - e.base).toNat < e.textSize)
      rw [hText, bytes1_size, ← linkedBytes1_size disp1 disp2]; exact hc) hf
  have hExecStackNoCode : ∀ p, Within (s9.regs.get .rsp - 48#64).toNat 56 p → ¬((p - execEnv.base).toNat < execBytes.size) := by
    intro p hw hc; apply (hexecAuthCode p (by simpa [execEnv, execEnv0, code, execBytes_size] using hc)).2.2
    apply (hadm.stackPerm _ ?_).2; unfold stack stackLow; rw [hbound]; rw [hrsp_s9] at hw
    have hw' : (p - (e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 56)).toNat < 56 := by unfold Within at hw; bv_omega
    exact val_stack_exec_in_120 _ p hrsp_ge hrsp_le hw'
  have hExecWriteStack : ∀ p, Within (s9.regs.get .rsp - 48#64).toNat 56 p → execEnv.authority.writable p := by
    intro p hw; change e.authority.writable p; apply (hadm.stackPerm _ ?_).2
    unfold stack stackLow; rw [hbound]; rw [hrsp_s9] at hw
    have hw' : (p - (e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 56)).toNat < 56 := by unfold Within at hw; bv_omega
    exact val_stack_exec_in_120 _ p hrsp_ge hrsp_le hw'
  have hExecDisjOutCode : ∀ k < 67, ¬Within execArgs.out 8 (execEnv.base + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hcode : code execEnv (execEnv.base + BitVec.ofNat 64 k) := by
      change ((execEnv.base + BitVec.ofNat 64 k) - execEnv.base).toNat < execEnv.textSize
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
    have hst : stack e (execEnv.base + BitVec.ofNat 64 k) := by
      unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ _ 24 hrsp_ge hrsp_le (by omega) hw
    exact (hexecAuthCode _ hcode).2.2 (hadm.stackPerm _ hst).2
  have hExecDisjOutC3 : ∀ c3Base : Val, (∀ p, (p - c3Base).toNat < c3Bytes.size → ¬execEnv.authority.writable p) →
      (∀ p, Within execArgs.out 8 p → execEnv.authority.writable p) →
      ∀ k < 14, ¬Within execArgs.out 8 (c3Base + BitVec.ofNat 64 k) := by
    intro c3Base hnw hwOut k hk hw
    exact hnw _ (offset_lt_of_lt hk (by rw [c3Bytes_size]; omega)) (hwOut _ hw)
  have hExecWriteOut : ∀ p, Within execArgs.out 8 p → execEnv.authority.writable p := by
    intro p hw; change e.authority.writable p; apply (hadm.stackPerm _ ?_).2
    unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ _ 24 hrsp_ge hrsp_le (by omega) hw
  have hExecDisjOutStack : ∀ p, Within (s9.regs.get .rsp - 48#64).toNat 56 p → ¬Within execArgs.out 8 p := by
    intro p hw; rw [hrsp_s9] at hw; exact val_disj_execStack_self _ hrsp_ge hrsp_le p hw
  have hExecDisjRdi48 : ¬Within (s9.regs.get .rsp - 48#64).toNat 56 (s9.regs.get .rdi + 48#64) := by
    intro hw; apply (hadm.stackApart (s9.regs.get .rdi + 48#64) ?_).2.1; left; rw [hrdi_s9, addr_add_nat a.validator 48 (by have hv := he.2.2.1; unfold Fits at hv; omega)]; exact val48_within a.validator he.2.2.1
    unfold stack stackLow; rw [hbound]; rw [hrsp_s9] at hw
    have hw' : (s9.regs.get .rdi + 48#64 - (e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 56)).toNat < 56 := by
      unfold Within at hw; bv_omega
    exact val_stack_exec_in_120 _ _ hrsp_ge hrsp_le hw'
  have hExecCanon : canonical (s9.mem.readSize .q (s9.regs.get .rsp)) = true := by
    have hret : s9.mem.readSize .q (s9.regs.get .rsp) = e.base + 42#64 := by
      rw [hrsp_s9, hmem_s9]; exact readSize_q_write8_sub _ _ _ 64 hrsp_ge hrsp_le (by omega)
    rw [hret]; exact (hfGmb_load.2 ⟨42, by rw [linkedBytes1_size]; omega⟩).1
  obtain ⟨hfExec_live, hlenExec, hreadsExec, hwritesExec, hcallsExec, hrspExec_obs⟩ :=
    exec_trace_info hExecFix hexecLoad_s9 hs9.1 (by simpa [execEnv, execEnv0] using hpc_s9)
      (by simpa [execArgs] using (hrsi_s9.trans (addr_sub_toNat _ 24).symm)) (val_sub_fits8 _ 24 hrsp_ge hrsp_le (by omega))
      (by rw [hrsp_s9]; exact val_sub64_exec_ge48 _ hrsp_ge hrsp_le) (by rw [hrsp_s9]; exact val_sub64_exec_le _ hrsp_ge hrsp_le)
      hExecStackNoCode hExecWriteStack hExecDisjOutCode hExecDisjOutC3 hExecWriteOut
      hExecDisjOutStack hExecDisjRdi48 hExecCanon hrunExec hclExec
  have hretExec := hexecExec.2
  have hfExec_unch : ∀ p, ¬Within execArgs.out 8 p → ¬stack execEnv p → fExec.mem.read p = s9.mem.read p :=
    fun p hnw hns => hexecExec.1.unchanged p hnw (fun h => False.elim h) hns
  have hfExec_load : bytesLoaded (linkedBytes1 disp1 disp2) e.base fExec.mem := by
    refine bytesLoaded_mono hload_s9 fun k => hfExec_unch _ ?_ ?_
    · intro hw
      have hst_e : stack e (e.base + BitVec.ofNat 64 k.val) := by
        unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ _ 24 hrsp_ge hrsp_le (by omega) hw
      exact hStackNoCode _ hst_e (by
        change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [linkedBytes1_size] at k; omega), hText]
        simpa [linkedBytes1_size, bytes1_size] using k.isLt)
    · intro hst
      have hst_e : stack e (e.base + BitVec.ofNat 64 k.val) := by
        unfold stack stackLow at hst ⊢; simp only [execEnv, hrsp_s9] at hst; rw [hbound]
        exact val_stack_exec_in_120 _ _ hrsp_ge hrsp_le hst
      exact hStackNoCode _ hst_e (by
        change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [linkedBytes1_size] at k; omega), hText]
        simpa [linkedBytes1_size, bytes1_size] using k.isLt)
  have hfExec_pc : fExec.rip = e.base + BitVec.ofNat 64 42 := by
    rw [hretExec.1, hrsp_s9, hmem_s9]; exact readSize_q_write8_sub _ _ _ 64 hrsp_ge hrsp_le (by omega)
  have hfExec_rsp : fExec.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by
    rw [hretExec.2.1, hrsp_s9]; exact val_sub64_add8_eq _
  have hfExec_df : fExec.flags.df = false := hretExec.2.2.2
  have hfExec_saved : ∀ g ∈ sysvCalleeSaved, fExec.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hretExec.2.2.1 g hg]
    have hne_rsp : g ≠ .rsp := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hne_rdi : g ≠ .rdi := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hne_rsi : g ≠ .rsi := by intro h; subst h; simp [sysvCalleeSaved] at hg
    rw [hs9.2.2.2.2.2 g hne_rsp, hs8.2.2.2.2.2 g hne_rsi, hs7.2.2.2.2.2 g hne_rdi, hfGmb_saved g hg]
  have hfExec_slot_eq : ∀ (aOff : Nat), aOff ≤ 56 →
      (∀ j < 8, ¬Within execArgs.out 8 ((e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff) + BitVec.ofNat 64 j)) →
      fExec.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff) = fGmb.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff) := by
    intro aOff haOff hdisjOut
    apply readSize_q_eq_of_bytes; intro j hj
    rw [hfExec_unch _ (hdisjOut j hj) (fun hs => by
          unfold stack stackLow at hs; simp only [execEnv, hrsp_s9] at hs
          have hw : Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff).toNat 8
              ((e.cpu.regs.get .rsp - BitVec.ofNat 64 aOff) + BitVec.ofNat 64 j) := by
            have := within_of_add (val_sub_fits8 _ aOff hrsp_ge hrsp_le (by omega)) hj
            rwa [addr_sub_toNat] at this
          exact val_disj_sub_exec_stack _ aOff hrsp_ge hrsp_le haOff _ hw hs)]
    rw [hmem_s9]; exact writeN_sub_outside_eq _ _ _ 64 hrsp_ge hrsp_le (by omega) _
          (val_disj_slot_64_j _ aOff hrsp_ge hrsp_le haOff j hj)
  have hfExec_slot0 : fExec.mem.readSize .q (e.cpu.regs.get .rsp - 56#64) = addr a.validator := by
    rw [hfExec_slot_eq 56 (by omega) (val_disj_sub_self_j _ 24 56 hrsp_ge hrsp_le (by omega) (by omega))]; exact hfGmb_slot0
  have hfExec_slot8 : fExec.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = addr a.balance := by
    rw [hfExec_slot_eq 48 (by omega) (val_disj_sub_self_j _ 24 48 hrsp_ge hrsp_le (by omega) (by omega))]; exact hfGmb_slot8
  have hfExec_slot16 : fExec.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.out := by
    rw [hfExec_slot_eq 40 (by omega) (val_disj_sub_self_j _ 24 40 hrsp_ge hrsp_le (by omega) (by omega))]; exact hfGmb_slot16
  have hfExec_slot24 : fExec.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) =
      BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) := by
    rw [hfExec_slot_eq 32 (by omega) (val_disj_sub_self_j _ 24 32 hrsp_ge hrsp_le (by omega) (by omega))]; exact hfGmb_slot24
  have hfExec_slot32 : fExec.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) =
      if HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ then 1#64 else 0#64 := by
    have h1 := hexec_out_hold.2
    have hread : fExec.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) =
        BitVec.ofNat 64 (if HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ then 1 else 0) := by
      have hm := readSize_q_u64At fExec.mem fExec.mem.read execArgs.out (fun _ => rfl) (val_sub_fits8 _ 24 hrsp_ge hrsp_le (by omega))
      rw [addr_sub_toNat] at hm
      apply BitVec.eq_of_toNat_eq
      rw [hm, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> decide)]
    rw [hread]
    cases HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ <;> rfl
  have hfExec_ret : fExec.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    apply readSize_q_eq_of_bytes; intro j hj
    rw [hfExec_unch _ (val_disj_rsp_slot_j _ 24 hrsp_ge hrsp_le (by omega) (by omega) j hj) (fun hs => by
          unfold stack stackLow at hs; simp only [execEnv, hrsp_s9] at hs
          exact val_disj_sub_rsp_exec_stack _ j hj hrsp_ge hrsp_le hs)]
    rw [hmem_s9, writeN_sub_outside_eq _ _ _ 64 hrsp_ge hrsp_le (by omega) _
          (val_disj_rsp_slot_j _ 64 hrsp_ge hrsp_le (by omega) (by omega) j hj)]
    exact hfGmb_ret j hj
  have hfExec_mem : ∀ p, ¬stack e p → fExec.mem.read p = m p := by
    intro p hns
    rw [hfExec_unch _ (fun hw => hns (by unfold stack stackLow; rw [hbound]; exact val_stack_120_of_sub _ p 24 hrsp_ge hrsp_le (by omega) hw))
          (fun hs => hns (by unfold stack stackLow at hs ⊢; simp only [execEnv, hrsp_s9] at hs; rw [hbound]; exact val_stack_exec_in_120 _ p hrsp_ge hrsp_le hs)),
        hs9_mem_out p hns]
  let trMid := [(fGmb.rip, i_ld_rdi0), (s7.rip, i_lea_rsi32), (s8.rip, i_call disp2)]
  have hrunMid : Run e.fetch fGmb trMid s9 :=
    .step hfGmb_live hf6 (hs7_eq ▸ .step hs7.1 hf7 (hs8_eq ▸ .step hs8.1 hf8 (hs9_eq ▸ .nil s9)))
  have hm48_s9 : s9.mem.read (s9.regs.get .rdi + 48#64) = m (addr (a.validator + 48)) := by
    rw [hrdi_s9, addr_add_nat a.validator 48 (by have hv := he.2.2.1; unfold Fits at hv; omega)]
    exact hs9_mem_out _ fun hs => (hadm.stackApart _ hs).2.1 (Or.inl (val48_within a.validator he.2.2.1))
  have hobsMid : observe fGmb [i_ld_rdi0, i_lea_rsi32, i_call disp2] =
      [(fGmb, i_ld_rdi0), (s7, i_lea_rsi32), (s8, i_call disp2)] := by
    simp [observe, hs7_eq, hs8_eq]
  have hobs_mid_exec : observe fGmb ((trMid ++ trExec).map Prod.snd) =
      observe fGmb [i_ld_rdi0, i_lea_rsi32, i_call disp2] ++ observe s9 (trExec.map Prod.snd) := by
    simp only [trMid, List.map_append, List.map_cons, List.map_nil]
    rw [observe_append]
    have hs9_st : List.foldl (fun acc x => X86.step x acc) fGmb [i_ld_rdi0, i_lea_rsi32, i_call disp2] = s9 := by
      simp [hs7_eq, hs8_eq, hs9_eq]
    rw [hs9_st]
  have hMid_reads : dataBytes e false (observe fGmb [i_ld_rdi0, i_lea_rsi32, i_call disp2]) = [] := by
    unfold dataBytes
    have hflt : (accessList (observe fGmb [i_ld_rdi0, i_lea_rsi32, i_call disp2])).filter (·.write == false) =
        [⟨false, e.cpu.regs.get .rsp - 56#64, 8⟩] := by
      rw [hobsMid]; simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hfGmb_rsp, BitVec.add_zero]
    rw [hflt]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact filter_sub_stack_nil e hbound hrsp_ge hrsp_le 56 (by omega)
  have hMid_writes : dataBytes e true (observe fGmb [i_ld_rdi0, i_lea_rsi32, i_call disp2]) = [] := by
    unfold dataBytes
    have hflt : (accessList (observe fGmb [i_ld_rdi0, i_lea_rsi32, i_call disp2])).filter (·.write == true) =
        [⟨true, e.cpu.regs.get .rsp - 64#64, 8⟩] := by
      rw [hobsMid]; simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrsp_s8, val_sub56_sub8_eq]
    rw [hflt]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 64 (by omega)
  have hExec_reads : dataBytes e false (observe s9 (trExec.map Prod.snd)) =
      ((if m (addr (a.validator + 48)) == 1#8 then
          [(⟨false, addr (a.validator + 48), 1⟩ : DataAccess)]
        else
          [(⟨false, addr (a.validator + 48), 1⟩ : DataAccess), (⟨false, addr (a.validator + 48), 1⟩ : DataAccess)]).flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    unfold dataBytes; rw [hreadsExec, hm48_s9, hrdi_s9, hrsp_s9]
    rw [addr_add_nat a.validator 48 (by have hv := he.2.2.1; unfold Fits at hv; omega)]
    cases (m (addr (a.validator + 48)) == 1#8)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
      rw [filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le false 48 (by omega),
          filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le false 24 (by omega),
          filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le false 40 (by omega),
          filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le false 32 (by omega),
          filter_sub_stack_nil e hbound hrsp_ge hrsp_le 64 (by omega)]; simp
    · simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
      rw [filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le false 48 (by omega),
          filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le false 24 (by omega),
          filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le false 32 (by omega),
          filter_sub_stack_nil e hbound hrsp_ge hrsp_le 64 (by omega)]; simp
  have hExec_writes : dataBytes e true (observe s9 (trExec.map Prod.snd)) = [] := by
    unfold dataBytes; rw [hwritesExec, hm48_s9, hrsi_s9, hrsp_s9]
    cases (m (addr (a.validator + 48)) == 1#8)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
      rw [filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le true 40 (by omega),
          filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le true 32 (by omega),
          filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le true 48 (by omega),
          filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le true 24 (by omega),
          filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 24 (by omega)]; rfl
    · simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
      rw [filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le true 40 (by omega),
          filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le true 32 (by omega),
          filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le true 48 (by omega),
          filter_sub64_sub_stack_nil e hbound hrsp_ge hrsp_le true 24 (by omega),
          filter_sub_stack_write_nil e hbound hrsp_ge hrsp_le 24 (by omega)]; rfl
  have hMid_calls : calls e (observe fGmb [i_ld_rdi0, i_lea_rsi32, i_call disp2]) =
      ["lantern_has_execution_withdrawal_credential"] := by
    rw [hobsMid]; simp only [calls, List.filterMap_cons, List.filterMap_nil, callName]
    have ht : s8.rip + BitVec.ofNat 64 5 + disp2 = execBase := by rw [hpc_s8]; exact val_add_37_5_sub _ _
    change [e.calleeName (s8.rip + BitVec.ofNat 64 5 + disp2)] = _; rw [ht, hexecName]
  have hExec_calls_e : calls e (observe s9 (trExec.map Prod.snd)) =
      if m (addr (a.validator + 48)) == 1#8 then
        ["lantern_has_eth1_withdrawal_credential"]
      else
        ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential"] := by
    have heq : calls e (observe s9 (trExec.map Prod.snd)) = calls execEnv (observe s9 (trExec.map Prod.snd)) := rfl
    rw [heq, hcallsExec, hm48_s9]
  refine ⟨fExec, trMid, trExec, run_append hrunMid hrunExec_e, ?_, hclExec, rfl, by rw [hlenExec, hm48_s9],
    hfExec_live, hfExec_pc, hfExec_rsp, hfExec_df, hfExec_saved, hfExec_load,
    hfExec_slot0, hfExec_slot8, hfExec_slot16, hfExec_slot24, hfExec_slot32, hfExec_ret, hfExec_mem,
    ?_, ?_, ?_, ?_⟩
  · intro trRest h1 h2
    simp only [trMid, List.cons_append, List.nil_append]
    rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl)]
    exact closes_call_append (by rfl) (by rfl) h1 h2
  · rw [hobs_mid_exec, dataBytes_append, hMid_reads, hExec_reads]; rfl
  · rw [hobs_mid_exec, dataBytes_append, hMid_writes, hExec_writes]; rfl
  · rw [hobs_mid_exec, calls_append, hMid_calls, hExec_calls_e]; rfl
  · intro x hx; rw [hobs_mid_exec, List.mem_append] at hx
    rcases hx with hxMid | hxEx
    · rw [hobsMid] at hxMid; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxMid
      rcases hxMid with rfl | rfl | rfl
      · rw [hfGmb_rsp]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
      · rw [hrsp_s7]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
      · rw [hrsp_s8]; have h := val_sub_diff_64 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h]; decide
    · rcases hrspExec_obs x hxEx with h | h | h <;> rw [h, hrsp_s9]
      · have h72 := val_sub_diff_72 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h72]; decide
      · have h112 := val_sub_diff_112 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h112]; decide
      · have h120 := val_sub_diff_120 (e.cpu.regs.get .rsp) hrsp_ge hrsp_le; rw [h120]; decide

private theorem eval_branch1_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi1 : HasImage1 e) (hfk : 5 ≤ a.fork.number)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 120) (hoff : e.entryOffset = 0) (he : spec.entry m a) :
    ∃ f tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧
      tr.length = 23 + (if m (addr (a.validator + 48)) == 2#8 then 21 else 20) +
        (if m (addr (a.validator + 48)) == 1#8 then 19 else 27) ∧
      Returned e f ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      HoldsU64 f.mem.read a.out (if isPartiallyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬stack e p → ¬Within a.out 8 p → f.mem.read p = m p) ∧
      dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
        (((if m (addr (a.validator + 48)) == 1#8 then
            [(⟨false, addr (a.validator + 48), 1⟩ : DataAccess), (⟨false, addr (a.validator + 48), 1⟩ : DataAccess)]
          else
            [(⟨false, addr (a.validator + 48), 1⟩ : DataAccess), (⟨false, addr (a.validator + 48), 1⟩ : DataAccess), (⟨false, addr (a.validator + 48), 1⟩ : DataAccess)]) ++
          ([(⟨false, addr (a.validator + 80), 8⟩ : DataAccess), (⟨false, addr a.balance, 8⟩ : DataAccess)] : List DataAccess)).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu (tr.map Prod.snd)) =
        ((⟨true, addr a.out, 8⟩ : DataAccess).addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      calls e (observe e.cpu (tr.map Prod.snd)) =
        ["lantern_get_max_effective_balance",
         "lantern_has_compounding_withdrawal_credential",
         "lantern_has_execution_withdrawal_credential"] ++
        (if m (addr (a.validator + 48)) == 1#8 then
          ["lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential"]) ∧
      stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 120 := by
  have hText : e.textSize = bytes1.size := by rcases hi1 with ⟨h, _⟩; exact h
  have hrsp_ge : 112 ≤ (e.cpu.regs.get .rsp).toNat := by have := hadm.stackFits; rw [hbound] at this; omega
  have hrsp_le : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8 := by have := hadm.stackFits; omega
  obtain ⟨gmbBase, execBase, gmbFetch, execFetch, _, execLoaded, fGmb, trPre, trGmb,
    _, _, _, hexecName, hExecFix0, hexecAuth, _, hexecFetchDisj, hFetch1,
    hrun12, hclWrap12, hclGmb, hlenPre, hlenGmb, hfGmb_live, hfGmb_pc, hfGmb_rsp, hfGmb_df, hfGmb_saved,
    hfGmb_load, hfGmb_execLoad, hfGmb_slot0, hfGmb_slot8, hfGmb_slot16, hfGmb_slot24, hfGmb_ret, hfGmb_mem,
    hReads12, hWrites12, hCalls12, hRsp12⟩ := eval_branch1_gmb e m a hi1 hadm hbound hoff he
  obtain ⟨fExec, trMid, trExec, hrun34, hclWrap34, hclExec, hlenMid, hlenExec,
    hfExec_live, hfExec_pc, hfExec_rsp, hfExec_df, hfExec_saved, hfExec_load,
    hfExec_slot0, hfExec_slot8, hfExec_slot16, hfExec_slot24, hfExec_slot32, hfExec_ret, hfExec_mem,
    hReads34, hWrites34, hCalls34, hRsp34⟩ :=
    eval_branch1_exec_call e m a hText hadm hbound he hexecName hExecFix0 hexecAuth hexecFetchDisj hFetch1
      hfGmb_live hfGmb_pc hfGmb_rsp hfGmb_df hfGmb_saved hfGmb_load hfGmb_execLoad
      hfGmb_slot0 hfGmb_slot8 hfGmb_slot16 hfGmb_slot24 hfGmb_ret hfGmb_mem
  let disp1 := gmbBase - (e.base + 28#64)
  let disp2 := execBase - (e.base + 42#64)
  have hFetchSub : ∀ s i, fetchAt (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) e.base s = some i → e.fetch s = some i := by
    intro s i hf; rw [hFetch1]; unfold combinedFetch1; rw [hf]
  obtain ⟨f, trT, hrunT, hclT, hlenT, hRetT, hOkT, hOutT, hUnchT, hReadsT, hWritesT, hCallsT, hRspT⟩ :=
    eval_tail e m a (linkedBytes1 disp1 disp2) (instrAt1 disp1 disp2) 42
      (HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩)
      (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator)
      (GetMaxEffectiveBalance.maxEffectiveBalance_lt _ _ _)
      (by rw [hText, bytes1_size, linkedBytes1_size]) (by rw [linkedBytes1_size]) (by rw [linkedBytes1_size]; decide)
      hFetchSub rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      he hadm hbound fExec hfExec_live hfExec_pc hfExec_rsp hfExec_df hfExec_saved hfExec_load
      hfExec_slot0 hfExec_slot8 hfExec_slot16 hfExec_slot24 hfExec_slot32 hfExec_ret hfExec_mem
  let tr := ((trPre ++ trGmb) ++ (trMid ++ trExec)) ++ trT
  have hrun : Run e.fetch e.cpu tr f := run_append (run_append hrun12 hrun34) hrunT
  have hcl : closes 0 tr = true := by
    have hcl34 : closes 0 ((trMid ++ trExec) ++ trT) = true := by
      simpa [List.append_assoc] using hclWrap34 trT hclExec hclT
    simpa [tr, List.append_assoc] using hclWrap12 ((trMid ++ trExec) ++ trT) hclGmb hcl34
  have hlen : tr.length =
      23 + (if m (addr (a.validator + 48)) == 2#8 then 21 else 20) +
        (if m (addr (a.validator + 48)) == 1#8 then 19 else 27) := by
    simp only [tr, List.length_append, hlenPre, hlenGmb, hlenMid, hlenExec, hlenT]; omega
  have hobs_all : observe e.cpu (tr.map Prod.snd) =
      observe e.cpu ((trPre ++ trGmb).map Prod.snd) ++
      observe fGmb ((trMid ++ trExec).map Prod.snd) ++
      observe fExec (trT.map Prod.snd) := by
    simp only [tr, List.map_append]
    have h1 : List.foldl (fun acc x => X86.step x acc) e.cpu (trPre.map Prod.snd ++ trGmb.map Prod.snd) = fGmb := by
      rw [← List.map_append]; exact run_foldl_eq hrun12
    have h2 : List.foldl (fun acc x => X86.step x acc) e.cpu
        ((trPre.map Prod.snd ++ trGmb.map Prod.snd) ++ (trMid.map Prod.snd ++ trExec.map Prod.snd)) = fExec := by
      rw [List.foldl_append, h1, ← List.map_append]; exact run_foldl_eq hrun34
    rw [observe_append, h2, observe_append, h1]
  have hresEq :
      (HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ &&
        decide (u64At m (a.validator + 80) = GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) &&
        decide (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator < u64At m a.balance)) =
      isPartiallyWithdrawableBool m a := by
    rw [isPartiallyWithdrawableBool_eq, credFlag, maxEffVal]; simp [hfk]
  have hTail_reads : dataBytes e false (observe fExec (trT.map Prod.snd)) =
      ([(⟨false, addr (a.validator + 80), 8⟩ : DataAccess), ⟨false, addr a.balance, 8⟩].flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    unfold dataBytes; rw [hReadsT]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [filter_sub_stack_nil e hbound hrsp_ge hrsp_le 56 (by omega),
        filter_sub_stack_nil e hbound hrsp_ge hrsp_le 48 (by omega),
        filter_sub_stack_nil e hbound hrsp_ge hrsp_le 24 (by omega),
        filter_sub_stack_nil e hbound hrsp_ge hrsp_le 32 (by omega),
        filter_sub_stack_nil e hbound hrsp_ge hrsp_le 40 (by omega),
        filter_rsp_stack_nil e hbound hrsp_ge hrsp_le]
    simp
  have hTail_writes : dataBytes e true (observe fExec (trT.map Prod.snd)) =
      ((⟨true, addr a.out, 8⟩ : DataAccess).addresses).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    unfold dataBytes; rw [hWritesT]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hreads : dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
      (((if m (addr (a.validator + 48)) == 1#8 then
          [(⟨false, addr (a.validator + 48), 1⟩ : DataAccess), (⟨false, addr (a.validator + 48), 1⟩ : DataAccess)]
        else
          [(⟨false, addr (a.validator + 48), 1⟩ : DataAccess), (⟨false, addr (a.validator + 48), 1⟩ : DataAccess), (⟨false, addr (a.validator + 48), 1⟩ : DataAccess)]) ++
        ([(⟨false, addr (a.validator + 80), 8⟩ : DataAccess), (⟨false, addr a.balance, 8⟩ : DataAccess)] : List DataAccess)).flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs_all, dataBytes_append, dataBytes_append, hReads12, hReads34, hTail_reads]
    cases (m (addr (a.validator + 48)) == 1#8)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.filter_append, List.append_assoc]
    · simp only [↓reduceIte, List.cons_append, List.nil_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.filter_append, List.append_assoc]
  have hwrites : dataBytes e true (observe e.cpu (tr.map Prod.snd)) =
      ((⟨true, addr a.out, 8⟩ : DataAccess).addresses).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs_all, dataBytes_append, dataBytes_append, hWrites12, hWrites34, hTail_writes]; simp
  have hcalls : calls e (observe e.cpu (tr.map Prod.snd)) =
      ["lantern_get_max_effective_balance",
       "lantern_has_compounding_withdrawal_credential",
       "lantern_has_execution_withdrawal_credential"] ++
      (if m (addr (a.validator + 48)) == 1#8 then
        ["lantern_has_eth1_withdrawal_credential"]
      else
        ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential"]) := by
    rw [hobs_all, calls_append, calls_append, hCalls12, hCalls34, hCallsT, List.append_nil]; rfl
  have hstack : stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 120 := by
    rw [hobs_all]; apply stackUse_le_of_all; intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx12 | hx34) | hxT
    · exact hRsp12 x hx12
    · exact hRsp34 x hx34
    · rcases hRspT x hxT with h | h <;> rw [h]
      · have h8 := val_sub_diff_8 _ hrsp_le; omega
      · have h64 := val_sub_diff_64 _ hrsp_ge hrsp_le; omega
  rw [hresEq] at hOutT
  exact ⟨f, tr, hrun, hcl, hlen, hRetT, hOkT, hOutT, hUnchT, hreads, hwrites, hcalls, hstack⟩

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hvm : VariantMatch e a.preset a.fork)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 120) (he : spec.entry m a) :
    ∃ f tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧
      tr.length = (if 5 ≤ a.fork.number then
        23 + (if m (addr (a.validator + 48)) == 2#8 then 21 else 20) +
          (if m (addr (a.validator + 48)) == 1#8 then 19 else 27)
        else 29) ∧
      Returned e f ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      HoldsU64 f.mem.read a.out (if isPartiallyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬stack e p → ¬Within a.out 8 p → f.mem.read p = m p) ∧
      dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
        (((if 5 ≤ a.fork.number then
            (if m (addr (a.validator + 48)) == 1#8 then
              [(⟨false, addr (a.validator + 48), 1⟩ : DataAccess), (⟨false, addr (a.validator + 48), 1⟩ : DataAccess)]
            else
              [(⟨false, addr (a.validator + 48), 1⟩ : DataAccess), (⟨false, addr (a.validator + 48), 1⟩ : DataAccess), (⟨false, addr (a.validator + 48), 1⟩ : DataAccess)])
          else [(⟨false, addr (a.validator + 48), 1⟩ : DataAccess)]) ++
          ([(⟨false, addr (a.validator + 80), 8⟩ : DataAccess), (⟨false, addr a.balance, 8⟩ : DataAccess)] : List DataAccess)).flatMap DataAccess.addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu (tr.map Prod.snd)) =
        ((⟨true, addr a.out, 8⟩ : DataAccess).addresses).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      calls e (observe e.cpu (tr.map Prod.snd)) =
        (if 5 ≤ a.fork.number then
          ["lantern_get_max_effective_balance",
           "lantern_has_compounding_withdrawal_credential",
           "lantern_has_execution_withdrawal_credential"] ++
          (if m (addr (a.validator + 48)) == 1#8 then
            ["lantern_has_eth1_withdrawal_credential"]
          else
            ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential"])
        else ["lantern_has_eth1_withdrawal_credential"]) ∧
      stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 120 := by
  rcases hvm with ⟨v, hv, _, hfk, hoff, _, hImg⟩
  have hIdx := variant_imageIdx_eq hv hfk
  by_cases h5 : 5 ≤ a.fork.number
  · have hne0 : v.imageIdx ≠ 0 := by intro h; exact (hIdx.mp h) h5
    simp only [hne0, ↓reduceIte] at hImg
    obtain ⟨f, tr, hrun, hcl, hlen, hret, hok, hout, hunch, hreads, hwrites, hcalls, hstack⟩ :=
      eval_branch1_exec e m a hImg h5 hadm hbound hoff he
    exact ⟨f, tr, hrun, hcl, by simpa [h5] using hlen, hret, hok, hout, hunch,
      by simpa [h5] using hreads, hwrites, by simpa [h5] using hcalls, hstack⟩
  · have heq0 : v.imageIdx = 0 := hIdx.mpr h5
    simp only [heq0, ↓reduceIte] at hImg
    obtain ⟨f, tr, hrun, hcl, hlen, hret, hok, hout, hunch, hreads, hwrites, hcalls, hstack⟩ :=
      eval_branch0 e m a hImg h5 hadm hbound hoff he
    exact ⟨f, tr, hrun, hcl, by simpa [h5] using hlen, hret, hok, hout, hunch,
      by simpa [h5] using hreads, hwrites, by simpa [h5] using hcalls, hstack⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hentry hadm
  rcases hadm with ⟨⟨_, hadm_base, hbound⟩, hvm⟩
  obtain ⟨f, trace, hrun, hcloses, hlen, hret, hOk, hOut, hUnch, hreads, hwrites, hcalls, hstack⟩ :=
    eval_fn e m a hvm hadm_base hbound hentry
  refine ⟨⟨f, project e f trace, trace, hrun, hcloses, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨trace', hrun', hcloses', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun' hcloses' hrun hcloses
  refine ⟨?_, hret⟩
  refine
    { result := ⟨hOk, hOut⟩
      writes := ?_
      reads := ?_
      unchanged := fun p hnw _ hnst => hUnch p hnst (by change ¬Within a.out 8 p at hnw; exact hnw)
      rollback := fun h => absurd hOk h
      noFailedEffects := fun _ => rfl
      calls := ?_
      stack := by change stackUse e (observe e.cpu (trace'.map Prod.snd)) ≤ 120; exact hstack
      steps := by
        simp only [project, stepBound, hlen]
        split
        · split <;> split <;> omega
        · omega
      effects := rfl }
  · intro p hp
    simp only [project, hwrites, List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
    exact Or.inl (within_of_add hentry.2.2.2.2.2.2.1 hk)
  · intro p hp
    simp only [project, hreads, List.mem_filter, List.mem_flatMap] at hp
    rcases hp with ⟨⟨d, hd, hp_addr⟩, _⟩
    have hv := hentry.2.2.1; have hb := hentry.2.2.2.2.1
    simp only [List.mem_append] at hd
    rcases hd with hd1 | hd2
    · have hd_eq : d = ⟨false, addr (a.validator + 48), 1⟩ := by
        split at hd1
        · split at hd1 <;> simp at hd1 <;> exact hd1
        · simp at hd1; exact hd1
      subst hd_eq
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
      rcases hp_addr with ⟨k, hk, rfl⟩
      have hk0 : k = 0 := by omega
      subst hk0; simp only [BitVec.add_zero]; exact Or.inl (Or.inl (val48_within a.validator hv))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd2
      rcases hd2 with rfl | rfl
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
        rcases hp_addr with ⟨k, hk, rfl⟩
        rw [← addr_add_nat a.validator 80 (by unfold Fits at hv; omega), BitVec.add_assoc, ← BitVec.ofNat_add]
        exact Or.inl (Or.inl (within_of_add hv (by omega)))
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
        rcases hp_addr with ⟨k, hk, rfl⟩
        exact Or.inl (Or.inr (within_of_add hb hk))
  · intro c hc
    simp only [project, hcalls] at hc
    split at hc
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | rfl | rfl) | hc2
      · decide
      · decide
      · decide
      · split at hc2 <;> simp at hc2 <;> rcases hc2 with rfl | rfl <;> decide
    · simp at hc; subst hc; decide

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub hmemPub hex1 hex2
  change Lantern.Proofs.X86_64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨⟨_, hadm1_base, hbound1⟩, hvm1⟩
  rcases hadm2 with ⟨⟨_, hadm2_base, hbound2⟩, hvm2⟩
  obtain ⟨f1', tr1, hrun1, hcl1, hlen1, _, _, _, _, hreads1, hwrites1, hcalls1, _⟩ :=
    eval_fn e₁ m₁ a hvm1 hadm1_base hbound1 he1
  obtain ⟨f2', tr2, hrun2, hcl2, hlen2, _, _, _, _, hreads2, hwrites2, hcalls2, _⟩ :=
    eval_fn e₂ m₂ a hvm2 hadm2_base hbound2 he2
  rcases hex1 with ⟨tr1', hrun1', hcl1', rfl⟩
  rcases hex2 with ⟨tr2', hrun2', hcl2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hrun2 hcl2
  rcases hpub with ⟨hbase, htext, _, hbd, _, hrsp, _, _⟩
  have hfilt_eq : ∀ (xs : List Lantern.Reference.Address),
      xs.filter (fun p => !decide (stack e₁ p) && !decide (code e₁ p)) =
      xs.filter (fun p => !decide (stack e₂ p) && !decide (code e₂ p)) := by
    intro xs; congr 1; funext p
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      rw [decide_eq_decide]; simp [stack, stackLow, hrsp, hbd]
    have hc : decide (code e₁ p) = decide (code e₂ p) := by
      rw [decide_eq_decide]; simp [code, hbase, htext]
    rw [hs, hc]
  have hm48 : m₁ (addr (a.validator + 48)) = m₂ (addr (a.validator + 48)) :=
    hmemPub _ (Or.inl (val48_within a.validator he1.2.2.1)) (fun h => by cases h)
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, hreads1, hreads2, hm48]; exact hfilt_eq _
  · simp only [project, hwrites1, hwrites2]; exact hfilt_eq _
  · simp only [project, hcalls1, hcalls2, hm48]
  · simp only [project, hlen1, hlen2, hm48]

section Witness

private def wBase : Val := 0x0000000000400000#64
private def wC1Base : Val := 0x0000000000401000#64
private def wDisp1 : Val := wC1Base - (wBase + 47#64)
private def wArgs : Args := ⟨.mainnet, .capella, 0x0000000000500000, 0x0000000000501000, 0x0000000000502000⟩
private def wRsp : Val := 0x00000000006000f8#64
private def wRet : Val := 0x0000000000403000#64
private def wMem : Mem :=
  let codeBytes : List (Val × BitVec 8) :=
    (mkCodeMem wBase (linkedBytes0 wDisp1)).bytes ++
    (mkCodeMem wC1Base c1Bytes).bytes
  ({ bytes := codeBytes } : Mem).writeN wRsp wRet 8

private def wM : Memory := wMem.read

private def wCpu : Cpu :=
  { regs := { rdi := addr wArgs.validator, rsi := addr wArgs.balance, rdx := addr wArgs.out, rsp := wRsp }
    rip := wBase
    mem := wMem }

private def wEnv : Contract.Env where
  base := wBase
  textSize := bytes0.size
  fetch := combinedFetch0 (linkedBytes0 wDisp1) (instrAt0 wDisp1) wBase wC1Base
  loaded := fun mem => bytesLoaded (linkedBytes0 wDisp1) wBase mem ∧ bytesLoaded c1Bytes wC1Base mem
  valid := True
  calleeName := fun p => if p == wC1Base then "lantern_has_eth1_withdrawal_credential" else ""
  cpu := wCpu
  authority :=
    { readable := fun _ => True
      writable := fun p => Within wArgs.out 8 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 120)).toNat < 120
      executable := fun p => (p - wBase).toNat < bytes0.size ∨ (p - wC1Base).toNat < c1Bytes.size }
  bound := 120
  entryOffset := 0

private theorem wLoaded :
    bytesLoaded (linkedBytes0 wDisp1) wBase wMem ∧ bytesLoaded c1Bytes wC1Base wMem := by
  refine ⟨⟨by decide, fun k => ⟨?_, ?_⟩⟩, ⟨by decide, fun k => ⟨?_, ?_⟩⟩⟩
  · have hDec : ∀ j : Fin (linkedBytes0 wDisp1).size, canonical (wBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin (linkedBytes0 wDisp1).size,
        wMem.read (wBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 ((linkedBytes0 wDisp1)[j.val]).toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin c1Bytes.size, canonical (wC1Base + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin c1Bytes.size,
        wMem.read (wC1Base + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (c1Bytes[j.val]).toNat := by decide
    exact hDec k

private theorem wHasImage0 : HasImage0 wEnv := by
  refine ⟨rfl, wC1Base, by decide, by decide, ?_, ?_, rfl, rfl⟩
  · intro p hp
    refine ⟨trivial, Or.inr hp, ?_⟩
    rw [c1Bytes_size] at hp
    change ¬(Within wArgs.out 8 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 120)).toNat < 120)
    unfold Within wArgs wC1Base wRsp at *; dsimp only at *
    intro hbad; rcases hbad with hw | hst <;> bv_omega
  · intro p hc
    unfold code wEnv wBase at hc; dsimp only at hc; rw [bytes0_size] at hc
    rw [c1Bytes_size]; unfold wC1Base at *; bv_omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wM, wArgs, ?_, ⟨⟨⟨none, .mainnet, some .capella, 0⟩, by decide, rfl, rfl, wHasImage0⟩, ?_, rfl⟩,
    ⟨⟨none, .mainnet, some .capella, 0⟩, by decide, rfl, rfl, rfl, rfl, wHasImage0⟩⟩
  · show entry wM wArgs
    unfold entry isSupportedFork Fits Apart wArgs
    decide
  · refine
      { valid := trivial
        loaded := wLoaded
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by intro x hx; simp [argsList, wArgs] at hx; rcases hx with rfl | rfl | rfl <;> decide
        argValues := by
          intro i hi
          rcases i with _ | i
          · rfl
          · rcases i with _ | i
            · rfl
            · rcases i with _ | i
              · rfl
              · exfalso; simp [argsList] at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by decide
        stackApart := by
          intro p hs
          unfold stack stackLow wEnv at hs; dsimp only at hs
          have hrsp : wCpu.regs.get .rsp = wRsp := rfl
          rw [hrsp] at hs; unfold wRsp at hs
          refine ⟨?_, ?_, ?_⟩
          · intro hc; unfold code wEnv wBase at hc; dsimp only at hc; rw [bytes0_size] at hc; bv_omega
          · intro hr; rcases hr with hr | hr <;> · unfold Within wArgs at hr; dsimp only at hr; bv_omega
          · intro hw; change Within wArgs.out 8 p at hw; unfold Within wArgs at hw; dsimp only at hw; bv_omega
        dataApart := by
          intro p hw hc
          change Within wArgs.out 8 p at hw; unfold Within wArgs at hw; unfold code wEnv wBase at hc; dsimp only at hw hc
          rw [bytes0_size] at hc; bv_omega
        codePerm := by intro p hc; exact ⟨trivial, Or.inl hc⟩
        stackPerm := by intro p hs; exact ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := by intro p hw; exact ⟨trivial, Or.inl hw⟩ }

end Witness

end Lantern.Proofs.X86_64.lantern_is_partially_withdrawable_validator

namespace Lantern.X86_64.lantern_is_partially_withdrawable_validator

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsPartiallyWithdrawableValidator.Args :=
  Lantern.Proofs.X86_64.lantern_is_partially_withdrawable_validator.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.IsPartiallyWithdrawableValidator.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_is_partially_withdrawable_validator.stepBound

abbrev equal :
    Lantern.Reference.IsPartiallyWithdrawableValidator.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_is_partially_withdrawable_validator.equal

abbrev publicTrace :
    Lantern.Reference.IsPartiallyWithdrawableValidator.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_is_partially_withdrawable_validator.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.IsPartiallyWithdrawableValidator.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_is_partially_withdrawable_validator.nonVacuity

end Lantern.X86_64.lantern_is_partially_withdrawable_validator
