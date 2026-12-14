import LanternReference.IsFullyWithdrawableValidator
import LanternModels.X86_64.lantern_is_fully_withdrawable_validatorImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_has_eth1_withdrawal_credential.Equal
import LanternProofs.X86_64.lantern_has_execution_withdrawal_credential.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_is_fully_withdrawable_validator` (`<fork>.o`, `capella..gloas` ×
`mainnet`/`minimal`, all 3 OSes `linux`/`windows`/`macos`).

Composes the pre-verified `Lantern.X86_64.lantern_has_eth1_withdrawal_credential`
(`capella..deneb`) and `Lantern.X86_64.lantern_has_execution_withdrawal_credential`
(`electra..gloas`) contracts across the `call rel32` site at `+0x1c`.
-/
namespace Lantern.Proofs.X86_64.lantern_is_fully_withdrawable_validator

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_fully_withdrawable_validator
open Lantern.Reference
open Lantern.Reference.IsFullyWithdrawableValidator
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IsFullyWithdrawableValidator.spec

def stepBound (m : Memory) (a : Args) : Nat :=
  if isElectraOrLater a.fork then
    if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 41 else 49
  else 28

private abbrev i0 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 56#64), 4⟩
private abbrev i4 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 0#64 }) (.reg .rdi false), 4⟩
private abbrev i8 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.reg .rsi false), 5⟩
private abbrev i13 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 16#64 }) (.reg .rdx false), 5⟩
private abbrev i18 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 24#64 }) (.reg .rcx false), 5⟩
private abbrev i23 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 32#64 }, 5⟩
private abbrev i28 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i33 : Instr := ⟨.mov .q (.reg .rdi false) (.mem { base := some .rsp, disp := 0#64 }), 4⟩
private abbrev i37 : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .rsp, disp := 32#64 }), 5⟩
private abbrev i42 : Instr := ⟨.mov .q (.reg .rdx false) (.mem { base := some .rsp, disp := 16#64 }), 5⟩
private abbrev i47 : Instr := ⟨.mov .q (.reg .rdx false) (.mem { base := some .rdx, disp := 0#64 }), 3⟩
private abbrev i50 : Instr := ⟨.bin .xor .d (.reg .rcx false) (.reg .rcx false), 2⟩
private abbrev i52 : Instr := ⟨.bin .cmp .q (.mem { base := some .rdi, disp := 0x78#64 }) (.reg .rdx false), 4⟩
private abbrev i56 : Instr := ⟨.cmov .a .q .rax (.reg .rcx), 4⟩
private abbrev i60 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private abbrev i65 : Instr := ⟨.bin .cmp .q (.mem { base := some .rsi }) (.imm 0#64), 4⟩
private abbrev i69 : Instr := ⟨.cmov .e .q .rax (.reg .rcx), 4⟩
private abbrev i73 : Instr := ⟨.mov .q (.reg .rcx false) (.mem { base := some .rsp, disp := 24#64 }), 5⟩
private abbrev i78 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax false), 3⟩
private abbrev i81 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i83 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 56#64), 4⟩
private abbrev i87 : Instr := ⟨.ret, 1⟩

def instrAt (disp : Val) : Nat → Option Instr
  | 0  => some i0
  | 4  => some i4
  | 8  => some i8
  | 13 => some i13
  | 18 => some i18
  | 23 => some i23
  | 28 => some (i28 disp)
  | 33 => some i33
  | 37 => some i37
  | 42 => some i42
  | 47 => some i47
  | 50 => some i50
  | 52 => some i52
  | 56 => some i56
  | 60 => some i60
  | 65 => some i65
  | 69 => some i69
  | 73 => some i73
  | 78 => some i78
  | 81 => some i81
  | 83 => some i83
  | 87 => some i87
  | _  => none

def linkedBytes (disp : Val) : ByteArray :=
  ByteArray.mk #[0x48, 0x83, 0xec, 0x38, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0x74, 0x24, 0x08,
    0x48, 0x89, 0x54, 0x24, 0x10, 0x48, 0x89, 0x4c, 0x24, 0x18, 0x48, 0x8d, 0x74, 0x24, 0x20,
    0xe8, UInt8.ofNat disp.toNat, UInt8.ofNat (disp.toNat >>> 8),
    UInt8.ofNat (disp.toNat >>> 16), UInt8.ofNat (disp.toNat >>> 24)] ++
  ByteArray.mk #[0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x44, 0x24, 0x20, 0x48, 0x8b, 0x54, 0x24, 0x10,
    0x48, 0x8b, 0x12, 0x31, 0xc9, 0x48, 0x39, 0x57, 0x78, 0x48, 0x0f, 0x47, 0xc1,
    0x48, 0x8b, 0x74, 0x24, 0x08, 0x48, 0x83, 0x3e, 0x00, 0x48, 0x0f, 0x44, 0xc1,
    0x48, 0x8b, 0x4c, 0x24, 0x18, 0x48, 0x89, 0x01, 0x31, 0xc0, 0x48, 0x83, 0xc4, 0x38, 0xc3]

abbrev c1Bytes := Lantern.Models.X86_64.lantern_has_eth1_withdrawal_credential.bytes0
abbrev c1InstrAt := Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.instrAt
abbrev cExecBytes := Lantern.Models.X86_64.lantern_has_execution_withdrawal_credential.bytes0
abbrev cExecLinkedBytes := Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.linkedBytes
abbrev cExecInstrAt := Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.instrAt
abbrev cExecCombinedFetch := Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.combinedFetch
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

def HasEth1Env (e : Contract.Env) : Prop :=
  e.entryOffset = 0 ∧
  e.valid = True ∧
  e.textSize = bytes0.size ∧
  ∃ c1Base : Val,
    let disp := c1Base - (e.base + 33#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential" ∧
    (∀ p, (p - c1Base).toNat < c1Bytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
    (∀ p, code e p → ¬((p - c1Base).toNat < c1Bytes.size)) ∧
    e.fetch = combinedFetch (linkedBytes disp) (instrAt disp) e.base
      (fetchAt c1Bytes c1InstrAt c1Base) ∧
    e.loaded = (fun mem =>
      bytesLoaded (linkedBytes disp) e.base mem ∧
      bytesLoaded c1Bytes c1Base mem)

def HasExecEnv (e : Contract.Env) : Prop :=
  e.entryOffset = 0 ∧
  e.valid = True ∧
  e.textSize = bytes1.size ∧
  ∃ cExecBase c1Base c2Base c3Base : Val,
    let disp := cExecBase - (e.base + 33#64)
    let disp1 := c1Base - (cExecBase + 23#64)
    let disp2 := c2Base - (cExecBase + 47#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    disp1 = (disp1.setWidth 32).signExtend 64 ∧
    disp2 = (disp2.setWidth 32).signExtend 64 ∧
    e.calleeName cExecBase = "lantern_has_execution_withdrawal_credential" ∧
    e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential" ∧
    e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential" ∧
    (∀ p, (p - cExecBase).toNat < cExecBytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
    (∀ p, (p - c1Base).toNat < c1Bytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
    (∀ p, (p - c3Base).toNat < c3Bytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
    (∀ p, code e p → ¬((p - cExecBase).toNat < cExecBytes.size)) ∧
    (∀ p, code e p → ¬((p - c1Base).toNat < c1Bytes.size)) ∧
    (∀ p, code e p → ¬((p - c3Base).toNat < c3Bytes.size)) ∧
    (∀ p, (p - cExecBase).toNat < cExecBytes.size → ¬((p - c1Base).toNat < c1Bytes.size)) ∧
    (∀ p, (p - cExecBase).toNat < cExecBytes.size → ¬((p - c3Base).toNat < c3Bytes.size)) ∧
    (∀ p, (p - c1Base).toNat < c1Bytes.size → ¬((p - c3Base).toNat < c3Bytes.size)) ∧
    ((c3Base = c2Base + 6#64 - 22#64 ∧
      (∀ p, (p - c2Base).toNat < c2Bytes0.size →
        e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
      (∀ p, code e p → ¬((p - c2Base).toNat < c2Bytes0.size)) ∧
      (∀ p, (p - cExecBase).toNat < cExecBytes.size → ¬((p - c2Base).toNat < c2Bytes0.size)) ∧
      (∀ p, (p - c1Base).toNat < c1Bytes.size → ¬((p - c2Base).toNat < c2Bytes0.size)) ∧
      (∀ p, (p - c2Base).toNat < c2Bytes0.size → ¬((p - c3Base).toNat < c3Bytes.size)) ∧
      e.fetch = combinedFetch (linkedBytes disp) (instrAt disp) e.base
        (cExecCombinedFetch (cExecLinkedBytes disp1 disp2) (cExecInstrAt disp1 disp2) cExecBase c1Base
          (c2CombinedFetch c2Bytes0 c2InstrAt0 c2Base c3Base)) ∧
      e.loaded = (fun mem =>
        bytesLoaded (linkedBytes disp) e.base mem ∧
        bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase mem ∧
        bytesLoaded c1Bytes c1Base mem ∧
        bytesLoaded c2Bytes0 c2Base mem ∧
        bytesLoaded c3Bytes c3Base mem)) ∨
     (let disp3 := c3Base - (c2Base + 9#64)
      disp3 = (disp3.setWidth 32).signExtend 64 ∧
      (∀ p, (p - c2Base).toNat < c2Bytes1.size →
        e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
      (∀ p, code e p → ¬((p - c2Base).toNat < c2Bytes1.size)) ∧
      (∀ p, (p - cExecBase).toNat < cExecBytes.size → ¬((p - c2Base).toNat < c2Bytes1.size)) ∧
      (∀ p, (p - c1Base).toNat < c1Bytes.size → ¬((p - c2Base).toNat < c2Bytes1.size)) ∧
      (∀ p, (p - c2Base).toNat < c2Bytes1.size → ¬((p - c3Base).toNat < c3Bytes.size)) ∧
      e.fetch = combinedFetch (linkedBytes disp) (instrAt disp) e.base
        (cExecCombinedFetch (cExecLinkedBytes disp1 disp2) (cExecInstrAt disp1 disp2) cExecBase c1Base
          (c2CombinedFetch (c2LinkedBytes1 disp3) (c2InstrAt1 disp3) c2Base c3Base)) ∧
      e.loaded = (fun mem =>
        bytesLoaded (linkedBytes disp) e.base mem ∧
        bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase mem ∧
        bytesLoaded c1Bytes c1Base mem ∧
        bytesLoaded (c2LinkedBytes1 disp3) c2Base mem ∧
        bytesLoaded c3Bytes c3Base mem)))

def HasForkEnv (e : Contract.Env) (fk : Fork) : Prop :=
  if isElectraOrLater fk then HasExecEnv e else HasEth1Env e

def fixEnv (e : Contract.Env) : Prop :=
  HasEth1Env e ∨ HasExecEnv e

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasForkEnv e a.fork }

private theorem bytes0_size : bytes0.size = 88 := rfl
private theorem bytes1_size : bytes1.size = 88 := rfl
private theorem linkedBytes_size (d : Val) : (linkedBytes d).size = 88 := by
  simp [linkedBytes, ByteArray.size]
private theorem c1Bytes_size : c1Bytes.size = 15 := rfl
private theorem cExecBytes_size : cExecBytes.size = 67 := rfl
private theorem cExecLinkedBytes_size (d1 d2 : Val) : (cExecLinkedBytes d1 d2).size = 67 := by
  simp [Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.linkedBytes, ByteArray.size]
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

private theorem instrAt_lt {d : Val} {n : Nat} {i : Instr} (h : instrAt d n = some i) :
    n < bytes0.size := by
  by_cases hlt : n < 88
  · rw [bytes0_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem c1InstrAt_lt {n : Nat} {i : Instr} (h : c1InstrAt n = some i) : n < c1Bytes.size := by
  by_cases hlt : n < 15
  · rw [c1Bytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [c1InstrAt, Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.instrAt] at h

private theorem cExecInstrAt_lt {d1 d2 : Val} {n : Nat} {i : Instr}
    (h : cExecInstrAt d1 d2 n = some i) : n < cExecBytes.size := by
  by_cases hlt : n < 67
  · rw [cExecBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [cExecInstrAt, Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.instrAt] at h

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

private theorem fetchAt_eth1_lift
    (base c1Base disp : Val)
    (hdisj : ∀ p, (p - base).toNat < bytes0.size → ¬((p - c1Base).toNat < c1Bytes.size))
    (s : Cpu) (i : Instr)
    (hf : fetchAt c1Bytes c1InstrAt c1Base s = some i) :
    combinedFetch (linkedBytes disp) (instrAt disp) base (fetchAt c1Bytes c1InstrAt c1Base) s = some i := by
  have hmemC : (s.rip - c1Base).toNat < c1Bytes.size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : c1InstrAt (s.rip - c1Base).toNat with
    | none => rw [hi] at hf; cases hf
    | some ins => exact c1InstrAt_lt hi
  have hncode : ¬((s.rip - base).toNat < (linkedBytes disp).size) := by
    rw [linkedBytes_size]; exact fun hc => hdisj s.rip hc hmemC
  have hcallerNone : fetchAt (linkedBytes disp) (instrAt disp) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt disp (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (by rw [linkedBytes_size, ← bytes0_size]; exact instrAt_lt hi) hncode
  simp [combinedFetch, hcallerNone, hf]

private theorem fetchAt_exec_lift
    (base cExecBase c1Base c2Base c3Base disp d1 d2 : Val)
    {c2Bytes : ByteArray} {c2InstrAt : Nat → Option Instr}
    (hc2Lt : ∀ n ins, c2InstrAt n = some ins → n < c2Bytes.size)
    (hdisj0E : ∀ p, (p - base).toNat < bytes1.size → ¬((p - cExecBase).toNat < cExecBytes.size))
    (hdisj01 : ∀ p, (p - base).toNat < bytes1.size → ¬((p - c1Base).toNat < c1Bytes.size))
    (hdisj02 : ∀ p, (p - base).toNat < bytes1.size → ¬((p - c2Base).toNat < c2Bytes.size))
    (hdisj03 : ∀ p, (p - base).toNat < bytes1.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (s : Cpu) (i : Instr)
    (hf : cExecCombinedFetch (cExecLinkedBytes d1 d2) (cExecInstrAt d1 d2) cExecBase c1Base
      (c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base) s = some i) :
    combinedFetch (linkedBytes disp) (instrAt disp) base
      (cExecCombinedFetch (cExecLinkedBytes d1 d2) (cExecInstrAt d1 d2) cExecBase c1Base
        (c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base)) s = some i := by
  have hloc : (s.rip - cExecBase).toNat < cExecBytes.size ∨
      (s.rip - c1Base).toNat < c1Bytes.size ∨
      (s.rip - c2Base).toNat < c2Bytes.size ∨
      (s.rip - c3Base).toNat < c3Bytes.size := by
    unfold cExecCombinedFetch Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.combinedFetch fetchAt at hf
    dsimp only at hf
    cases hiE : cExecInstrAt d1 d2 (s.rip - cExecBase).toNat with
    | some ins => exact Or.inl (cExecInstrAt_lt hiE)
    | none =>
      rw [hiE] at hf; dsimp only at hf
      cases hi1 : c1InstrAt (s.rip - c1Base).toNat with
      | some ins => exact Or.inr (Or.inl (c1InstrAt_lt hi1))
      | none =>
        change (match (match c1InstrAt (s.rip - c1Base).toNat with
          | some i => if (s.rip - c1Base).toNat + i.len ≤ c1Bytes.size ∧
              ((List.range i.len).all fun k => s.mem.read (s.rip + BitVec.ofNat 64 k) ==
                BitVec.ofNat 8 c1Bytes[(s.rip - c1Base).toNat + k]!.toNat) = true
            then some i else none | none => none) with
          | some i => some i
          | none => c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s) = some i at hf
        rw [hi1] at hf; dsimp only at hf
        unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch fetchAt at hf
        dsimp only at hf
        cases hi2 : c2InstrAt (s.rip - c2Base).toNat with
        | some ins => exact Or.inr (Or.inr (Or.inl (hc2Lt _ _ hi2)))
        | none =>
          rw [hi2] at hf; dsimp only at hf
          cases hi3 : Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt (s.rip - c3Base).toNat with
          | none => rw [hi3] at hf; cases hf
          | some ins => exact Or.inr (Or.inr (Or.inr (c3InstrAt_lt hi3)))
  have hncode : ¬((s.rip - base).toNat < (linkedBytes disp).size) := by
    rw [linkedBytes_size, ← bytes1_size]
    intro hc
    rcases hloc with hE | h1 | h2 | h3
    · exact hdisj0E s.rip hc hE
    · exact hdisj01 s.rip hc h1
    · exact hdisj02 s.rip hc h2
    · exact hdisj03 s.rip hc h3
  have hcallerNone : fetchAt (linkedBytes disp) (instrAt disp) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt disp (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (by rw [linkedBytes_size, ← bytes0_size]; exact instrAt_lt hi) hncode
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

private theorem step_sub_rsp (s : Cpu) (imm : Val) (len : Nat) (hlive : s.ms = none)
    (htr : Value.trunc .q imm = imm) :
    let s' := X86.step ⟨.bin .sub .q (.reg .rsp false) (.imm imm), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - imm ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .sub .q (.reg .rsp false) (.imm imm), len⟩ s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) imm s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp - imm))).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_add_rsp (s : Cpu) (imm : Val) (len : Nat) (hlive : s.ms = none)
    (htr : Value.trunc .q imm = imm) :
    let s' := X86.step ⟨.bin .add .q (.reg .rsp false) (.imm imm), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + imm ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg .rsp false) (.imm imm), len⟩ s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) imm s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + imm))).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_mov_store_rsp (s : Cpu) (disp : Val) (src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.reg src false), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp + disp) (s.regs.get src) 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.reg src false), len⟩ s =
      (s.writeMem .q (s.regs.get .rsp + disp) (s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_mov_store_reg0 (s : Cpu) (baseReg src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some baseReg }) (.reg src false), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get baseReg) (s.regs.get src) 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some baseReg }) (.reg src false), len⟩ s =
      (s.writeMem .q (s.regs.get baseReg) (s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_lea_rsi_rsp (s : Cpu) (disp : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.lea .q .rsi { base := some .rsp, disp := disp }, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = s.regs.get .rsp + disp ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.lea .q .rsi { base := some .rsp, disp := disp }, len⟩ s =
      (s.setReg .q .rsi (s.regs.get .rsp + disp)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_call_rel (s : Cpu) (disp : Val) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + disp) = true) :
    let s' := X86.step ⟨.call (.rel disp), 5⟩ s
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
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_mov_load_reg (s : Cpu) (dst baseReg : GPR) (disp : Val) (len : Nat)
    (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst false) (.mem { base := some baseReg, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get baseReg + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst false) (.mem { base := some baseReg, disp := disp }), len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get baseReg + disp))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem setReg_d_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .d r v).regs.get r = Value.trunc .d v := by
  cases r <;> rfl

private theorem setReg_d_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .d r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

private theorem step_xor_self_d (s : Cpu) (r : GPR) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r false) (.reg r false), 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = 0#64 ∧ (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .xor .d (.reg r false) (.reg r false), 2⟩ s =
      let res := Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d r res).setRip
        (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; simp [Value.trunc]
  · intro g hg; rw [Cpu.setRip_regs]; simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r g _ hg.symm

private theorem step_cmp_mem_reg_q (s : Cpu) (baseReg src : GPR) (disp : Val) (len : Nat)
    (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .cmp .q (.mem { base := some baseReg, disp := disp }) (.reg src false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.flags = Flags.sub .q (s.mem.readSize .q (s.regs.get baseReg + disp)) (s.regs.get src) s.flags ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.mem { base := some baseReg, disp := disp }) (.reg src false), len⟩ s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get baseReg + disp))
        (s.getReg .q src) s.flags)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, by simp [getReg_q], rfl⟩

private theorem step_cmp_mem_imm_q (s : Cpu) (baseReg : GPR) (imm : Val) (len : Nat)
    (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .cmp .q (.mem { base := some baseReg }) (.imm imm), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.flags = Flags.sub .q (s.mem.readSize .q (s.regs.get baseReg)) imm s.flags ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.mem { base := some baseReg }) (.imm imm), len⟩ s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get baseReg))
        (Value.trunc .q imm) s.flags)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, by simp, rfl⟩

private theorem step_cmov_q (s : Cpu) (cc : Cc) (dst src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.cmov cc .q dst (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = (if Cc.eval cc s.flags then s.regs.get src else s.regs.get dst) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.cmov cc .q dst (.reg src), len⟩ s =
      (s.setReg .q dst (if Cc.eval cc s.flags then s.regs.get src else s.regs.get dst)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem cc_a_sub_q (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Flags.subResult, Value.isZero,
    trunc_q, uval_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt,
    beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hle, hne⟩
    have hne' : a.toNat ≠ b.toNat := fun h => hne (by rw [BitVec.eq_of_toNat_eq h]; exact BitVec.sub_self b)
    omega
  · intro hlt
    refine ⟨by omega, ?_⟩
    intro h0
    have hto := congrArg BitVec.toNat h0
    rw [BitVec.toNat_sub] at hto
    change (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = 0 at hto
    omega

private theorem cc_e_sub_zero_q (a : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a 0#64 f) = decide (a.toNat = 0) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, trunc_q,
    BitVec.sub_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step ⟨.ret, 1⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) ∧
    s'.flags.df = s.flags.df := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.ret, 1⟩ s =
      ((s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip
        (s.mem.readSize .q (s.regs.get .rsp))) := by
    simp [X86.step, hstop, hcanon, Cpu.readMem, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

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
  simp [Flags.logic, Flags.fromResult, Value.isZero, getReg_q, BitVec.and_self]

private theorem step_jcc_ne_19 (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 2#64 + 0x13#64) = true) :
    let s' := X86.step ⟨.jcc .ne 0x13#64, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.zf then s.rip + 2#64 else s.rip + 2#64 + 0x13#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hzf : s.flags.zf = true
  · have heq : X86.step ⟨.jcc .ne 0x13#64, 2⟩ s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Cc.eval, hzf]
    rw [heq]
    exact ⟨hlive, rfl, by simp [hzf], rfl, rfl⟩
  · have hzff : s.flags.zf = false := Bool.eq_false_iff.mpr hzf
    have heq : X86.step ⟨.jcc .ne 0x13#64, 2⟩ s = s.setRip (s.rip + 2#64 + 0x13#64) := by
      simp [X86.step, hstop, Cc.eval, hzff, Cpu.setRipChecked, hcanon, Cpu.setRip]
    rw [heq]
    exact ⟨hlive, rfl, by simp [hzff], rfl, rfl⟩

private theorem step_setcc_e (s : Cpu) (hlive : s.ms = none) :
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

private theorem step_add_rdi_48 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.regs.get .rdi = s.regs.get .rdi + 48#64 ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 48#64 = 48#64 := by decide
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

/-! ### BitVec & Memory Helpers -/

private theorem readSize_q_writeN_self (mem : Mem) (p v : Val) (hfit : Fits p.toNat 8) :
    (mem.writeN p v 8).readSize .q p = v := by
  have haddr : addr p.toNat = p := BitVec.eq_of_toNat_eq (by simp [addr])
  apply BitVec.eq_of_toNat_eq
  rw [← haddr, readSize_q_u64At _ _ _ (fun _ => rfl) hfit]
  simp only [u64At]
  rw [readLE_write8 _ _ _ hfit]

private theorem readSize_q_eq_of_bytes (m1 m2 : Mem) (base : Val)
    (h : ∀ j < 8, m1.read (base + BitVec.ofNat 64 j) = m2.read (base + BitVec.ofNat 64 j)) :
    m1.readSize .q base = m2.readSize .q base := by
  have hN : ∀ n (_hn : n ≤ 8) (off : Nat) (_hoff : off + n ≤ 8),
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

private theorem filter_stack_addresses_nil (e : Contract.Env) (xs : List DataAccess)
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

private theorem addr_add_within_lt (a n off : Nat) (hfit : Fits a n) (hoff : off + 8 ≤ n) :
    ∀ j < 8, Within a n (addr (a + off) + BitVec.ofNat 64 j) := by
  intro j hj
  unfold Fits at hfit
  rw [addr_add_nat (a + off) j (by omega)]
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem val_sub_56_add_off_toNat (rsp : Val) (hge : 56 ≤ rsp.toNat) (off : Nat) (hoff : off ≤ 56) :
    (rsp - 56#64 + BitVec.ofNat 64 off).toNat = rsp.toNat - 56 + off := by
  have hlt := rsp.isLt
  have h1 : (rsp - 56#64).toNat = rsp.toNat - 56 := by bv_omega
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

private theorem val_sub_112_add_off_toNat (rsp : Val) (hge : 112 ≤ rsp.toNat) (off : Nat) (hoff : off ≤ 112) :
    (rsp - 112#64 + BitVec.ofNat 64 off).toNat = rsp.toNat - 112 + off := by
  have hlt := rsp.isLt
  have h1 : (rsp - 112#64).toNat = rsp.toNat - 112 := by bv_omega
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

private theorem val_sub_112_add_toNat (rsp : Val) (hge : 112 ≤ rsp.toNat) :
    (rsp - 112#64).toNat = rsp.toNat - 112 := by
  bv_omega

private theorem val_sub_56_toNat (rsp : Val) (hge : 56 ≤ rsp.toNat) :
    (rsp - 56#64).toNat = rsp.toNat - 56 := by
  bv_omega

private theorem val_sub_112_aligned (rsp : Val) (hge : 112 ≤ rsp.toNat) (hal : rsp.toNat % 16 = 8) :
    (rsp - 112#64).toNat % 16 = 8 := by
  rw [val_sub_112_add_toNat _ hge]; omega

private theorem val_sub_112_stackFits (rsp : Val) (hge : 112 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64) :
    8 ≤ (rsp - 112#64).toNat + 8 ∧ (rsp - 112#64).toNat + 8 ≤ 2 ^ 64 := by
  rw [val_sub_112_add_toNat _ hge]; omega

private theorem val_sub_64_toNat (rsp : Val) (hge : 64 ≤ rsp.toNat) :
    (rsp - 64#64).toNat = rsp.toNat - 64 := by
  bv_omega

private theorem val_sub_64_aligned (rsp : Val) (hge : 64 ≤ rsp.toNat) (hal : rsp.toNat % 16 = 8) :
    (rsp - 64#64).toNat % 16 = 8 := by
  rw [val_sub_64_toNat _ hge]; omega

private theorem val_sub_64_stackFits (rsp : Val) (hge : 64 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (b : Nat) (hb : b + 64 ≤ rsp.toNat + 8) :
    b ≤ (rsp - 64#64).toNat + 8 ∧ (rsp - 64#64).toNat + 8 ≤ 2 ^ 64 := by
  rw [val_sub_64_toNat _ hge]; omega

private theorem val_sub_24_aligned (rsp : Val) (hge : 24 ≤ rsp.toNat) (hal : rsp.toNat % 16 = 8) :
    (rsp - 24#64).toNat % 8 = 0 := by
  have h1 : (rsp - 24#64).toNat = rsp.toNat - 24 := by bv_omega
  rw [h1]; omega

private theorem val_add8_sub120 (rsp : Val) :
    rsp + 8 - BitVec.ofNat 64 120 = rsp - 112#64 := by bv_omega

private theorem val_sub112_add8_sub8 (rsp : Val) :
    rsp - 112#64 + 8 - BitVec.ofNat 64 8 = rsp - 112#64 := by bv_omega

private theorem bitvec_add_sub_64 (rsp rsp' x : Val) (h : rsp' = rsp - 64#64) :
    rsp + 8 - x = 64#64 + (rsp' + 8 - x) := by
  subst h; bv_omega

private theorem val_sub64_add8_sub8 (rsp : Val) :
    rsp - 64#64 + 8 - BitVec.ofNat 64 8 = rsp - 64#64 := by bv_omega

private theorem val_add8_sub72 (rsp : Val) :
    rsp + 8 - BitVec.ofNat 64 72 = rsp - 64#64 := by bv_omega

private theorem lt_sub_56_of_sub_64 (p rsp : Val) (hge : 64 ≤ rsp.toNat)
    (hp : (p - (rsp - 64#64)).toNat < 8) :
    p.toNat < rsp.toNat - 56 := by bv_omega

private theorem val_sub_64_add_off_toNat (rsp : Val) (hge : 64 ≤ rsp.toNat) (off : Nat) (hoff : off ≤ 64) :
    (rsp - 64#64 + BitVec.ofNat 64 off).toNat = rsp.toNat - 64 + off := by
  have hlt := rsp.isLt
  have h1 : (rsp - 64#64).toNat = rsp.toNat - 64 := by bv_omega
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

private theorem val_sub_88_toNat (rsp : Val) (hge : 88 ≤ rsp.toNat) :
    (rsp - 88#64).toNat = rsp.toNat - 88 := by bv_omega

private theorem lt_sub_104_of_sub_112 (p rsp : Val) (hge : 112 ≤ rsp.toNat)
    (hp : (p - (rsp - 112#64)).toNat < 8) :
    p.toNat < rsp.toNat - 104 := by bv_omega

private theorem val_sub_56_add32_eq (rsp : Val) :
    rsp - 56#64 + 32#64 = rsp - 24#64 := by bv_omega

private theorem val_sub104_eq (rsp : Val) :
    rsp - 104#64 = rsp - 112#64 + BitVec.ofNat 64 8 := by bv_omega

private theorem val_sub104_add16_eq (rsp : Val) :
    rsp - 104#64 + 16#64 = rsp - 88#64 := by bv_omega

private theorem val_sub104_add8 (rsp : Val) :
    rsp - 104#64 + 8#64 = rsp - 112#64 + BitVec.ofNat 64 16 := by bv_omega

private theorem val_sub64_addj_eq (rsp : Val) (j : Nat) :
    rsp - 64#64 + BitVec.ofNat 64 j = rsp - 112#64 + BitVec.ofNat 64 (48 + j) := by bv_omega

private theorem bitvec_call_target (b c : Val) :
    b + BitVec.ofNat 64 28 + 5#64 + (c - (b + 33#64)) = c := by bv_omega

private theorem val_sub56_sub8 (rsp : Val) :
    rsp - 56#64 - 8#64 = rsp - 64#64 := by bv_omega

private theorem val_sub64_addj_120 (rsp : Val) (j : Nat) :
    rsp - 64#64 + BitVec.ofNat 64 j = rsp + 8 - BitVec.ofNat 64 120 + BitVec.ofNat 64 (120 - 72 + j) := by bv_omega

private theorem val_sub64_addj_72 (rsp : Val) (j : Nat) :
    rsp - 64#64 + BitVec.ofNat 64 j = rsp + 8 - BitVec.ofNat 64 72 + BitVec.ofNat 64 (72 - 72 + j) := by bv_omega

private theorem val_sub56_addj_64_8 (rsp : Val) (j : Nat) :
    rsp - 56#64 + BitVec.ofNat 64 j = rsp - 64#64 + BitVec.ofNat 64 (8 + j) := by bv_omega

private theorem val_sub56_add8j_64_16 (rsp : Val) (j : Nat) :
    rsp - 56#64 + BitVec.ofNat 64 (8 + j) = rsp - 64#64 + BitVec.ofNat 64 (16 + j) := by bv_omega

private theorem val_sub56_add16j_64_24 (rsp : Val) (j : Nat) :
    rsp - 56#64 + BitVec.ofNat 64 (16 + j) = rsp - 64#64 + BitVec.ofNat 64 (24 + j) := by bv_omega

private theorem val_sub56_add24j_64_32 (rsp : Val) (j : Nat) :
    rsp - 56#64 + BitVec.ofNat 64 (24 + j) = rsp - 64#64 + BitVec.ofNat 64 (32 + j) := by bv_omega

private theorem val_addj_sub64_64 (rsp : Val) (j : Nat) :
    rsp + BitVec.ofNat 64 j = rsp - 64#64 + BitVec.ofNat 64 (64 + j) := by bv_omega

private theorem val_addj_sub56_56 (rsp : Val) (j : Nat) :
    rsp + BitVec.ofNat 64 j = rsp - 56#64 + BitVec.ofNat 64 (56 + j) := by bv_omega

private theorem val_addj_120_8 (rsp : Val) (j : Nat) :
    rsp + BitVec.ofNat 64 j = rsp + 8 - BitVec.ofNat 64 120 + BitVec.ofNat 64 (120 - 8 + j) := by bv_omega

private theorem val_addj_72_8 (rsp : Val) (j : Nat) :
    rsp + BitVec.ofNat 64 j = rsp + 8 - BitVec.ofNat 64 72 + BitVec.ofNat 64 (72 - 8 + j) := by bv_omega

private theorem val_add8_sub_sub56 (rsp : Val) :
    rsp + 8 - (rsp - 56#64) = 64#64 := by bv_omega

private theorem val_sub56_add56 (rsp : Val) :
    rsp - 56#64 + 56#64 = rsp := by bv_omega

private theorem val_sub104_addj_eq (rsp : Val) (j : Nat) :
    rsp - 104#64 + BitVec.ofNat 64 j = rsp - 112#64 + BitVec.ofNat 64 (8 + j) := by bv_omega

private theorem val_sub104_add8_addj_eq (rsp : Val) (j : Nat) :
    rsp - 104#64 + 8#64 + BitVec.ofNat 64 j = rsp - 112#64 + BitVec.ofNat 64 (16 + j) := by bv_omega

private theorem call_target_42 (b t : Val) :
    b + BitVec.ofNat 64 42 + BitVec.ofNat 64 5 + (t - (b + 47#64)) = t := by bv_omega

private theorem val_sub104_addj_eq' (r : Val) (j : Nat) :
    r - 104#64 + BitVec.ofNat 64 j = r - 112#64 + BitVec.ofNat 64 (8 + j) := by bv_omega

private theorem val_sub104_add16_addj_eq' (r : Val) (j : Nat) :
    r - 104#64 + 16#64 + BitVec.ofNat 64 j = r - 112#64 + BitVec.ofNat 64 (24 + j) := by bv_omega

private theorem val_sub104_add8_addj_eq' (r : Val) (j : Nat) :
    r - 104#64 + 8#64 + BitVec.ofNat 64 j = r - 112#64 + BitVec.ofNat 64 (16 + j) := by bv_omega

private theorem val_sub104_sub8_addj_eq' (r : Val) (j : Nat) :
    r - 104#64 - 8#64 + BitVec.ofNat 64 j = r - 112#64 + BitVec.ofNat 64 j := by bv_omega

private theorem val_sub104_sub8_addj_eq (rsp : Val) (j : Nat) :
    rsp - 104#64 - 8#64 + BitVec.ofNat 64 j = rsp - 112#64 + BitVec.ofNat 64 j := by bv_omega

private theorem val_sub104_add16_addj_eq (rsp : Val) (j : Nat) :
    rsp - 104#64 + 16#64 + BitVec.ofNat 64 j = rsp - 112#64 + BitVec.ofNat 64 (24 + j) := by bv_omega

private theorem val_sub24_addj_88 (rsp : Val) (j : Nat) :
    rsp - 24#64 + BitVec.ofNat 64 j = rsp - 112#64 + BitVec.ofNat 64 (88 + j) := by bv_omega

private theorem bitvec_exec_call1 (b c : Val) :
    b + BitVec.ofNat 64 18 + BitVec.ofNat 64 5 + (c - (b + 23#64)) = c := by bv_omega

private theorem bitvec_exec_call2 (b c : Val) :
    b + BitVec.ofNat 64 42 + 5#64 + (c - (b + 47#64)) = c := by bv_omega

private theorem val_sub24_eq_sub112_88 (rsp : Val) :
    rsp - 24#64 = rsp - 112#64 + BitVec.ofNat 64 88 := by bv_omega

private theorem val_sub104_sub40 (rsp : Val) :
    rsp - 104#64 + 40#64 = rsp - 64#64 := by bv_omega

private theorem bitvec_add_assoc_ofNat (a : Val) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem val_sub104_sub8_eq (rsp : Val) :
    rsp - 104#64 - 8#64 = rsp - 112#64 := by bv_omega

private theorem val_add42_add5 (b : Val) :
    b + BitVec.ofNat 64 42 + 5#64 = b + 47#64 := by bv_omega

private theorem bitvec_exec_call2_nat (b c : Val) :
    b + BitVec.ofNat 64 42 + 5#64 + (c - (b + 47#64)) = c := by bv_omega

private theorem bitvec_sub22_add6 (b : Val) :
    b + 4#64 + BitVec.ofNat 64 2 + (-22#64 : Val) = b + 6#64 - 22#64 := by bv_omega

private theorem bitvec_sub9_add45 (b c : Val) :
    b + 4#64 + BitVec.ofNat 64 5 + (c - (b + 9#64)) = c := by bv_omega

private theorem bitvec_ne_of_add_lt (base : Val) (i off : Nat) (hi : i < 64) (hoff : off + 8 ≤ 64)
    (hdisj : ∀ k < 8, i ≠ off + k) :
    ∀ k < 8, base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 off + BitVec.ofNat 64 k := by
  intro k hk heq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
  have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp heq)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off + k < 2 ^ 64)] at h1
  exact hdisj k hk h1

private theorem val_sub_88_eq (rsp : Val) :
    rsp - 88#64 = rsp - 112#64 + BitVec.ofNat 64 24 := by bv_omega

private theorem val_sub_64_add8_sub56 (rsp : Val) :
    rsp - 64#64 + 8 - BitVec.ofNat 64 56 = rsp - 112#64 := by bv_omega

private theorem val_sub_24_toNat (rsp : Val) (hge : 24 ≤ rsp.toNat) :
    (rsp - 24#64).toNat = rsp.toNat - 24 := by bv_omega

private theorem lt_sub_56_of_sub_112 (p rsp : Val) (hge : 112 ≤ rsp.toNat)
    (hp : (p - (rsp - 112#64)).toNat < 56) :
    p.toNat < rsp.toNat - 56 := by bv_omega

/-! ### Callee Trace Extraction (`eth1_trace_info`, `compounding_trace_info`, `exec_trace_info`) -/

private theorem writeN_read_inside_val (mem : Mem) (p v : Val) (hfit : Fits p.toNat 8)
    (j : Nat) (hj : j < 8) :
    (mem.writeN p v 8).read (p + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hp : addr p.toNat = p := BitVec.eq_of_toNat_eq (by simp [addr])
  have hfit' : Fits p.toNat 8 := hfit
  have hpa : addr p.toNat + BitVec.ofNat 64 j = addr (p.toNat + j) :=
    addr_add_nat p.toNat j (by unfold Fits at hfit'; omega)
  rw [← hp, hpa]
  exact writeN_read_inside mem v 8 p.toNat hfit j hj

private theorem readLE_congr (m1 m2 : Memory) (a : Nat) :
    ∀ n : Nat, (∀ i < n, m1 (addr (a + i)) = m2 (addr (a + i))) →
    readLE m1 a n = readLE m2 a n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [readLE, byteAt]
    have h0 : m1 (addr a) = m2 (addr a) := h 0 (by omega)
    have hr := readLE_congr m1 m2 (a + 1) n fun i hi => by
      rw [Nat.add_assoc]; exact h (1 + i) (by omega)
    rw [h0, hr]

private theorem readSize_q_u64At_local (mem : Mem) (m : Memory) (a : Nat) (hfit : Fits a 8)
    (hm : ∀ j < 8, mem.read (addr a + BitVec.ofNat 64 j) = m (addr a + BitVec.ofNat 64 j)) :
    mem.readSize .q (addr a) = BitVec.ofNat 64 (u64At m a) := by
  let m' : Memory := fun p => if Within a 8 p then m p else mem.read p
  have hm_eq : ∀ p, mem.read p = m' p := by
    intro p; dsimp only [m']
    split
    · rename_i hw
      have hfit' : Fits a 8 := hfit
      have hj : p.toNat - a < 8 := by unfold Within at hw; omega
      have hp : p = addr a + BitVec.ofNat 64 (p.toNat - a) := by
        apply BitVec.eq_of_toNat_eq; unfold Within at hw; unfold Fits at hfit'; unfold addr
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hp, hm _ hj]
    · rfl
  have hu : u64At m' a = u64At m a := by
    unfold u64At
    apply readLE_congr m' m a 8
    intro i hi
    have hfit' : Fits a 8 := hfit
    have hw : Within a 8 (addr (a + i)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit'; omega)]; omega
    dsimp only [m']; simp [hw]
  rw [← hu]
  exact readSize_q_eq_ofNat_u64At mem m' a hm_eq hfit

private theorem run_append {fetch : Cpu → Option Instr} {a b c : Cpu}
    {t1 t2 : List (Val × Instr)}
    (h1 : Run fetch a t1 b) (h2 : Run fetch b t2 c) :
    Run fetch a (t1 ++ t2) c := by
  match h1 with
  | .nil _ => exact h2
  | .step hl hf rest => exact .step hl hf (run_append rest h2)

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
    tr.length = 6 ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
      [⟨false, s.regs.get .rdi + 48#64, 1⟩, ⟨false, s.regs.get .rsp, 8⟩] ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) =
      [⟨true, s.regs.get .rsi, 8⟩] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  let e0 := Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i0
  let e2 := Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i2
  let e6 := Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i6
  let e9 := Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i9
  let e12 := Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i12
  let e14 := Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.i14
  have he0_eq : e0 = ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩ := rfl
  have he2_eq : e2 = ⟨.bin .cmp .b (.mem { base := some .rdi, disp := 48#64 }) (.imm 1#64), 4⟩ := rfl
  have he6_eq : e6 = ⟨.setcc .e (.reg .rax false), 3⟩ := rfl
  have he9_eq : e9 = ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩ := rfl
  have he12_eq : e12 = ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩ := rfl
  have he14_eq : e14 = ⟨.ret, 1⟩ := rfl
  have hpc0 : s.rip = c1Base + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : fetchAt c1Bytes c1InstrAt c1Base s = some e0 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s 0 e0 hload hpc0 rfl (by decide)
  rcases hrun with _ | ⟨_, hf0', hrun1⟩
  · simp [closes] at hcl
  · rw [hf0] at hf0'; cases hf0'
    let s1 := X86.step e0 s
    obtain ⟨hlive1, hmem1, hrip1, _, _, hother1⟩ := step_xor_self_d s .rax hlive
    have hpc1 : s1.rip = c1Base + BitVec.ofNat 64 2 := by
      change (X86.step e0 s).rip = _; rw [he0_eq]
      rw [hrip1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hload1 : bytesLoaded c1Bytes c1Base s1.mem := by
      change bytesLoaded c1Bytes c1Base (X86.step e0 s).mem
      rw [he0_eq, hmem1]; exact hload
    have hf1 : fetchAt c1Bytes c1InstrAt c1Base s1 = some e2 :=
      fetchAt_of_loaded c1Bytes c1InstrAt c1Base s1 2 e2 hload1 hpc1 rfl (by decide)
    rcases hrun1 with _ | ⟨_, hf1', hrun2⟩
    · simp [closes, he0_eq, isReturn, isCall] at hcl
    · rw [hf1] at hf1'; cases hf1'
      let s2 := X86.step e2 s1
      have hstop1 : s1.stopped = false := by dsimp only [s1]; rw [he0_eq]; simp [Cpu.stopped, hlive1]
      have hs2_eq : s2 = (s1.setFlags (Flags.sub .b (s1.mem.readSize .b (s1.regs.get .rdi + 48#64))
          (Value.trunc .b 1#64) s1.flags)).setRip (s1.rip + 4#64) := by
        change X86.step e2 s1 = _
        rw [he2_eq]; simp [X86.step, hstop1, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem]
      have hlive2 : s2.ms = none := by rw [hs2_eq]; exact hlive1
      have hmem2 : s2.mem = s1.mem := by rw [hs2_eq]; rfl
      have hrip2 : s2.rip = s1.rip + 4#64 := by rw [hs2_eq]; rfl
      have hregs2 : s2.regs = s1.regs := by rw [hs2_eq]; rfl
      have hpc2 : s2.rip = c1Base + BitVec.ofNat 64 6 := by
        rw [hrip2, hpc1, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hload2 : bytesLoaded c1Bytes c1Base s2.mem := by rw [hmem2]; exact hload1
      have hf2 : fetchAt c1Bytes c1InstrAt c1Base s2 = some e6 :=
        fetchAt_of_loaded c1Bytes c1InstrAt c1Base s2 6 e6 hload2 hpc2 rfl (by decide)
      rcases hrun2 with _ | ⟨_, hf2', hrun3⟩
      · simp [closes, he0_eq, he2_eq, isReturn, isCall] at hcl
      · rw [hf2] at hf2'; cases hf2'
        let s3 := X86.step e6 s2
        obtain ⟨hlive3, hmem3, hrip3, hother3⟩ := step_setcc_e s2 hlive2
        have hpc3 : s3.rip = c1Base + BitVec.ofNat 64 9 := by
          change (X86.step e6 s2).rip = _; rw [he6_eq]
          rw [hrip3, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hload3 : bytesLoaded c1Bytes c1Base s3.mem := by
          change bytesLoaded c1Bytes c1Base (X86.step e6 s2).mem
          rw [he6_eq, hmem3]; exact hload2
        have hf3 : fetchAt c1Bytes c1InstrAt c1Base s3 = some e9 :=
          fetchAt_of_loaded c1Bytes c1InstrAt c1Base s3 9 e9 hload3 hpc3 rfl (by decide)
        have hrdi1 : s1.regs.get .rdi = s.regs.get .rdi := by
          change (X86.step e0 s).regs.get .rdi = _; rw [he0_eq]; exact hother1 .rdi (by decide)
        have hrsi1 : s1.regs.get .rsi = s.regs.get .rsi := by
          change (X86.step e0 s).regs.get .rsi = _; rw [he0_eq]; exact hother1 .rsi (by decide)
        have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp := by
          change (X86.step e0 s).regs.get .rsp = _; rw [he0_eq]; exact hother1 .rsp (by decide)
        have hrsi3 : s3.regs.get .rsi = s.regs.get .rsi := by
          change (X86.step e6 s2).regs.get .rsi = _; rw [he6_eq, hother3 .rsi (by decide), hregs2, hrsi1]
        have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by
          change (X86.step e6 s2).regs.get .rsp = _; rw [he6_eq, hother3 .rsp (by decide), hregs2, hrsp1]
        rcases hrun3 with _ | ⟨_, hf3', hrun4⟩
        · simp [closes, he0_eq, he2_eq, he6_eq, isReturn, isCall] at hcl
        · rw [hf3] at hf3'; cases hf3'
          let s4 := X86.step e9 s3
          obtain ⟨hlive4, hmem4, hrip4, _, hregs4⟩ := step_mov_store_reg0 s3 .rsi .rax 3 hlive3
          have hpc4 : s4.rip = c1Base + BitVec.ofNat 64 12 := by
            change (X86.step e9 s3).rip = _; rw [he9_eq]
            rw [hrip4, hpc3, BitVec.add_assoc, ← BitVec.ofNat_add]
          have hmem4' : s4.mem = s3.mem.writeN (addr outAddr) (s3.regs.get .rax) 8 := by
            change (X86.step e9 s3).mem = _; rw [he9_eq, hmem4, hrsi3, hrsi]
          have hload4 : bytesLoaded c1Bytes c1Base s4.mem := by
            refine ⟨hload3.1, fun k => ⟨(hload3.2 k).1, ?_⟩⟩
            rw [hmem4', writeN_read_outside_within _ _ 8 outAddr hfitOut _ (hdisjOut k.val k.isLt)]
            exact (hload3.2 k).2
          have hf4 : fetchAt c1Bytes c1InstrAt c1Base s4 = some e12 :=
            fetchAt_of_loaded c1Bytes c1InstrAt c1Base s4 12 e12 hload4 hpc4 rfl (by decide)
          rcases hrun4 with _ | ⟨_, hf4', hrun5⟩
          · simp [closes, he0_eq, he2_eq, he6_eq, he9_eq, isReturn, isCall] at hcl
          · rw [hf4] at hf4'; cases hf4'
            let s5 := X86.step e12 s4
            obtain ⟨hlive5, hmem5, hrip5, _, _, hother5⟩ := step_xor_self_d s4 .rax hlive4
            have hpc5 : s5.rip = c1Base + BitVec.ofNat 64 14 := by
              change (X86.step e12 s4).rip = _; rw [he12_eq]
              rw [hrip5, hpc4, BitVec.add_assoc, ← BitVec.ofNat_add]
            have hload5 : bytesLoaded c1Bytes c1Base s5.mem := by
              change bytesLoaded c1Bytes c1Base (X86.step e12 s4).mem
              rw [he12_eq, hmem5]; exact hload4
            have hf5 : fetchAt c1Bytes c1InstrAt c1Base s5 = some e14 :=
              fetchAt_of_loaded c1Bytes c1InstrAt c1Base s5 14 e14 hload5 hpc5 rfl (by decide)
            have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp := by
              change (X86.step e9 s3).regs.get .rsp = _; rw [he9_eq, hregs4, hrsp3]
            have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp := by
              change (X86.step e12 s4).regs.get .rsp = _; rw [he12_eq, hother5 .rsp (by decide), hrsp4]
            have hcan5 : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
              have hs3m : s3.mem = s.mem := by
                change (X86.step e6 s2).mem = s.mem
                rw [he6_eq, hmem3, hmem2]
                exact hmem1
              have hm5 : s5.mem = s.mem.writeN (addr outAddr) (s3.regs.get .rax) 8 := by
                change (X86.step e12 s4).mem = _
                rw [he12_eq, hmem5, hmem4', hs3m]
              rw [hm5, hrsp5, readN_writeN_outside_eq s.mem (s3.regs.get .rax) outAddr hfitOut
                (s.regs.get .rsp) hdisjStack]
              exact hcanonRet
            rcases hrun5 with _ | ⟨_, hf5', hrun6⟩
            · simp [closes, he0_eq, he2_eq, he6_eq, he9_eq, he12_eq, isReturn, isCall] at hcl
            · rw [hf5] at hf5'; cases hf5'
              rcases hrun6 with _ | ⟨_, _, _⟩
              · obtain ⟨hlive6, _⟩ := step_ret s5 hlive5 hcan5
                have hobs_eq : observe s [e0, e2, e6, e9, e12, e14] =
                    [(s, e0), (s1, e2), (s2, e6), (s3, e9), (s4, e12), (s5, e14)] := rfl
                refine ⟨hlive6, rfl, ?_, ?_, ?_, ?_⟩
                · simp only [List.map_cons, List.map_nil, hobs_eq, accessList, List.flatMap_cons,
                    List.flatMap_nil, List.append_nil]
                  rw [he0_eq, he2_eq, he6_eq, he9_eq, he12_eq, he14_eq]
                  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrdi1, hrsp5]
                · simp only [List.map_cons, List.map_nil, hobs_eq, accessList, List.flatMap_cons,
                    List.flatMap_nil, List.append_nil]
                  rw [he0_eq, he2_eq, he6_eq, he9_eq, he12_eq, he14_eq]
                  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrsi3, hrsi, BitVec.add_zero]
                · intro x hx
                  simp only [List.map_cons, List.map_nil, hobs_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                · intro x hx
                  simp only [List.map_cons, List.map_nil, hobs_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
                  · rfl
                  · exact hrsp1
                  · exact hregs2 ▸ hrsp1
                  · exact hrsp3
                  · exact hrsp4
                  · exact hrsp5
              · simp [closes, he0_eq, he2_eq, he6_eq, he9_eq, he12_eq, he14_eq, isReturn, isCall] at hcl

private abbrev c3_0 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev c3_2 : Instr := ⟨.bin .cmp .b (.mem { base := some .rdi }) (.imm 2#64), 3⟩
private abbrev c3_5 : Instr := ⟨.setcc .e (.reg .rax false), 3⟩
private abbrev c3_8 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩
private abbrev c3_11 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev c3_13 : Instr := ⟨.ret, 1⟩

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
      have hc2AtC3 : ∀ (sc : Cpu) (off : Nat), off < 14 → sc.rip = c3Base + BitVec.ofNat 64 off →
          c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base sc = fetchAt c3Bytes c3InstrAt c3Base sc := by
        intro sc off hoff hrip_sc
        have hnc2 : ¬((sc.rip - c2Base).toNat < c2Bytes.size) := by
          intro h2
          apply hdisj23 sc.rip h2
          rw [hrip_sc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), c3Bytes_size]
          exact hoff
        have hnone2 : fetchAt c2Bytes c2InstrAt c2Base sc = none := by
          unfold fetchAt; dsimp only
          cases hi : c2InstrAt (sc.rip - c2Base).toNat with
          | none => rfl
          | some ins => exact absurd (hc2InstrLt _ _ hi) hnc2
        simp [c2CombinedFetch, Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch, hnone2]
      have hf2 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s2 = some c3_0 := by
        rw [hc2AtC3 s2 0 (by omega) hpc2]
        exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s2 0 c3_0 hload3_2 hpc2 rfl (by decide)
      rcases hrun2 with _ | ⟨_, hf2', hrun3⟩
      · simp [closes, isReturn, isCall, j0, j1] at hcl
      · rw [hf2] at hf2'; cases hf2'
        let s3 := X86.step c3_0 s2
        obtain ⟨hlive3, hmem3, hrip3, _, _, hother3⟩ := step_xor_self_d s2 .rax hlive2
        have hpc3 : s3.rip = c3Base + BitVec.ofNat 64 2 := by
          change (X86.step c3_0 s2).rip = _
          rw [hrip3, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hload3_3 : bytesLoaded c3Bytes c3Base s3.mem := by
          change bytesLoaded c3Bytes c3Base (X86.step c3_0 s2).mem
          rw [show (X86.step c3_0 s2).mem = s2.mem from hmem3]; exact hload3_2
        have hf3 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s3 = some c3_2 := by
          rw [hc2AtC3 s3 2 (by omega) hpc3]
          exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s3 2 c3_2 hload3_3 hpc3 rfl (by decide)
        rcases hrun3 with _ | ⟨_, hf3', hrun4⟩
        · simp [closes, isReturn, isCall, j0, j1] at hcl
        · rw [hf3] at hf3'; cases hf3'
          let s4 := X86.step c3_2 s3
          have hstop3 : s3.stopped = false := by dsimp only [s3]; simp [Cpu.stopped, hlive3]
          have hs4_eq : s4 = (s3.setFlags (Flags.sub .b (s3.mem.readSize .b (s3.regs.get .rdi))
              (Value.trunc .b 2#64) s3.flags)).setRip (s3.rip + 3#64) := by
            change X86.step c3_2 s3 = _
            simp [X86.step, hstop3, Op.lockIllegal, wellFormed2, Operand.isMem, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem]
          have hlive4 : s4.ms = none := by rw [hs4_eq]; exact hlive3
          have hmem4 : s4.mem = s3.mem := by rw [hs4_eq]; rfl
          have hrip4 : s4.rip = s3.rip + 3#64 := by rw [hs4_eq]; rfl
          have hregs4 : s4.regs = s3.regs := by rw [hs4_eq]; rfl
          have hpc4 : s4.rip = c3Base + BitVec.ofNat 64 5 := by
            rw [hrip4, hpc3, BitVec.add_assoc, ← BitVec.ofNat_add]
          have hload3_4 : bytesLoaded c3Bytes c3Base s4.mem := by rw [hmem4]; exact hload3_3
          have hf4 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s4 = some c3_5 := by
            rw [hc2AtC3 s4 5 (by omega) hpc4]
            exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s4 5 c3_5 hload3_4 hpc4 rfl (by decide)
          have hrdi3 : s3.regs.get .rdi = s.regs.get .rdi + 48#64 := by
            change (X86.step c3_0 s2).regs.get .rdi = _
            rw [hother3 .rdi (by decide), show (X86.step j1 s1).regs.get .rdi = s1.regs.get .rdi from by rw [hregs2], hrdi1]
          have hrsi3 : s3.regs.get .rsi = s.regs.get .rsi := by
            change (X86.step c3_0 s2).regs.get .rsi = _
            rw [hother3 .rsi (by decide), show (X86.step j1 s1).regs.get .rsi = s1.regs.get .rsi from by rw [hregs2],
              hother1 .rsi (by decide)]
          have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp := by
            change (X86.step j0 s).regs.get .rsp = _; rw [hother1 .rsp (by decide)]
          have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp := by
            change (X86.step j1 s1).regs.get .rsp = _; rw [hregs2, hrsp1]
          have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by
            change (X86.step c3_0 s2).regs.get .rsp = _; rw [hother3 .rsp (by decide), hrsp2]
          have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp := by rw [hregs4, hrsp3]
          rcases hrun4 with _ | ⟨_, hf4', hrun5⟩
          · simp [closes, isReturn, isCall, j0, j1] at hcl
          · rw [hf4] at hf4'; cases hf4'
            let s5 := X86.step c3_5 s4
            obtain ⟨hlive5, hmem5, hrip5, hother5⟩ := step_setcc_e s4 hlive4
            have hpc5 : s5.rip = c3Base + BitVec.ofNat 64 8 := by
              change (X86.step c3_5 s4).rip = _; rw [hrip5, hpc4, BitVec.add_assoc, ← BitVec.ofNat_add]
            have hload3_5 : bytesLoaded c3Bytes c3Base s5.mem := by
              change bytesLoaded c3Bytes c3Base (X86.step c3_5 s4).mem
              rw [show (X86.step c3_5 s4).mem = s4.mem from hmem5]; exact hload3_4
            have hf5 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s5 = some c3_8 := by
              rw [hc2AtC3 s5 8 (by omega) hpc5]
              exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s5 8 c3_8 hload3_5 hpc5 rfl (by decide)
            have hrsi5 : s5.regs.get .rsi = s.regs.get .rsi := by
              change (X86.step c3_5 s4).regs.get .rsi = _; rw [hother5 .rsi (by decide), hregs4, hrsi3]
            have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp := by
              change (X86.step c3_5 s4).regs.get .rsp = _; rw [hother5 .rsp (by decide), hrsp4]
            rcases hrun5 with _ | ⟨_, hf5', hrun6⟩
            · simp [closes, isReturn, isCall, j0, j1] at hcl
            · rw [hf5] at hf5'; cases hf5'
              let s6 := X86.step c3_8 s5
              obtain ⟨hlive6, hmem6, hrip6, _, hregs6⟩ := step_mov_store_reg0 s5 .rsi .rax 3 hlive5
              have hpc6 : s6.rip = c3Base + BitVec.ofNat 64 11 := by
                change (X86.step c3_8 s5).rip = _; rw [hrip6, hpc5, BitVec.add_assoc, ← BitVec.ofNat_add]
              have hmem6' : s6.mem = s5.mem.writeN (addr outAddr) (s5.regs.get .rax) 8 := by
                change (X86.step c3_8 s5).mem = _; rw [hmem6, hrsi5, hrsi]
              have hload3_6 : bytesLoaded c3Bytes c3Base s6.mem := by
                refine ⟨hload3_5.1, fun k => ⟨(hload3_5.2 k).1, ?_⟩⟩
                rw [hmem6', writeN_read_outside_within _ _ 8 outAddr hfitOut _ (hdisjOut k.val k.isLt)]
                exact (hload3_5.2 k).2
              have hf6 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s6 = some c3_11 := by
                rw [hc2AtC3 s6 11 (by omega) hpc6]
                exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s6 11 c3_11 hload3_6 hpc6 rfl (by decide)
              rcases hrun6 with _ | ⟨_, hf6', hrun7⟩
              · simp [closes, isReturn, isCall, j0, j1] at hcl
              · rw [hf6] at hf6'; cases hf6'
                let s7 := X86.step c3_11 s6
                obtain ⟨hlive7, hmem7, hrip7, _, _, hother7⟩ := step_xor_self_d s6 .rax hlive6
                have hpc7 : s7.rip = c3Base + BitVec.ofNat 64 13 := by
                  change (X86.step c3_11 s6).rip = _; rw [hrip7, hpc6, BitVec.add_assoc, ← BitVec.ofNat_add]
                have hload3_7 : bytesLoaded c3Bytes c3Base s7.mem := by
                  change bytesLoaded c3Bytes c3Base (X86.step c3_11 s6).mem
                  rw [show (X86.step c3_11 s6).mem = s6.mem from hmem7]; exact hload3_6
                have hf7 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s7 = some c3_13 := by
                  rw [hc2AtC3 s7 13 (by omega) hpc7]
                  exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s7 13 c3_13 hload3_7 hpc7 rfl (by decide)
                have hrsp6 : s6.regs.get .rsp = s.regs.get .rsp := by
                  change (X86.step c3_8 s5).regs.get .rsp = _; rw [hregs6, hrsp5]
                have hrsp7 : s7.regs.get .rsp = s.regs.get .rsp := by
                  change (X86.step c3_11 s6).regs.get .rsp = _; rw [hother7 .rsp (by decide), hrsp6]
                have hcan7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
                  have hs5m : s5.mem = s.mem := by
                    change (X86.step c3_5 s4).mem = s.mem
                    rw [show (X86.step c3_5 s4).mem = s4.mem from hmem5, hmem4, hmem3, hmem2, hmem1]
                  have hm7 : s7.mem = s.mem.writeN (addr outAddr) (s5.regs.get .rax) 8 := by
                    change (X86.step c3_11 s6).mem = _
                    rw [show (X86.step c3_11 s6).mem = s6.mem from hmem7, hmem6', hs5m]
                  rw [hm7, hrsp7, readN_writeN_outside_eq s.mem (s5.regs.get .rax) outAddr hfitOut
                    (s.regs.get .rsp) hdisjStack]
                  exact hcanonRet
                rcases hrun7 with _ | ⟨_, hf7', hrun8⟩
                · simp [closes, isReturn, isCall, j0, j1] at hcl
                · rw [hf7] at hf7'; cases hf7'
                  rcases hrun8 with _ | ⟨_, _, _⟩
                  · obtain ⟨hlive8, _⟩ := step_ret s7 hlive7 hcan7
                    have hobs_eq : observe s [j0, j1, c3_0, c3_2, c3_5, c3_8, c3_11, c3_13] =
                        [(s, j0), (s1, j1), (s2, c3_0), (s3, c3_2), (s4, c3_5), (s5, c3_8), (s6, c3_11), (s7, c3_13)] := rfl
                    refine ⟨hlive8, rfl, ?_, ?_, ?_, ?_⟩
                    · simp only [List.map_cons, List.map_nil, hobs_eq, accessList, List.flatMap_cons,
                        List.flatMap_nil, List.append_nil]
                      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
                        j0, j1, hrdi3, hrsp7, BitVec.add_zero]
                    · simp only [List.map_cons, List.map_nil, hobs_eq, accessList, List.flatMap_cons,
                        List.flatMap_nil, List.append_nil]
                      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
                        j0, j1, hrsi5, hrsi, BitVec.add_zero]
                    · intro x hx
                      simp only [List.map_cons, List.map_nil, hobs_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                    · intro x hx
                      simp only [List.map_cons, List.map_nil, hobs_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · rfl
                      · exact hrsp1
                      · exact hrsp2
                      · exact hrsp3
                      · exact hrsp4
                      · exact hrsp5
                      · exact hrsp6
                      · exact hrsp7
                  · simp [closes, isReturn, isCall, j0, j1] at hcl

set_option maxHeartbeats 1000000 in
private theorem exec_trace_info
    (e : Contract.Env) (m : Memory) (a : Args)
    (hentry : spec.entry m a)
    (hBaseAdm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfk : isElectraOrLater a.fork = true)
    (cExecBase c1Base c2Base c3Base : Val)
    {c2Bytes : ByteArray} {c2InstrAt : Nat → Option Instr}
    (hc2Img : (c2Bytes = c2Bytes0 ∧ c2InstrAt = c2InstrAt0 ∧ c3Base = c2Base + 6#64 - 22#64) ∨
      (c2Bytes = c2LinkedBytes1 (c3Base - (c2Base + 9#64)) ∧
       c2InstrAt = c2InstrAt1 (c3Base - (c2Base + 9#64)) ∧
       c3Base - (c2Base + 9#64) = ((c3Base - (c2Base + 9#64)).setWidth 32).signExtend 64))
    (hc1Name : e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential")
    (hc2Name : e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential")
    (hdisjE1 : ∀ p, (p - cExecBase).toNat < cExecBytes.size → ¬((p - c1Base).toNat < c1Bytes.size))
    (hdisjE2 : ∀ p, (p - cExecBase).toNat < cExecBytes.size → ¬((p - c2Base).toNat < c2Bytes.size))
    (hdisjE3 : ∀ p, (p - cExecBase).toNat < cExecBytes.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (hdisj12 : ∀ p, (p - c1Base).toNat < c1Bytes.size → ¬((p - c2Base).toNat < c2Bytes.size))
    (hdisj13 : ∀ p, (p - c1Base).toNat < c1Bytes.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (hdisj23 : ∀ p, (p - c2Base).toNat < c2Bytes.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (hAuthE : ∀ p, (p - cExecBase).toNat < cExecBytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p)
    (hAuth1 : ∀ p, (p - c1Base).toNat < c1Bytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p)
    (hAuth2 : ∀ p, (p - c2Base).toNat < c2Bytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p)
    (hAuth3 : ∀ p, (p - c3Base).toNat < c3Bytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p)
    (s : Cpu) (tr : List (Val × Instr)) (f : Cpu)
    (hloadE : bytesLoaded (cExecLinkedBytes (c1Base - (cExecBase + 23#64)) (c2Base - (cExecBase + 47#64))) cExecBase s.mem)
    (hload1 : bytesLoaded c1Bytes c1Base s.mem)
    (hload2 : bytesLoaded c2Bytes c2Base s.mem)
    (hload3 : bytesLoaded c3Bytes c3Base s.mem)
    (hlive : s.ms = none)
    (hpc : s.rip = cExecBase)
    (hrdi : s.regs.get .rdi = addr a.validator)
    (hrsi : s.regs.get .rsi = e.cpu.regs.get .rsp - 24#64)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp - 64#64)
    (hdf : s.flags.df = false)
    (hvalRead : ∀ p, Within a.validator 128 p → s.mem.read p = m p)
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hrun : Run (cExecCombinedFetch (cExecLinkedBytes (c1Base - (cExecBase + 23#64)) (c2Base - (cExecBase + 47#64)))
      (cExecInstrAt (c1Base - (cExecBase + 23#64)) (c2Base - (cExecBase + 47#64))) cExecBase c1Base
      (c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base)) s tr f)
    (hcl : closes 0 tr = true) :
    f.ms = none ∧
    tr.length = (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 19 else 27) ∧
    (dataBytes e false (observe s (tr.map Prod.snd)) =
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
        [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (code e p))
      else
        [addr (a.validator + 48), addr (a.validator + 48)].filter
          (fun p => !decide (stack e p) && !decide (code e p)))) ∧
    dataBytes e true (observe s (tr.map Prod.snd)) = [] ∧
    calls e (observe s (tr.map Prod.snd)) =
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
        ["lantern_has_eth1_withdrawal_credential"]
      else
        ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential"]) := by
  let disp1 := c1Base - (cExecBase + 23#64)
  let disp2 := c2Base - (cExecBase + 47#64)
  let fetchE := cExecCombinedFetch (cExecLinkedBytes disp1 disp2) (cExecInstrAt disp1 disp2)
    cExecBase c1Base (c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base)
  have hval8 : a.validator % 8 = 0 := hentry.2.1
  have hfitVal : Fits a.validator 128 := hentry.2.2.1
  have hb120 : e.bound = 120 := by change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound; simp [hbound, hfk]
  have hsf := hBaseAdm.stackFits
  rw [hb120] at hsf
  have hrsp0_ge : 112 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrsp0_le : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hsf.2
  have hstackIn : ∀ off : Nat, off < 120 →
      stack e (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 off) := by
    intro off hoff
    unfold stack stackLow; rw [hb120]
    have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 120 = e.cpu.regs.get .rsp - 112#64 := val_add8_sub120 _
    rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
    exact hoff
  have hstack_no_cE : ∀ p, stack e p → ¬((p - cExecBase).toNat < cExecBytes.size) := by
    intro p hp hc; exact (hAuthE p hc).2.2 (hBaseAdm.stackPerm p hp).2
  have hstack_no_c1 : ∀ p, stack e p → ¬((p - c1Base).toNat < c1Bytes.size) := by
    intro p hp hc; exact (hAuth1 p hc).2.2 (hBaseAdm.stackPerm p hp).2
  have hstack_no_c2 : ∀ p, stack e p → ¬((p - c2Base).toNat < c2Bytes.size) := by
    intro p hp hc; exact (hAuth2 p hc).2.2 (hBaseAdm.stackPerm p hp).2
  have hstack_no_c3 : ∀ p, stack e p → ¬((p - c3Base).toNat < c3Bytes.size) := by
    intro p hp hc; exact (hAuth3 p hc).2.2 (hBaseAdm.stackPerm p hp).2
  have hstack_no_read : ∀ p, stack e p → ¬Within a.validator 128 p := by
    intro p hp hr; exact (hBaseAdm.stackApart p hp).2.1 (Or.inl hr)
  have hc2Lt : ∀ n ins, c2InstrAt n = some ins → n < c2Bytes.size := by
    rcases hc2Img with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact fun _ _ h => c2InstrAt0_lt h
    · exact fun _ _ h => c2InstrAt1_lt h
  have hc2Size_lt : c2Bytes.size < 2 ^ 64 := by
    rcases hc2Img with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · rw [c2Bytes0_size]; omega
    · rw [c2LinkedBytes1_size]; omega
  have hmem_stack_preserve_E : ∀ (mem : Mem) (off : Nat) (v : Val),
      off + 8 ≤ 120 →
      bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase mem →
      bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase
        (mem.writeN (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 off) v 8) := by
    intro mem off v hoff ⟨hfit, hb⟩
    refine ⟨hfit, fun k => ⟨(hb k).1, ?_⟩⟩
    rw [writeN_read_outside _ _ _ _ 8 (fun j hj heq => by
      have hk : (cExecBase + BitVec.ofNat 64 k.val - cExecBase).toNat < cExecBytes.size := by
        have hkl : k.val < cExecBytes.size := by
          change k.val < 67; rw [← cExecLinkedBytes_size disp1 disp2]; exact k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [cExecBytes_size] at hkl; omega)]
        exact hkl
      have hst : stack e (cExecBase + BitVec.ofNat 64 k.val) := by
        rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hstackIn (off + j) (by omega)
      exact hstack_no_cE _ hst hk)]
    exact (hb k).2
  have hmem_stack_preserve_bs : ∀ (bs : ByteArray) (b : Val) (mem : Mem) (off : Nat) (v : Val),
      (∀ p, stack e p → ¬((p - b).toNat < bs.size)) →
      off + 8 ≤ 120 →
      bs.size < 2 ^ 64 →
      bytesLoaded bs b mem →
      bytesLoaded bs b (mem.writeN (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 off) v 8) := by
    intro bs b mem off v hno hoff hsz ⟨hfit, hb⟩
    refine ⟨hfit, fun k => ⟨(hb k).1, ?_⟩⟩
    rw [writeN_read_outside _ _ _ _ 8 (fun j hj heq => by
      have hk : (b + BitVec.ofNat 64 k.val - b).toNat < bs.size := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans k.isLt hsz)]
        exact k.isLt
      have hst : stack e (b + BitVec.ofNat 64 k.val) := by
        rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hstackIn (off + j) (by omega)
      exact hno _ hst hk)]
    exact (hb k).2
  have hFetchE : ∀ (sc : Cpu) (off : Nat) (ins : Instr),
      bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase sc.mem →
      sc.rip = cExecBase + BitVec.ofNat 64 off →
      cExecInstrAt disp1 disp2 off = some ins →
      off + ins.len ≤ (cExecLinkedBytes disp1 disp2).size →
      fetchE sc = some ins := by
    intro sc off ins hld hrip hi hlen
    have h := fetchAt_of_loaded (cExecLinkedBytes disp1 disp2) (cExecInstrAt disp1 disp2)
      cExecBase sc off ins hld hrip hi hlen (by rw [cExecLinkedBytes_size] at hlen; omega)
    simp [fetchE, cExecCombinedFetch, Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.combinedFetch, h]
  have hFetchC1 : ∀ (sc : Cpu) (ins : Instr),
      fetchAt c1Bytes c1InstrAt c1Base sc = some ins → fetchE sc = some ins := by
    intro sc ins hf
    have hmemC : (sc.rip - c1Base).toNat < c1Bytes.size := by
      unfold fetchAt at hf; dsimp only at hf
      cases hi : c1InstrAt (sc.rip - c1Base).toNat with
      | none => rw [hi] at hf; cases hf
      | some ins' => exact c1InstrAt_lt hi
    have hncE : ¬((sc.rip - cExecBase).toNat < (cExecLinkedBytes disp1 disp2).size) := by
      rw [cExecLinkedBytes_size]; exact fun h => hdisjE1 sc.rip h hmemC
    have hnoneE : fetchAt (cExecLinkedBytes disp1 disp2) (cExecInstrAt disp1 disp2) cExecBase sc = none := by
      unfold fetchAt; dsimp only
      cases hi : cExecInstrAt disp1 disp2 (sc.rip - cExecBase).toNat with
      | none => rfl
      | some ins' => exact absurd (by rw [cExecLinkedBytes_size, ← cExecBytes_size]; exact cExecInstrAt_lt hi) hncE
    simp [fetchE, cExecCombinedFetch, Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.combinedFetch, hnoneE, hf]
  have hFetchC2 : ∀ (sc : Cpu) (ins : Instr),
      c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base sc = some ins → fetchE sc = some ins := by
    intro sc ins hf
    have hloc : (sc.rip - c2Base).toNat < c2Bytes.size ∨ (sc.rip - c3Base).toNat < c3Bytes.size := by
      unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch fetchAt at hf
      dsimp only at hf
      cases hi2 : c2InstrAt (sc.rip - c2Base).toNat with
      | some ins' => exact Or.inl (hc2Lt _ _ hi2)
      | none =>
        rw [hi2] at hf; dsimp only at hf
        cases hi3 : Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt (sc.rip - c3Base).toNat with
        | none => rw [hi3] at hf; cases hf
        | some ins' => exact Or.inr (c3InstrAt_lt hi3)
    have hncE : ¬((sc.rip - cExecBase).toNat < (cExecLinkedBytes disp1 disp2).size) := by
      rw [cExecLinkedBytes_size]
      intro h; rcases hloc with h2 | h3
      · exact hdisjE2 sc.rip h h2
      · exact hdisjE3 sc.rip h h3
    have hnc1 : ¬((sc.rip - c1Base).toNat < c1Bytes.size) := by
      intro h; rcases hloc with h2 | h3
      · exact hdisj12 sc.rip h h2
      · exact hdisj13 sc.rip h h3
    have hnoneE : fetchAt (cExecLinkedBytes disp1 disp2) (cExecInstrAt disp1 disp2) cExecBase sc = none := by
      unfold fetchAt; dsimp only
      cases hi : cExecInstrAt disp1 disp2 (sc.rip - cExecBase).toNat with
      | none => rfl
      | some ins' => exact absurd (by rw [cExecLinkedBytes_size, ← cExecBytes_size]; exact cExecInstrAt_lt hi) hncE
    have hnone1 : fetchAt c1Bytes c1InstrAt c1Base sc = none := by
      unfold fetchAt; dsimp only
      cases hi : c1InstrAt (sc.rip - c1Base).toNat with
      | none => rfl
      | some ins' => exact absurd (c1InstrAt_lt hi) hnc1
    simp [fetchE, cExecCombinedFetch, Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.combinedFetch, hnoneE, hnone1, hf]
  let ce0 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 40#64), 4⟩
  let ce4 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 0#64 }) (.reg .rdi false), 4⟩
  let ce8 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.reg .rsi false), 5⟩
  let ce13 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 16#64 }, 5⟩
  let ce18 : Instr := ⟨.call (.rel disp1), 5⟩
  let ce23 : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .rsp, disp := 16#64 }), 5⟩
  let ce28 : Instr := ⟨.bin .test .q (.reg .rax false) (.reg .rax false), 3⟩
  let ce31 : Instr := ⟨.jcc .ne 0x13#64, 2⟩
  let ce33 : Instr := ⟨.mov .q (.reg .rdi false) (.mem { base := some .rsp, disp := 0#64 }), 4⟩
  let ce37 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
  let ce42 : Instr := ⟨.call (.rel disp2), 5⟩
  let ce47 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 40#64), 4⟩
  let ce51 : Instr := ⟨.ret, 1⟩
  let ce52 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
  let ce57 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩
  let ce60 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
  let ce62 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 40#64), 4⟩
  let ce66 : Instr := ⟨.ret, 1⟩
  have hpc0 : s.rip = cExecBase + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : fetchE s = some ce0 := hFetchE s 0 ce0 hloadE hpc0 rfl (by rw [cExecLinkedBytes_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step ce0 s := ⟨_, rfl⟩
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrsp1, hother1⟩ := step_sub_rsp s 40#64 4 hlive (by decide)
  rw [← hs1_eq] at hlive1 hmem1 hrip1 hdf1 hrsp1 hother1
  have hpc1 : s1.rip = cExecBase + BitVec.ofNat 64 4 := by rw [hrip1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrsp1_eq : s1.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hrsp1, hrsp]; bv_omega
  have hloadE1 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s1.mem := by rw [hmem1]; exact hloadE
  have hf1 : fetchE s1 = some ce4 := hFetchE s1 4 ce4 hloadE1 hpc1 rfl (by rw [cExecLinkedBytes_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step ce4 s1 := ⟨_, rfl⟩
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hregs2⟩ := step_mov_store_rsp s1 0#64 .rdi 4 hlive1
  change s2 = X86.step ⟨.mov .q (.mem { base := some .rsp, disp := 0#64 }) (.reg .rdi false), 4⟩ s1 at hs2_eq
  rw [← hs2_eq] at hlive2 hmem2 hrip2 hdf2 hregs2
  have hpc2 : s2.rip = cExecBase + BitVec.ofNat 64 8 := by rw [hrip2, hpc1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem2' : s2.mem = s1.mem.writeN (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 8) (addr a.validator) 8 := by
    rw [hmem2, hrsp1_eq, hother1 .rdi (by decide), hrdi]; congr 1; bv_omega
  have hloadE2 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s2.mem := by
    rw [hmem2']; exact hmem_stack_preserve_E s1.mem 8 _ (by omega) hloadE1
  have hf2 : fetchE s2 = some ce8 := hFetchE s2 8 ce8 hloadE2 hpc2 rfl (by rw [cExecLinkedBytes_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step ce8 s2 := ⟨_, rfl⟩
  obtain ⟨hlive3, hmem3, hrip3, hdf3, hregs3⟩ := step_mov_store_rsp s2 8#64 .rsi 5 hlive2
  rw [← hs3_eq] at hlive3 hmem3 hrip3 hdf3 hregs3
  have hpc3 : s3.rip = cExecBase + BitVec.ofNat 64 13 := by rw [hrip3, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem3' : s3.mem = s2.mem.writeN (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 16) (e.cpu.regs.get .rsp - 24#64) 8 := by
    rw [hmem3, hregs2, hrsp1_eq, hother1 .rsi (by decide), hrsi]; congr 1; bv_omega
  have hloadE3 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s3.mem := by
    rw [hmem3']; exact hmem_stack_preserve_E s2.mem 16 _ (by omega) hloadE2
  have hf3 : fetchE s3 = some ce13 := hFetchE s3 13 ce13 hloadE3 hpc3 rfl (by rw [cExecLinkedBytes_size]; decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step ce13 s3 := ⟨_, rfl⟩
  obtain ⟨hlive4, hmem4, hrip4, hdf4, hrsi4, hother4⟩ := step_lea_rsi_rsp s3 16#64 5 hlive3
  rw [← hs4_eq] at hlive4 hmem4 hrip4 hdf4 hrsi4 hother4
  have hpc4 : s4.rip = cExecBase + BitVec.ofNat 64 18 := by rw [hrip4, hpc3, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
    rw [hother4 .rsp (by decide), hregs3, hregs2, hrsp1_eq]
  have hrsi4_eq : s4.regs.get .rsi = e.cpu.regs.get .rsp - 88#64 := by
    rw [hrsi4, hregs3, hregs2, hrsp1_eq]; bv_omega
  have hloadE4 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s4.mem := by rw [hmem4]; exact hloadE3
  have hf4 : fetchE s4 = some ce18 := hFetchE s4 18 ce18 hloadE4 hpc4 rfl (by rw [cExecLinkedBytes_size]; simp [ce18])
  have hcanon1 : canonical (s4.rip + 5#64 + disp1) = true := by
    have ht : s4.rip + 5#64 + disp1 = c1Base := by rw [hpc4]; dsimp only [disp1]; bv_omega
    have hc := bytesLoaded_canonical_at hload1 0 (by rw [c1Bytes_size]; omega)
    rw [show c1Base + BitVec.ofNat 64 0 = c1Base from BitVec.add_zero c1Base] at hc
    rw [ht]; exact hc
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step ce18 s4 := ⟨_, rfl⟩
  obtain ⟨hlive5, hmem5, hrip5, hdf5, hrsp5, hother5⟩ := step_call_rel s4 disp1 hlive4 hcanon1
  rw [← hs5_eq] at hlive5 hmem5 hrip5 hdf5 hrsp5 hother5
  have hpc5 : s5.rip = c1Base := by rw [hrip5, hpc4]; dsimp only [disp1]; bv_omega
  have hrsp5_eq : s5.regs.get .rsp = e.cpu.regs.get .rsp - 112#64 := by rw [hrsp5, hrsp4]; bv_omega
  have hrdi5 : s5.regs.get .rdi = addr a.validator := by
    rw [hother5 .rdi (by decide), hother4 .rdi (by decide), hregs3, hregs2, hother1 .rdi (by decide), hrdi]
  have hrsi5 : s5.regs.get .rsi = e.cpu.regs.get .rsp - 88#64 := by
    rw [hother5 .rsi (by decide), hrsi4_eq]
  have hmem5' : s5.mem = s4.mem.writeN (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 0) (cExecBase + 23#64) 8 := by
    rw [hmem5, hrsp4, hpc4]
    have ha1 : e.cpu.regs.get .rsp - 104#64 - 8#64 = e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 0 := by bv_omega
    have ha2 : cExecBase + BitVec.ofNat 64 18 + 5#64 = cExecBase + 23#64 := by bv_omega
    rw [ha1, ha2]
  have hs5_mem_noStack : ∀ p, ¬stack e p → s5.mem.read p = s.mem.read p := by
    intro p hp
    have hnot : ∀ (off : Nat), off + 8 ≤ 120 → ∀ j < 8,
        p ≠ e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
      intro off hoff j hj heq
      apply hp; rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hstackIn (off + j) (by omega)
    rw [hmem5', writeN_read_outside _ _ _ _ 8 (hnot 0 (by omega)), hmem4,
      hmem3', writeN_read_outside _ _ _ _ 8 (hnot 16 (by omega)),
      hmem2', writeN_read_outside _ _ _ _ 8 (hnot 8 (by omega)), hmem1]
  have hs5_read_val48 : s5.mem.read (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
    have hv48 : Within a.validator 128 (addr (a.validator + 48)) := by
      simpa using addr_add_within_lt a.validator 128 48 hfitVal (by omega) 0 (by omega)
    rw [hs5_mem_noStack _ (fun hst => hstack_no_read _ hst hv48), hvalRead _ hv48]
  have hloadE5 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s5.mem := by
    rw [hmem5']; exact hmem_stack_preserve_E s4.mem 0 _ (by omega) hloadE4
  have hload1_5 : bytesLoaded c1Bytes c1Base s5.mem := by
    rw [hmem5', hmem4, hmem3', hmem2', hmem1]
    exact hmem_stack_preserve_bs c1Bytes c1Base _ 0 _ hstack_no_c1 (by omega) (by decide)
      (hmem_stack_preserve_bs c1Bytes c1Base _ 16 _ hstack_no_c1 (by omega) (by decide)
        (hmem_stack_preserve_bs c1Bytes c1Base _ 8 _ hstack_no_c1 (by omega) (by decide) hload1))
  have hload2_5 : bytesLoaded c2Bytes c2Base s5.mem := by
    rw [hmem5', hmem4, hmem3', hmem2', hmem1]
    exact hmem_stack_preserve_bs c2Bytes c2Base _ 0 _ hstack_no_c2 (by omega) hc2Size_lt
      (hmem_stack_preserve_bs c2Bytes c2Base _ 16 _ hstack_no_c2 (by omega) hc2Size_lt
        (hmem_stack_preserve_bs c2Bytes c2Base _ 8 _ hstack_no_c2 (by omega) hc2Size_lt hload2))
  have hload3_5 : bytesLoaded c3Bytes c3Base s5.mem := by
    rw [hmem5', hmem4, hmem3', hmem2', hmem1]
    exact hmem_stack_preserve_bs c3Bytes c3Base _ 0 _ hstack_no_c3 (by omega) (by decide)
      (hmem_stack_preserve_bs c3Bytes c3Base _ 16 _ hstack_no_c3 (by omega) (by decide)
        (hmem_stack_preserve_bs c3Bytes c3Base _ 8 _ hstack_no_c3 (by omega) (by decide) hload3))
  -- Callee 1 (`lantern_has_eth1_withdrawal_credential`)
  let tmpOut : Nat := (e.cpu.regs.get .rsp - 88#64).toNat
  have htmpOut_addr : addr tmpOut = e.cpu.regs.get .rsp - 88#64 := by
    apply BitVec.eq_of_toNat_eq; simp [addr, tmpOut]
  have htmpOut_fit : Fits tmpOut 8 := by
    unfold Fits tmpOut
    rw [val_sub_88_eq,
      val_sub_112_add_off_toNat _ hrsp0_ge 24 (by omega)]
    omega
  have htmpOut_8 : tmpOut % 8 = 0 := by
    have ha := hBaseAdm.aligned
    unfold tmpOut
    rw [val_sub_88_eq,
      val_sub_112_add_off_toNat _ hrsp0_ge 24 (by omega)]
    omega
  have htmpOut_in : ∀ j < 8, stack e (addr tmpOut + BitVec.ofNat 64 j) := by
    intro j hj
    rw [htmpOut_addr, val_sub_88_eq,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hstackIn (24 + j) (by omega)
  have htmpOut_sub : ∀ p, Within tmpOut 8 p → stack e p := by
    intro p hp
    have hpeq : addr tmpOut + BitVec.ofNat 64 (p.toNat - tmpOut) = p := by
      apply BitVec.eq_of_toNat_eq; unfold Within at hp; unfold addr
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htmpOut_fit; omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [← hpeq]; exact htmpOut_in (p.toNat - tmpOut) (by unfold Within at hp; omega)
  have htmpOut_apart : Apart tmpOut 8 a.validator 128 := by
    unfold Apart
    by_cases h1 : tmpOut + 8 ≤ a.validator
    · exact Or.inl h1
    · by_cases h2 : a.validator + 128 ≤ tmpOut
      · exact Or.inr h2
      · exfalso
        by_cases hle : tmpOut ≤ a.validator
        · exact hstack_no_read (addr a.validator) (htmpOut_sub _ (by
            unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitVal; omega)]; omega))
            (by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitVal; omega)]; omega)
        · exact hstack_no_read (addr tmpOut) (htmpOut_sub _ (by
            unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htmpOut_fit; omega)]; omega))
            (by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htmpOut_fit; omega)]; omega)
  have hc1Stack_sub : ∀ p, (p - (s5.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 → stack e p := by
    intro p hp
    rw [hrsp5_eq] at hp
    have hlow : e.cpu.regs.get .rsp - 112#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 112#64 := val_sub112_add8_sub8 _
    rw [hlow] at hp
    unfold stack stackLow; rw [hb120]
    have hlow2 : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 120 = e.cpu.regs.get .rsp - 112#64 := val_add8_sub120 _
    rw [hlow2]; omega
  let eC1 : Contract.Env :=
    { base := c1Base
      textSize := c1Bytes.size
      fetch := fetchAt c1Bytes c1InstrAt c1Base
      loaded := bytesLoaded c1Bytes c1Base
      valid := True
      calleeName := e.calleeName
      cpu := s5
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  let c1Args : HasEth1WithdrawalCredential.Args := ⟨a.validator, tmpOut⟩
  have hc1Ent : HasEth1WithdrawalCredential.spec.entry s5.mem.read c1Args :=
    ⟨hval8, hfitVal, htmpOut_8, htmpOut_fit, htmpOut_apart⟩
  have hcanonC1Ret : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
    have hret_eq : s5.mem.readSize .q (s5.regs.get .rsp) = cExecBase + 23#64 := by
      rw [hrsp5_eq, hmem5', BitVec.add_zero]
      exact readSize_q_writeN_self _ _ _ (by unfold Fits; rw [val_sub_112_add_toNat _ hrsp0_ge]; omega)
    rw [hret_eq]
    have h23 : cExecBase + 23#64 = cExecBase + BitVec.ofNat 64 23 := rfl
    rw [h23]
    exact bytesLoaded_canonical_at hloadE4 23 (by rw [cExecLinkedBytes_size]; omega)
  have hc1Adm : Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.machine.admissible
      eC1 s5.mem.read c1Args := by
    refine ⟨⟨⟨none, .mainnet, some .capella, 0⟩, by decide, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := hload1_5
        live := hlive5
        pc := by simpa [eC1] using hpc5
        memory := fun _ => rfl
        argCount := by simp [HasEth1WithdrawalCredential.argsList]
        argFit := by
          intro x hx
          simp only [c1Args, HasEth1WithdrawalCredential.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · unfold Fits at hfitVal; omega
          · unfold Fits at htmpOut_fit; omega
        argValues := by
          intro i hi
          match i with
          | 0 => simpa [eC1, c1Args, HasEth1WithdrawalCredential.argsList, sysvArgRegs] using hrdi5
          | 1 => simpa [eC1, c1Args, HasEth1WithdrawalCredential.argsList, sysvArgRegs, htmpOut_addr] using hrsi5
          | _ + 2 => change _ < 2 at hi; omega
        direction := by rw [hdf5, hdf4, hdf3, hdf2, hdf1, hdf]
        aligned := by rw [hrsp5_eq]; exact val_sub_112_aligned _ hrsp0_ge hBaseAdm.aligned
        stackFits := by rw [hrsp5_eq]; exact val_sub_112_stackFits _ hrsp0_ge hrsp0_le
        returnCanonical := hcanonC1Ret
        stackApart := fun p hp => by
          have hp' := hc1Stack_sub p hp
          refine ⟨fun hc => hstack_no_c1 p hp' hc, hstack_no_read p hp', fun hw => ?_⟩
          change Within tmpOut 8 p at hw
          change (p - (s5.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
          rw [hrsp5_eq, val_sub112_add8_sub8] at hp
          have hlt : p.toNat < (e.cpu.regs.get .rsp).toNat - 104 :=
            lt_sub_104_of_sub_112 p (e.cpu.regs.get .rsp) hrsp0_ge hp
          unfold Within at hw
          have htmp : tmpOut = (e.cpu.regs.get .rsp).toNat - 88 := by
            unfold tmpOut; exact val_sub_88_toNat _ (by omega)
          omega
        dataApart := fun p hp hc => hstack_no_c1 p (htmpOut_sub p hp) hc
        codePerm := fun p hc => ⟨(hAuth1 p hc).1, (hAuth1 p hc).2.1⟩
        stackPerm := fun p hp => hBaseAdm.stackPerm p (hc1Stack_sub p hp)
        readPerm := fun p hp => hBaseAdm.readPerm p (Or.inl hp)
        writePerm := fun p hp => hBaseAdm.stackPerm p (htmpOut_sub p hp) }
  obtain ⟨⟨fc1, runC1, trC1, hrunC1, hclC1, rfl⟩, hForallC1⟩ :=
    Lantern.X86_64.lantern_has_eth1_withdrawal_credential.equal eC1 s5.mem.read c1Args hc1Ent hc1Adm
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 fc1 (project eC1 fc1 trC1) ⟨trC1, hrunC1, hclC1, rfl⟩
  have hdisjOut1 : ∀ k < 15, ¬Within tmpOut 8 (c1Base + BitVec.ofNat 64 k) :=
    fun k hk hw => hstack_no_c1 _ (htmpOut_sub _ hw) (by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      exact hk)
  have hdisjStack1 : ∀ j < 8, ¬Within tmpOut 8 (s5.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    rw [hrsp5_eq] at hw
    unfold Within at hw
    have htoNat : (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 j).toNat =
        (e.cpu.regs.get .rsp).toNat - 112 + j := val_sub_112_add_off_toNat _ hrsp0_ge j (by omega)
    rw [htoNat] at hw
    have htmp : tmpOut = (e.cpu.regs.get .rsp).toNat - 88 := by unfold tmpOut; exact val_sub_88_toNat _ (by omega)
    omega
  obtain ⟨hfc1_live, hlenC1, hreadsC1, hwritesC1, hnocallC1, _⟩ :=
    eth1_trace_info hload1_5 hlive5 hpc5 (by rw [hrsi5, htmpOut_addr]) htmpOut_fit hdisjOut1
      hdisjStack1 hcanonC1Ret hrunC1 hclC1
  have hfc1_rip : fc1.rip = cExecBase + 23#64 := by
    have h1 := hRetC1.1
    have hr : s5.mem.readSize .q (s5.regs.get .rsp) = cExecBase + 23#64 := by
      rw [hrsp5_eq, hmem5', BitVec.add_zero]
      exact readSize_q_writeN_self _ _ _ (by unfold Fits; rw [val_sub_112_add_toNat _ hrsp0_ge]; omega)
    rw [h1, hr]
  have hfc1_rsp : fc1.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
    have h1 := hRetC1.2.1
    change fc1.regs.get .rsp = s5.regs.get .rsp + 8 at h1
    rw [h1, hrsp5_eq]; bv_omega
  have hfc1_df : fc1.flags.df = false := hRetC1.2.2.2
  have hfc1_mem_outside : ∀ p, ¬Within tmpOut 8 p → ¬stack eC1 p → fc1.mem.read p = s5.mem.read p :=
    fun p hnw hnst => hGC1.unchanged p hnw (fun h => h) hnst
  have hfc1_mem_noStack : ∀ p, ¬stack e p → fc1.mem.read p = s.mem.read p :=
    fun p hnst => (hfc1_mem_outside p (fun hw => hnst (htmpOut_sub p hw))
      (fun hs => hnst (hc1Stack_sub p hs))).trans (hs5_mem_noStack p hnst)
  have hfc1_preserve_loaded : ∀ (bs : ByteArray) (b : Val),
      (∀ p, stack e p → ¬((p - b).toNat < bs.size)) →
      bs.size < 2 ^ 64 →
      bytesLoaded bs b s5.mem → bytesLoaded bs b fc1.mem := by
    intro bs b hno hsz ⟨hfit, hb⟩
    refine ⟨hfit, fun k => ⟨(hb k).1, ?_⟩⟩
    have hnot : ¬stack e (b + BitVec.ofNat 64 k.val) := by
      intro hst
      apply hno _ hst
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans k.isLt hsz)]
      exact k.isLt
    rw [hfc1_mem_outside _ (fun hw => hnot (htmpOut_sub _ hw)) (fun hs => hnot (hc1Stack_sub _ hs))]
    exact (hb k).2
  have hloadE_fc1 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase fc1.mem :=
    hfc1_preserve_loaded (cExecLinkedBytes disp1 disp2) cExecBase
      (fun p hp hc => hstack_no_cE p hp (by rwa [cExecLinkedBytes_size] at hc))
      (by rw [cExecLinkedBytes_size]; omega) hloadE5
  have hload2_fc1 : bytesLoaded c2Bytes c2Base fc1.mem :=
    hfc1_preserve_loaded c2Bytes c2Base hstack_no_c2 hc2Size_lt hload2_5
  have hload3_fc1 : bytesLoaded c3Bytes c3Base fc1.mem :=
    hfc1_preserve_loaded c3Bytes c3Base hstack_no_c3 (by decide) hload3_5
  have hfc1_not_stack1 : ∀ (off : Nat), 8 ≤ off → off < 120 →
      ¬stack eC1 (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 off) := by
    intro off hge hlt hst
    unfold stack stackLow at hst; dsimp only [eC1] at hst; rw [hrsp5_eq] at hst
    have hlow : e.cpu.regs.get .rsp - 112#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 112#64 := val_sub112_add8_sub8 _
    rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)] at hst
    omega
  have hfc1_slot8_pt : ∀ j < 8,
      fc1.mem.read (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 (8 + j)) =
        s2.mem.read (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 (8 + j)) := by
    intro j hj
    rw [hfc1_mem_outside _ (fun hw => by
      unfold Within at hw
      rw [val_sub_112_add_off_toNat _ hrsp0_ge (8 + j) (by omega)] at hw
      have htmp : tmpOut = (e.cpu.regs.get .rsp).toNat - 88 := by unfold tmpOut; exact val_sub_88_toNat _ (by omega)
      omega) (hfc1_not_stack1 (8 + j) (by omega) (by omega))]
    rw [hmem5', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      rw [BitVec.add_zero] at heq
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 112#64)).mp heq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at h1; omega)]
    rw [hmem4, hmem3', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 112#64)).mp heq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 + k < 2 ^ 64)] at h1; omega)]
  have hfc1_slot8 : fc1.mem.readSize .q (fc1.regs.get .rsp) = addr a.validator := by
    have haddr : fc1.regs.get .rsp = e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 8 := by
      rw [hfc1_rsp]; exact val_sub104_eq _
    rw [haddr]
    have hbytes : ∀ j < 8, fc1.mem.read (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 j) =
        s2.mem.read (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 j) := by
      intro j hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hfc1_slot8_pt j hj
    rw [readSize_q_eq_of_bytes _ _ _ hbytes, hmem2']
    exact readSize_q_writeN_self _ _ _ (by unfold Fits; rw [val_sub_112_add_off_toNat _ hrsp0_ge 8 (by omega)]; omega)
  have hfc1_slot16_pt : ∀ j < 8,
      fc1.mem.read (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 (16 + j)) =
        s3.mem.read (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 (16 + j)) := by
    intro j hj
    rw [hfc1_mem_outside _ (fun hw => by
      unfold Within at hw
      rw [val_sub_112_add_off_toNat _ hrsp0_ge (16 + j) (by omega)] at hw
      have htmp : tmpOut = (e.cpu.regs.get .rsp).toNat - 88 := by unfold tmpOut; exact val_sub_88_toNat _ (by omega)
      omega) (hfc1_not_stack1 (16 + j) (by omega) (by omega))]
    rw [hmem5', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      rw [BitVec.add_zero] at heq
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 112#64)).mp heq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at h1; omega)]
    rw [hmem4]
  have hfc1_slot16 : fc1.mem.readSize .q (fc1.regs.get .rsp + 8#64) = e.cpu.regs.get .rsp - 24#64 := by
    have haddr : fc1.regs.get .rsp + 8#64 = e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 16 := by
      rw [hfc1_rsp]; exact val_sub104_add8 _
    rw [haddr]
    have hbytes : ∀ j < 8, fc1.mem.read (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 j) =
        s3.mem.read (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 j) := by
      intro j hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hfc1_slot16_pt j hj
    rw [readSize_q_eq_of_bytes _ _ _ hbytes, hmem3']
    exact readSize_q_writeN_self _ _ _ (by unfold Fits; rw [val_sub_112_add_off_toNat _ hrsp0_ge 16 (by omega)]; omega)
  have hfc1_callerRet_pt : ∀ j < 8,
      fc1.mem.read (e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j) =
        s.mem.read (e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j) := by
    intro j hj
    have h48 : e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j =
        e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 (48 + j) := val_sub64_addj_eq _ _
    rw [h48]
    rw [hfc1_mem_outside _ (fun hw => by
      unfold Within at hw
      rw [val_sub_112_add_off_toNat _ hrsp0_ge (48 + j) (by omega)] at hw
      have htmp : tmpOut = (e.cpu.regs.get .rsp).toNat - 88 := by unfold tmpOut; exact val_sub_88_toNat _ (by omega)
      omega) (hfc1_not_stack1 (48 + j) (by omega) (by omega))]
    rw [hmem5', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      rw [BitVec.add_zero] at heq
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 112#64)).mp heq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at h1; omega)]
    rw [hmem4, hmem3', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 112#64)).mp heq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 + k < 2 ^ 64)] at h1; omega)]
    rw [hmem2', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 112#64)).mp heq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 + k < 2 ^ 64)] at h1; omega)]
    rw [hmem1]
  -- Step 5..7: ce23, ce28, ce31
  have hf5 : fetchE fc1 = some ce23 := hFetchE fc1 23 ce23 hloadE_fc1 hfc1_rip rfl (by rw [cExecLinkedBytes_size]; decide)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step ce23 fc1 := ⟨_, rfl⟩
  obtain ⟨hlive6, hmem6, hrip6, hdf6, hrax6, hother6⟩ := step_mov_load_reg fc1 .rax .rsp 16#64 5 hfc1_live
  rw [← hs6_eq] at hlive6 hmem6 hrip6 hdf6 hrax6 hother6
  have hpc6 : s6.rip = cExecBase + BitVec.ofNat 64 28 := by rw [hrip6, hfc1_rip, BitVec.add_assoc]; rfl
  have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hother6 .rsp (by decide), hfc1_rsp]
  have heth1_eq : HasEth1WithdrawalCredential.hasEth1Bool s5.mem.read c1Args =
      HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ := by
    simp only [HasEth1WithdrawalCredential.hasEth1Bool_eq, c1Args, hs5_read_val48]
  have hrax6_val : s6.regs.get .rax =
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1#64 else 0#64) := by
    have hHold : HoldsU64 fc1.mem.read tmpOut
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1 else 0) := by
      rw [← heth1_eq]; exact hGC1.result.2
    have haddr : fc1.regs.get .rsp + 16#64 = addr tmpOut := by
      rw [hfc1_rsp, htmpOut_addr]; exact val_sub104_add16_eq _
    rw [hrax6, haddr, readSize_q_eq_ofNat_u64At fc1.mem fc1.mem.read tmpOut (fun _ => rfl) htmpOut_fit,
      hHold.2]
    cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> rfl
  have hloadE6 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s6.mem := by rw [hmem6]; exact hloadE_fc1
  have hf6 : fetchE s6 = some ce28 := hFetchE s6 28 ce28 hloadE6 hpc6 rfl (by rw [cExecLinkedBytes_size]; decide)
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step ce28 s6 := ⟨_, rfl⟩
  obtain ⟨hlive7, hmem7, hrip7, hdf7, hzf7, hregs7⟩ := step_test_rax s6 hlive6
  rw [← hs7_eq] at hlive7 hmem7 hrip7 hdf7 hzf7 hregs7
  have hpc7 : s7.rip = cExecBase + BitVec.ofNat 64 31 := by rw [hrip7, hpc6, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hloadE7 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s7.mem := by rw [hmem7]; exact hloadE6
  have hf7 : fetchE s7 = some ce31 := hFetchE s7 31 ce31 hloadE7 hpc7 rfl (by rw [cExecLinkedBytes_size]; decide)
  have hcanon52 : canonical (s7.rip + 2#64 + 0x13#64) = true := by
    have ht : s7.rip + 2#64 + 0x13#64 = cExecBase + BitVec.ofNat 64 52 := by
      rw [hpc7, BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [ht]; exact bytesLoaded_canonical_at hloadE7 52 (by rw [cExecLinkedBytes_size]; omega)
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = X86.step ce31 s7 := ⟨_, rfl⟩
  obtain ⟨hlive8, hmem8, hrip8, hdf8, hregs8⟩ := step_jcc_ne_19 s7 hlive7 hcanon52
  rw [← hs8_eq] at hlive8 hmem8 hrip8 hdf8 hregs8
  have hmem8_fc1 : s8.mem = fc1.mem := hmem8.trans (hmem7.trans hmem6)
  have hrsp8 : s8.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hregs8, hregs7, hrsp6]
  have hdf8_eq : s8.flags.df = false := by rw [hdf8, hdf7, hdf6, hfc1_df]
  have hloadE8 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s8.mem := by rw [hmem8_fc1]; exact hloadE_fc1
  -- Common prefix observation
  have hrunC1_lifted : Run fetchE s5 trC1 fc1 := run_mono hFetchC1 hrunC1
  have hC1_dataR : dataBytes e false (observe s5 (trC1.map Prod.snd)) =
      [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (code e p)) := by
    unfold dataBytes; rw [hreadsC1]
    have hrdi5' : s5.regs.get .rdi + 48#64 = addr (a.validator + 48) := by
      rw [hrdi5, addr_add_nat a.validator 48 (by unfold Fits at hfitVal; omega)]
    have hrsp5_in : ∀ j < 8, stack e (s5.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj; rw [hrsp5_eq]; exact hstackIn j (by omega)
    have hret_empty : (((⟨false, s5.regs.get .rsp, 8⟩ : DataAccess).addresses).filter
        fun p => !decide (stack e p) && !decide (code e p)) = [] := by
      simpa using filter_stack_addresses_nil e [⟨false, s5.regs.get .rsp, 8⟩] (fun d hd j hj => by
        simp only [List.mem_singleton] at hd; subst hd; exact hrsp5_in j hj)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
      hret_empty, List.append_nil]
    simp [DataAccess.addresses, hrdi5']
  have hC1_dataW : dataBytes e true (observe s5 (trC1.map Prod.snd)) = [] := by
    unfold dataBytes; rw [hwritesC1]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
      List.filter_eq_nil_iff, List.mem_map, List.mem_range]
    rintro p ⟨j, hj, rfl⟩
    rw [hrsi5, ← htmpOut_addr]
    simp [htmpOut_in j hj]
  have hC1_calls : calls e (observe s5 (trC1.map Prod.snd)) = [] :=
    calls_eq_nil_of_no_call e _ hnocallC1
  let obsPre := [(s, ce0), (s1, ce4), (s2, ce8), (s3, ce13), (s4, ce18)]
  have hPre_acc : accessList obsPre =
      [⟨true, s1.regs.get .rsp + 0#64, 8⟩, ⟨true, s2.regs.get .rsp + 8#64, 8⟩,
       ⟨true, s4.regs.get .rsp - 8#64, 8⟩] := by
    dsimp only [obsPre, ce0, ce4, ce8, ce13, ce18]
    simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have hPre_dataR : dataBytes e false obsPre = [] := by
    unfold dataBytes; rw [hPre_acc]; rfl
  have hPre_dataW : dataBytes e true obsPre = [] := by
    have hflt : (accessList obsPre).filter (·.write == true) =
        [⟨true, s1.regs.get .rsp + 0#64, 8⟩, ⟨true, s2.regs.get .rsp + 8#64, 8⟩,
         ⟨true, s4.regs.get .rsp - 8#64, 8⟩] := by rw [hPre_acc]; rfl
    unfold dataBytes; rw [hflt]
    apply filter_stack_addresses_nil
    intro d hd j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · dsimp only at hj; rw [BitVec.add_zero, hrsp1_eq, val_sub104_addj_eq]
      exact hstackIn (8 + j) (by omega)
    · dsimp only at hj; rw [hregs2, hrsp1_eq, val_sub104_add8_addj_eq]
      exact hstackIn (16 + j) (by omega)
    · dsimp only at hj; rw [hrsp4, val_sub104_sub8_addj_eq]
      exact hstackIn j (by omega)
  have hPre_calls : calls e obsPre = ["lantern_has_eth1_withdrawal_credential"] := by
    simp only [obsPre, calls, List.filterMap_cons, List.filterMap_nil, callName]
    have ht : s4.rip + BitVec.ofNat 64 5 + disp1 = c1Base := by rw [hpc4]; exact bitvec_exec_call1 cExecBase c1Base
    change [e.calleeName (s4.rip + BitVec.ofNat 64 5 + disp1)] = _
    rw [ht, hc1Name]
  by_cases heth1 : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true
  · -- True branch (`ce52, ce57, ce60, ce62, ce66`)
    have hzf7_false : s7.flags.zf = false := by
      rw [hzf7, hrax6_val, heth1]; decide
    have hpc8 : s8.rip = cExecBase + BitVec.ofNat 64 52 := by
      rw [hrip8, hzf7_false]; simp [hpc7, BitVec.add_assoc]
    have hf8 : fetchE s8 = some ce52 := hFetchE s8 52 ce52 hloadE8 hpc8 rfl (by rw [cExecLinkedBytes_size]; decide)
    obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = X86.step ce52 s8 := ⟨_, rfl⟩
    obtain ⟨hlive9, hmem9, hrip9, hdf9, hrsi9, hother9⟩ := step_mov_load_reg s8 .rsi .rsp 8#64 5 hlive8
    rw [← hs9_eq] at hlive9 hmem9 hrip9 hdf9 hrsi9 hother9
    have hpc9 : s9.rip = cExecBase + BitVec.ofNat 64 57 := by rw [hrip9, hpc8, BitVec.add_assoc]; rfl
    have hrsp9 : s9.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hother9 .rsp (by decide), hrsp8]
    have hrsi9_eq : s9.regs.get .rsi = e.cpu.regs.get .rsp - 24#64 := by
      rw [hrsi9, hrsp8, hmem8_fc1, ← hfc1_rsp, hfc1_slot16]
    have hloadE9 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s9.mem := by rw [hmem9]; exact hloadE8
    have hf9 : fetchE s9 = some ce57 := hFetchE s9 57 ce57 hloadE9 hpc9 rfl (by rw [cExecLinkedBytes_size]; decide)
    obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = X86.step ce57 s9 := ⟨_, rfl⟩
    dsimp only [ce57] at hs10_eq
    obtain ⟨hlive10, hmem10, hrip10, hdf10, hregs10⟩ := step_mov_store_reg0 s9 .rsi .rax 3 hlive9
    rw [← hs10_eq] at hlive10 hmem10 hrip10 hdf10 hregs10
    have hpc10 : s10.rip = cExecBase + BitVec.ofNat 64 60 := by rw [hrip10, hpc9, BitVec.add_assoc]; rfl
    have hmem10' : s10.mem = s9.mem.writeN (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 88) (s9.regs.get .rax) 8 := by
      rw [hmem10, hrsi9_eq, val_sub24_eq_sub112_88]
    have hloadE10 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s10.mem := by
      rw [hmem10']; exact hmem_stack_preserve_E s9.mem 88 _ (by omega) hloadE9
    have hf10 : fetchE s10 = some ce60 := hFetchE s10 60 ce60 hloadE10 hpc10 rfl (by rw [cExecLinkedBytes_size]; decide)
    obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = X86.step ce60 s10 := ⟨_, rfl⟩
    obtain ⟨hlive11, hmem11, hrip11, hdf11, _, hother11⟩ := step_xor_self_d s10 .rax hlive10
    rw [← hs11_eq] at hlive11 hmem11 hrip11 hdf11 hother11
    have hpc11 : s11.rip = cExecBase + BitVec.ofNat 64 62 := by rw [hrip11, hpc10, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrsp11 : s11.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
      rw [hother11 .rsp (by decide), hregs10, hrsp9]
    have hloadE11 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s11.mem := by rw [hmem11]; exact hloadE10
    have hf11 : fetchE s11 = some ce62 := hFetchE s11 62 ce62 hloadE11 hpc11 rfl (by rw [cExecLinkedBytes_size]; decide)
    obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = X86.step ce62 s11 := ⟨_, rfl⟩
    obtain ⟨hlive12, hmem12, hrip12, hdf12, hrsp12, hother12⟩ := step_add_rsp s11 40#64 4 hlive11 (by decide)
    rw [← hs12_eq] at hlive12 hmem12 hrip12 hdf12 hrsp12 hother12
    have hpc12 : s12.rip = cExecBase + BitVec.ofNat 64 66 := by rw [hrip12, hpc11, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrsp12_eq : s12.regs.get .rsp = e.cpu.regs.get .rsp - 64#64 := by rw [hrsp12, hrsp11]; exact val_sub104_sub40 _
    have hloadE12 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s12.mem := by rw [hmem12]; exact hloadE11
    have hf12 : fetchE s12 = some ce66 := hFetchE s12 66 ce66 hloadE12 hpc12 rfl (by rw [cExecLinkedBytes_size]; decide)
    have hcanon12 : canonical (s12.mem.readSize .q (s12.regs.get .rsp)) = true := by
      have hm12 : s12.mem = fc1.mem.writeN (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 88) (s9.regs.get .rax) 8 := by
        rw [hmem12, hmem11, hmem10', hmem9, hmem8_fc1]
      rw [hm12, hrsp12_eq]
      have hbytes : ∀ j < 8,
          (fc1.mem.writeN (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 88) (s9.regs.get .rax) 8).read
            (e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j) =
          s.mem.read (e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j) := by
        intro j hj
        rw [writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
          have h48 : e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j =
              e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 (48 + j) := val_sub64_addj_eq _ _
          rw [h48, BitVec.add_assoc, ← BitVec.ofNat_add] at heq
          have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 112#64)).mp heq)
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 88 + k < 2 ^ 64)] at h1; omega)]
        exact hfc1_callerRet_pt j hj
      rw [readSize_q_eq_of_bytes _ s.mem _ hbytes, ← hrsp]
      exact hcanonRet
    obtain ⟨f12, hf12_eq⟩ : ∃ f12, f12 = X86.step ce66 s12 := ⟨_, rfl⟩
    let trTail : List (Val × Instr) :=
      [(fc1.rip, ce23), (s6.rip, ce28), (s7.rip, ce31), (s8.rip, ce52),
       (s9.rip, ce57), (s10.rip, ce60), (s11.rip, ce62), (s12.rip, ce66)]
    have hrunTail : Run fetchE fc1 trTail f12 :=
      .step hfc1_live hf5 (hs6_eq ▸
        .step hlive6 hf6 (hs7_eq ▸
          .step hlive7 hf7 (hs8_eq ▸
            .step hlive8 hf8 (hs9_eq ▸
              .step hlive9 hf9 (hs10_eq ▸
                .step hlive10 hf10 (hs11_eq ▸
                  .step hlive11 hf11 (hs12_eq ▸
                    .step hlive12 hf12 (hf12_eq ▸ .nil _))))))))
    have hclTail : closes 0 trTail = true := by
      dsimp only [trTail]
      rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl)]
      rfl
    let tr' : List (Val × Instr) :=
      (s.rip, ce0) :: (s1.rip, ce4) :: (s2.rip, ce8) :: (s3.rip, ce13) ::
      (s4.rip, ce18) :: (trC1 ++ trTail)
    have hrun1_step : Run fetchE s5 (trC1 ++ trTail) f12 :=
      run_append hrunC1_lifted hrunTail
    have hrun' : Run fetchE s tr' f12 :=
      .step hlive hf0 (hs1_eq ▸
        .step hlive1 hf1 (hs2_eq ▸
          .step hlive2 hf2 (hs3_eq ▸
            .step hlive3 hf3 (hs4_eq ▸
              .step hlive4 hf4 (hs5_eq ▸ hrun1_step)))))
    have hcl' : closes 0 tr' = true := by
      dsimp only [tr']
      rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl)]
      exact closes_call_append (by rfl) (by rfl) hclC1 hclTail
    obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
    have htr_map : tr'.map Prod.snd =
        [ce0, ce4, ce8, ce13, ce18] ++ (trC1.map Prod.snd) ++ [ce23, ce28, ce31, ce52, ce57, ce60, ce62, ce66] := by
      simp [tr', trTail, List.map_append]
    let obsTail : List (Cpu × Instr) := [(fc1, ce23), (s6, ce28), (s7, ce31), (s8, ce52), (s9, ce57), (s10, ce60), (s11, ce62), (s12, ce66)]
    have hobs : observe s (tr'.map Prod.snd) =
        obsPre ++ observe s5 (trC1.map Prod.snd) ++ obsTail := by
      rw [htr_map, observe_append, observe_append, List.foldl_append]
      have hp1 : observe s [ce0, ce4, ce8, ce13, ce18] = obsPre := by
        rw [observe.eq_def]; dsimp only; rw [← hs1_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs2_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs3_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs4_eq]
        rw [observe.eq_def]; rfl
      have hfold_pre : ([ce0, ce4, ce8, ce13, ce18] : List Instr).foldl (fun st i => X86.step i st) s = s5 := by
        dsimp only [List.foldl]; rw [← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq]
      have hfold_c1 : (trC1.map Prod.snd).foldl (fun st i => X86.step i st) s5 = fc1 := run_foldl_eq hrunC1
      let fc1c : Cpu := fc1
      have hp2 : observe fc1c [ce23, ce28, ce31, ce52, ce57, ce60, ce62, ce66] = obsTail := by
        change observe fc1c [ce23, ce28, ce31, ce52, ce57, ce60, ce62, ce66] =
          [(fc1c, ce23), (s6, ce28), (s7, ce31), (s8, ce52), (s9, ce57), (s10, ce60), (s11, ce62), (s12, ce66)]
        rw [observe.eq_def]; dsimp only; rw [← hs6_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs7_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs8_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs9_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs10_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs11_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs12_eq]
        rw [observe.eq_def]; rfl
      rw [hp1, hfold_pre, hfold_c1]; exact congrArg (obsPre ++ observe s5 (trC1.map Prod.snd) ++ ·) hp2
    have hTail_acc : accessList obsTail =
        [⟨false, fc1.regs.get .rsp + 16#64, 8⟩, ⟨false, s8.regs.get .rsp + 8#64, 8⟩,
         ⟨true, s9.regs.get .rsi + 0#64, 8⟩, ⟨false, s12.regs.get .rsp, 8⟩] := by
      dsimp only [obsTail, ce23, ce28, ce31, ce52, ce57, ce60, ce62, ce66]
      simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
    have hTail_dataR : dataBytes e false obsTail = [] := by
      have hflt : (accessList obsTail).filter (·.write == false) =
          [⟨false, fc1.regs.get .rsp + 16#64, 8⟩, ⟨false, s8.regs.get .rsp + 8#64, 8⟩,
           ⟨false, s12.regs.get .rsp, 8⟩] := by rw [hTail_acc]; rfl
      unfold dataBytes; rw [hflt]
      apply filter_stack_addresses_nil
      intro d hd j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · dsimp only at hj; rw [hfc1_rsp, val_sub104_add16_addj_eq]
        exact hstackIn (24 + j) (by omega)
      · dsimp only at hj; rw [hrsp8, val_sub104_add8_addj_eq]
        exact hstackIn (16 + j) (by omega)
      · dsimp only at hj; rw [hrsp12_eq, val_sub64_addj_eq]
        exact hstackIn (48 + j) (by omega)
    have hTail_dataW : dataBytes e true obsTail = [] := by
      have hflt : (accessList obsTail).filter (·.write == true) = [⟨true, s9.regs.get .rsi + 0#64, 8⟩] := by
        rw [hTail_acc]; rfl
      unfold dataBytes; rw [hflt]
      apply filter_stack_addresses_nil
      intro d hd j hj
      simp only [List.mem_singleton] at hd; subst hd
      dsimp only at hj
      rw [BitVec.add_zero, hrsi9_eq, val_sub24_addj_88]
      exact hstackIn (88 + j) (by omega)
    have hTail_calls : calls e obsTail = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx
      dsimp only [obsTail] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hf12_eq]; exact (step_ret s12 hlive12 hcanon12).1
    · simp [tr', trTail, hlenC1, heth1]
    · rw [hobs, dataBytes_append, dataBytes_append, hPre_dataR, hC1_dataR, hTail_dataR, heth1]
      simp
    · rw [hobs, dataBytes_append, dataBytes_append, hPre_dataW, hC1_dataW, hTail_dataW]; rfl
    · rw [hobs, calls_append, calls_append, hPre_calls, hC1_calls, hTail_calls, heth1]
      simp
  · -- False branch (`ce33, ce37, ce42, c2, ce47, ce51`)
    have heth1_false : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = false :=
      Bool.eq_false_iff.mpr heth1
    have hzf7_true : s7.flags.zf = true := by
      rw [hzf7, hrax6_val, heth1_false]; decide
    have hpc8 : s8.rip = cExecBase + BitVec.ofNat 64 33 := by
      rw [hrip8, hzf7_true]; simp [hpc7, BitVec.add_assoc]
    have hf8 : fetchE s8 = some ce33 := hFetchE s8 33 ce33 hloadE8 hpc8 rfl (by rw [cExecLinkedBytes_size]; decide)
    obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = X86.step ce33 s8 := ⟨_, rfl⟩
    dsimp only [ce33] at hs9_eq
    obtain ⟨hlive9, hmem9, hrip9, hdf9, hrdi9, hother9⟩ := step_mov_load_reg s8 .rdi .rsp 0#64 4 hlive8
    rw [← hs9_eq] at hlive9 hmem9 hrip9 hdf9 hrdi9 hother9
    have hpc9 : s9.rip = cExecBase + BitVec.ofNat 64 37 := by rw [hrip9, hpc8, BitVec.add_assoc]; rfl
    have hrsp9 : s9.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hother9 .rsp (by decide), hrsp8]
    have hrdi9_eq : s9.regs.get .rdi = addr a.validator := by
      rw [hrdi9, BitVec.add_zero, hrsp8, hmem8_fc1, ← hfc1_rsp, hfc1_slot8]
    have hloadE9 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s9.mem := by rw [hmem9]; exact hloadE8
    have hf9 : fetchE s9 = some ce37 := hFetchE s9 37 ce37 hloadE9 hpc9 rfl (by rw [cExecLinkedBytes_size]; decide)
    obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = X86.step ce37 s9 := ⟨_, rfl⟩
    obtain ⟨hlive10, hmem10, hrip10, hdf10, hrsi10, hother10⟩ := step_mov_load_reg s9 .rsi .rsp 8#64 5 hlive9
    rw [← hs10_eq] at hlive10 hmem10 hrip10 hdf10 hrsi10 hother10
    have hpc10 : s10.rip = cExecBase + BitVec.ofNat 64 42 := by rw [hrip10, hpc9, BitVec.add_assoc]; rfl
    have hrsp10 : s10.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hother10 .rsp (by decide), hrsp9]
    have hrdi10 : s10.regs.get .rdi = addr a.validator := by rw [hother10 .rdi (by decide), hrdi9_eq]
    have hrsi10_eq : s10.regs.get .rsi = e.cpu.regs.get .rsp - 24#64 := by
      rw [hrsi10, hrsp9, hmem9, hmem8_fc1, ← hfc1_rsp, hfc1_slot16]
    have hloadE10 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s10.mem := by rw [hmem10]; exact hloadE9
    have hf10 : fetchE s10 = some ce42 := hFetchE s10 42 ce42 hloadE10 hpc10 rfl (by dsimp only [ce42, Instr.len]; rw [cExecLinkedBytes_size]; omega)
    have hcanon2 : canonical (s10.rip + 5#64 + disp2) = true := by
      have ht : s10.rip + 5#64 + disp2 = c2Base := by rw [hpc10]; exact bitvec_exec_call2 cExecBase c2Base
      have hc := bytesLoaded_canonical_at hload2_fc1 0 (by
        rcases hc2Img with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
        · rw [c2Bytes0_size]; omega
        · rw [c2LinkedBytes1_size]; omega)
      rw [show c2Base + BitVec.ofNat 64 0 = c2Base from BitVec.add_zero c2Base] at hc
      rw [ht]; exact hc
    obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = X86.step ce42 s10 := ⟨_, rfl⟩
    obtain ⟨hlive11, hmem11, hrip11, hdf11, hrsp11, hother11⟩ := step_call_rel s10 disp2 hlive10 hcanon2
    rw [← hs11_eq] at hlive11 hmem11 hrip11 hdf11 hrsp11 hother11
    have hpc11 : s11.rip = c2Base := by rw [hrip11, hpc10]; exact bitvec_exec_call2_nat cExecBase c2Base
    have hrsp11_eq : s11.regs.get .rsp = e.cpu.regs.get .rsp - 112#64 := by rw [hrsp11, hrsp10]; exact val_sub104_sub8_eq _
    have hrdi11 : s11.regs.get .rdi = addr a.validator := by rw [hother11 .rdi (by decide), hrdi10]
    have hrsi11 : s11.regs.get .rsi = e.cpu.regs.get .rsp - 24#64 := by rw [hother11 .rsi (by decide), hrsi10_eq]
    have hmem11' : s11.mem = fc1.mem.writeN (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 0) (cExecBase + 47#64) 8 := by
      rw [hmem11, hmem10, hmem9, hmem8_fc1, hrsp10, hpc10]
      have ha1 : e.cpu.regs.get .rsp - 104#64 - 8#64 = e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 0 := by rw [val_sub104_sub8_eq, show (BitVec.ofNat 64 0 : Val) = 0#64 from rfl, BitVec.add_zero]
      have ha2 : cExecBase + BitVec.ofNat 64 42 + 5#64 = cExecBase + 47#64 := val_add42_add5 _
      rw [ha1, ha2]
    have hloadE11 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s11.mem := by
      rw [hmem11']; exact hmem_stack_preserve_E fc1.mem 0 _ (by omega) hloadE_fc1
    have hload2_11 : bytesLoaded c2Bytes c2Base s11.mem := by
      rw [hmem11']; exact hmem_stack_preserve_bs c2Bytes c2Base fc1.mem 0 _ hstack_no_c2 (by omega) hc2Size_lt hload2_fc1
    have hload3_11 : bytesLoaded c3Bytes c3Base s11.mem := by
      rw [hmem11']; exact hmem_stack_preserve_bs c3Bytes c3Base fc1.mem 0 _ hstack_no_c3 (by omega) (by decide) hload3_fc1
    -- Callee 2 (`lantern_has_compounding_withdrawal_credential`)
    let tmpOut2 : Nat := (e.cpu.regs.get .rsp - 24#64).toNat
    have htmp2_addr : addr tmpOut2 = e.cpu.regs.get .rsp - 24#64 := by
      apply BitVec.eq_of_toNat_eq; simp [addr, tmpOut2]
    have htmp2_fit : Fits tmpOut2 8 := by
      unfold Fits tmpOut2
      rw [val_sub24_eq_sub112_88 _,
        val_sub_112_add_off_toNat _ hrsp0_ge 88 (by omega)]
      omega
    have htmp2_8 : tmpOut2 % 8 = 0 := by
      have ha := hBaseAdm.aligned
      unfold tmpOut2
      rw [val_sub24_eq_sub112_88 _,
        val_sub_112_add_off_toNat _ hrsp0_ge 88 (by omega)]
      omega
    have htmp2_in : ∀ j < 8, stack e (addr tmpOut2 + BitVec.ofNat 64 j) := by
      intro j hj
      rw [htmp2_addr, val_sub24_eq_sub112_88 _,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hstackIn (88 + j) (by omega)
    have htmp2_sub : ∀ p, Within tmpOut2 8 p → stack e p := by
      intro p hp
      have hpeq : addr tmpOut2 + BitVec.ofNat 64 (p.toNat - tmpOut2) = p := by
        apply BitVec.eq_of_toNat_eq; unfold Within at hp; unfold addr
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htmp2_fit; omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [← hpeq]; exact htmp2_in (p.toNat - tmpOut2) (by unfold Within at hp; omega)
    have htmp2_apart : Apart tmpOut2 8 a.validator 128 := by
      unfold Apart
      by_cases h1 : tmpOut2 + 8 ≤ a.validator
      · exact Or.inl h1
      · by_cases h2 : a.validator + 128 ≤ tmpOut2
        · exact Or.inr h2
        · exfalso
          by_cases hle : tmpOut2 ≤ a.validator
          · exact hstack_no_read (addr a.validator) (htmp2_sub _ (by
              unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitVal; omega)]; omega))
              (by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitVal; omega)]; omega)
          · exact hstack_no_read (addr tmpOut2) (htmp2_sub _ (by
              unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htmp2_fit; omega)]; omega))
              (by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htmp2_fit; omega)]; omega)
    have hc2Stack_sub : ∀ p, (p - (s11.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 → stack e p := by
      intro p hp
      rw [hrsp11_eq] at hp
      have hlow : e.cpu.regs.get .rsp - 112#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 112#64 := val_sub112_add8_sub8 _
      rw [hlow] at hp
      unfold stack stackLow; rw [hb120]
      have hlow2 : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 120 = e.cpu.regs.get .rsp - 112#64 := val_add8_sub120 _
      rw [hlow2]; omega
    let eC2 : Contract.Env :=
      { base := c2Base
        textSize := c2Bytes.size
        fetch := c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base
        loaded := fun mem => bytesLoaded c2Bytes c2Base mem ∧ bytesLoaded c3Bytes c3Base mem
        valid := True
        calleeName := e.calleeName
        cpu := s11
        authority := e.authority
        bound := 8
        entryOffset := 0 }
    let c2Args : HasCompoundingWithdrawalCredential.Args := ⟨a.validator, tmpOut2⟩
    have hc2Ent : HasCompoundingWithdrawalCredential.spec.entry s11.mem.read c2Args :=
      ⟨hval8, hfitVal, htmp2_8, htmp2_fit, htmp2_apart⟩
    have hcanonC2Ret : canonical (s11.mem.readSize .q (s11.regs.get .rsp)) = true := by
      have hret_eq : s11.mem.readSize .q (s11.regs.get .rsp) = cExecBase + 47#64 := by
        rw [hrsp11_eq, hmem11', BitVec.add_zero]
        exact readSize_q_writeN_self _ _ _ (by unfold Fits; rw [val_sub_112_add_toNat _ hrsp0_ge]; omega)
      rw [hret_eq]
      have h47 : cExecBase + 47#64 = cExecBase + BitVec.ofNat 64 47 := rfl
      rw [h47]
      exact bytesLoaded_canonical_at hloadE_fc1 47 (by rw [cExecLinkedBytes_size]; omega)
    have hc2Fix : Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.fixEnv eC2 := by
      rcases hc2Img with ⟨hc2b, hc2i, hc3rel⟩ | ⟨hc2b, hc2i, hdisp3⟩
      · refine ⟨rfl, rfl, c3Base, fun q hq => hAuth3 q hq, fun q hqc hq3 => hdisj23 q ?_ hq3,
            Or.inl ⟨by simp [eC2, hc2b], hc3rel, by simp [eC2, hc2b, hc2i], by simp [eC2, hc2b]⟩⟩
        simpa [eC2, Contract.code, hc2b] using hqc
      · refine ⟨rfl, rfl, c3Base, fun q hq => hAuth3 q hq, fun q hqc hq3 => hdisj23 q ?_ hq3,
            Or.inr ⟨by simp [eC2, hc2b, c2LinkedBytes1_size]; rfl, hdisp3, by simp [eC2, hc2b, hc2i], by simp [eC2, hc2b]⟩⟩
        simpa [eC2, Contract.code, hc2b] using hqc
    have hc2Adm : Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.machine.admissible
        eC2 s11.mem.read c2Args := by
      refine ⟨hc2Fix, ?_, rfl⟩
      refine
        { valid := trivial
          loaded := ⟨hload2_11, hload3_11⟩
          live := hlive11
          pc := by simpa [eC2] using hpc11
          memory := fun _ => rfl
          argCount := by simp [HasCompoundingWithdrawalCredential.argsList]
          argFit := by
            intro x hx
            simp only [c2Args, HasCompoundingWithdrawalCredential.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · unfold Fits at hfitVal; omega
            · unfold Fits at htmp2_fit; omega
          argValues := by
            intro i hi
            match i with
            | 0 => simpa [eC2, c2Args, HasCompoundingWithdrawalCredential.argsList, sysvArgRegs] using hrdi11
            | 1 => simpa [eC2, c2Args, HasCompoundingWithdrawalCredential.argsList, sysvArgRegs, htmp2_addr] using hrsi11
            | _ + 2 => change _ < 2 at hi; omega
          direction := by rw [hdf11, hdf10, hdf9, hdf8_eq]
          aligned := by rw [hrsp11_eq]; exact val_sub_112_aligned _ hrsp0_ge hBaseAdm.aligned
          stackFits := by rw [hrsp11_eq]; exact val_sub_112_stackFits _ hrsp0_ge hrsp0_le
          returnCanonical := hcanonC2Ret
          stackApart := fun p hp => by
            have hp' := hc2Stack_sub p hp
            refine ⟨fun hc => hstack_no_c2 p hp' hc, hstack_no_read p hp', fun hw => ?_⟩
            change Within tmpOut2 8 p at hw
            unfold stack stackLow at hp; dsimp only [eC2] at hp; rw [hrsp11_eq] at hp
            have hlow : e.cpu.regs.get .rsp - 112#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 112#64 := val_sub112_add8_sub8 _
            rw [hlow] at hp
            have hlt : p.toNat < (e.cpu.regs.get .rsp).toNat - 104 := lt_sub_104_of_sub_112 p (e.cpu.regs.get .rsp) hrsp0_ge hp
            unfold Within at hw
            have htmp : tmpOut2 = (e.cpu.regs.get .rsp).toNat - 24 := by unfold tmpOut2; exact val_sub_24_toNat _ (by omega)
            omega
          dataApart := fun p hp hc => hstack_no_c2 p (htmp2_sub p hp) hc
          codePerm := fun p hc => ⟨(hAuth2 p hc).1, (hAuth2 p hc).2.1⟩
          stackPerm := fun p hp => hBaseAdm.stackPerm p (hc2Stack_sub p hp)
          readPerm := fun p hp => hBaseAdm.readPerm p (Or.inl hp)
          writePerm := fun p hp => hBaseAdm.stackPerm p (htmp2_sub p hp) }
    obtain ⟨⟨fc2, runC2, trC2, hrunC2, hclC2, rfl⟩, hForallC2⟩ :=
      Lantern.X86_64.lantern_has_compounding_withdrawal_credential.equal eC2 s11.mem.read c2Args hc2Ent hc2Adm
    obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 (project eC2 fc2 trC2) ⟨trC2, hrunC2, hclC2, rfl⟩
    have hdisjOut2 : ∀ k < 14, ¬Within tmpOut2 8 (c3Base + BitVec.ofNat 64 k) :=
      fun k hk hw => hstack_no_c3 _ (htmp2_sub _ hw) (by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
        exact hk)
    have hdisjStack2 : ∀ j < 8, ¬Within tmpOut2 8 (s11.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj hw
      rw [hrsp11_eq] at hw
      unfold Within at hw
      have htoNat : (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 j).toNat =
          (e.cpu.regs.get .rsp).toNat - 112 + j := val_sub_112_add_off_toNat _ hrsp0_ge j (by omega)
      rw [htoNat] at hw
      have htmp : tmpOut2 = (e.cpu.regs.get .rsp).toNat - 24 := by unfold tmpOut2; exact val_sub_24_toNat _ (by omega)
      omega
    have hC2Info : fc2.ms = none ∧ trC2.length = 8 ∧
        (accessList (observe s11 (trC2.map Prod.snd))).filter (·.write == false) =
          [⟨false, s11.regs.get .rdi + 48#64, 1⟩, ⟨false, s11.regs.get .rsp, 8⟩] ∧
        (accessList (observe s11 (trC2.map Prod.snd))).filter (·.write == true) =
          [⟨true, s11.regs.get .rsi, 8⟩] ∧
        (∀ x ∈ observe s11 (trC2.map Prod.snd), isCall x.2 = false) := by
      rcases hc2Img with ⟨rfl, rfl, hc3rel⟩ | ⟨rfl, rfl, _⟩
      · obtain ⟨h1, h2, h3, h4, h5, _⟩ := compounding_trace_info (jmpLen := 2) (jmpDisp := (-22#64))
          rfl rfl rfl (fun _ _ h => c2InstrAt0_lt h) (by rw [hc3rel]; exact bitvec_sub22_add6 c2Base)
          hdisj23 hload2_11 hload3_11 hlive11 hpc11 (by rw [hrsi11, htmp2_addr]) htmp2_fit
          hdisjOut2 hdisjStack2 hcanonC2Ret hrunC2 hclC2
        exact ⟨h1, h2, h3, h4, h5⟩
      · obtain ⟨h1, h2, h3, h4, h5, _⟩ := compounding_trace_info (c2Bytes := c2LinkedBytes1 (c3Base - (c2Base + 9#64)))
          (jmpLen := 5) (jmpDisp := c3Base - (c2Base + 9#64))
          rfl rfl rfl (fun _ _ h => by rw [c2LinkedBytes1_size]; exact c2InstrAt1_lt h) (bitvec_sub9_add45 c2Base c3Base)
          hdisj23 hload2_11 hload3_11 hlive11 hpc11 (by rw [hrsi11, htmp2_addr]) htmp2_fit
          hdisjOut2 hdisjStack2 hcanonC2Ret hrunC2 hclC2
        exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨hfc2_live, hlenC2, hreadsC2, hwritesC2, hnocallC2⟩ := hC2Info
    have hfc2_rip : fc2.rip = cExecBase + 47#64 := by
      have h1 := hRetC2.1
      have hr : s11.mem.readSize .q (s11.regs.get .rsp) = cExecBase + 47#64 := by
        rw [hrsp11_eq, hmem11', BitVec.add_zero]
        exact readSize_q_writeN_self _ _ _ (by unfold Fits; rw [val_sub_112_add_toNat _ hrsp0_ge]; omega)
      rw [h1, hr]
    have hfc2_rsp : fc2.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
      have h1 := hRetC2.2.1
      change fc2.regs.get .rsp = s11.regs.get .rsp + 8 at h1
      rw [h1, hrsp11_eq]; exact (val_sub104_eq _).symm
    have hfc2_mem_outside : ∀ p, ¬Within tmpOut2 8 p → ¬stack eC2 p → fc2.mem.read p = s11.mem.read p :=
      fun p hnw hnst => hGC2.unchanged p hnw (fun h => h) hnst
    have hfc2_preserve_E : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase fc2.mem := by
      rcases hloadE11 with ⟨hfit, hb⟩
      refine ⟨hfit, fun k => ⟨(hb k).1, ?_⟩⟩
      have hSz : (cExecLinkedBytes disp1 disp2).size = cExecBytes.size := by
        rw [cExecLinkedBytes_size, cExecBytes_size]
      have hkLt : k.val < cExecBytes.size := Eq.mp (congrArg (k.val < ·) hSz) k.isLt
      have hk : (cExecBase + BitVec.ofNat 64 k.val - cExecBase).toNat < cExecBytes.size := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
        exact hkLt
      have hnst2 : ¬stack eC2 (cExecBase + BitVec.ofNat 64 k.val) := by
        intro hst; exact hstack_no_cE _ (hc2Stack_sub _ hst) hk
      have hnw2 : ¬Within tmpOut2 8 (cExecBase + BitVec.ofNat 64 k.val) := by
        intro hw; exact hstack_no_cE _ (htmp2_sub _ hw) hk
      rw [hfc2_mem_outside _ hnw2 hnst2]
      exact (hb k).2
    -- Step 11..12: ce47 (`add $40, %rsp`), ce51 (`ret`)
    have hf11 : fetchE fc2 = some ce47 := hFetchE fc2 47 ce47 hfc2_preserve_E hfc2_rip rfl (by rw [cExecLinkedBytes_size]; decide)
    obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = X86.step ce47 fc2 := ⟨_, rfl⟩
    obtain ⟨hlive12, hmem12, hrip12, hdf12, hrsp12, hother12⟩ := step_add_rsp fc2 40#64 4 hfc2_live (by decide)
    rw [← hs12_eq] at hlive12 hmem12 hrip12 hdf12 hrsp12 hother12
    have hpc12 : s12.rip = cExecBase + BitVec.ofNat 64 51 := by rw [hrip12, hfc2_rip, BitVec.add_assoc]; rfl
    have hrsp12_eq : s12.regs.get .rsp = e.cpu.regs.get .rsp - 64#64 := by rw [hrsp12, hfc2_rsp]; exact val_sub104_sub40 _
    have hloadE12 : bytesLoaded (cExecLinkedBytes disp1 disp2) cExecBase s12.mem := by rw [hmem12]; exact hfc2_preserve_E
    have hf12 : fetchE s12 = some ce51 := hFetchE s12 51 ce51 hloadE12 hpc12 rfl (by rw [cExecLinkedBytes_size]; decide)
    have hcanon12 : canonical (s12.mem.readSize .q (s12.regs.get .rsp)) = true := by
      rw [hmem12, hrsp12_eq]
      have hbytes : ∀ j < 8,
          fc2.mem.read (e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j) =
          s.mem.read (e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j) := by
        intro j hj
        have h48 : e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j =
            e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 (48 + j) := val_sub64_addj_eq _ _
        have hnw2 : ¬Within tmpOut2 8 (e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j) := by
          intro hw; rw [h48] at hw; unfold Within at hw
          rw [val_sub_112_add_off_toNat _ hrsp0_ge (48 + j) (by omega)] at hw
          have htmp : tmpOut2 = (e.cpu.regs.get .rsp).toNat - 24 := by unfold tmpOut2; exact val_sub_24_toNat _ (by omega)
          omega
        have hnst2 : ¬stack eC2 (e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j) := by
          intro hst; rw [h48] at hst
          unfold stack stackLow at hst; dsimp only [eC2] at hst; rw [hrsp11_eq] at hst
          have hlow : e.cpu.regs.get .rsp - 112#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 112#64 := val_sub112_add8_sub8 _
          rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64)] at hst
          omega
        rw [hfc2_mem_outside _ hnw2 hnst2, hmem11', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
          rw [h48, BitVec.add_assoc, ← BitVec.ofNat_add] at heq
          have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 112#64)).mp heq)
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 0 + k < 2 ^ 64)] at h1; omega)]
        exact hfc1_callerRet_pt j hj
      rw [readSize_q_eq_of_bytes _ s.mem _ hbytes, ← hrsp]
      exact hcanonRet
    obtain ⟨f12, hf12_eq⟩ : ∃ f12, f12 = X86.step ce51 s12 := ⟨_, rfl⟩
    let trMid : List (Val × Instr) :=
      [(fc1.rip, ce23), (s6.rip, ce28), (s7.rip, ce31), (s8.rip, ce33), (s9.rip, ce37), (s10.rip, ce42)]
    let trEnd : List (Val × Instr) := [(fc2.rip, ce47), (s12.rip, ce51)]
    have hrunC2_lifted : Run fetchE s11 trC2 fc2 := run_mono hFetchC2 hrunC2
    have hrunEnd : Run fetchE fc2 trEnd f12 :=
      .step hfc2_live hf11 (hs12_eq ▸ .step hlive12 hf12 (hf12_eq ▸ .nil _))
    have hrunC2End : Run fetchE s11 (trC2 ++ trEnd) f12 := run_append hrunC2_lifted hrunEnd
    have hrunMidEnd : Run fetchE fc1 (trMid ++ (trC2 ++ trEnd)) f12 :=
      .step hfc1_live hf5 (hs6_eq ▸
        .step hlive6 hf6 (hs7_eq ▸
          .step hlive7 hf7 (hs8_eq ▸
            .step hlive8 hf8 (hs9_eq ▸
              .step hlive9 hf9 (hs10_eq ▸
                .step hlive10 hf10 (hs11_eq ▸ hrunC2End))))))
    have hclEnd : closes 0 trEnd = true := by
      dsimp only [trEnd]
      rw [closes_prefix_noncall_nonret (by rfl) (by rfl)]; rfl
    have hclMidEnd : closes 0 (trMid ++ (trC2 ++ trEnd)) = true := by
      dsimp only [trMid]
      simp only [List.cons_append, List.nil_append]
      rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl)]
      exact closes_call_append (by rfl) (by rfl) hclC2 hclEnd
    let tr' : List (Val × Instr) :=
      (s.rip, ce0) :: (s1.rip, ce4) :: (s2.rip, ce8) :: (s3.rip, ce13) ::
      (s4.rip, ce18) :: (trC1 ++ (trMid ++ (trC2 ++ trEnd)))
    have hrun' : Run fetchE s tr' f12 :=
      .step hlive hf0 (hs1_eq ▸
        .step hlive1 hf1 (hs2_eq ▸
          .step hlive2 hf2 (hs3_eq ▸
            .step hlive3 hf3 (hs4_eq ▸
              .step hlive4 hf4 (hs5_eq ▸ run_append hrunC1_lifted hrunMidEnd)))))
    have hcl' : closes 0 tr' = true := by
      dsimp only [tr']
      rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl)]
      exact closes_call_append (by rfl) (by rfl) hclC1 hclMidEnd
    obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
    have htr_map : tr'.map Prod.snd =
        [ce0, ce4, ce8, ce13, ce18] ++ (trC1.map Prod.snd) ++
        [ce23, ce28, ce31, ce33, ce37, ce42] ++ (trC2.map Prod.snd) ++ [ce47, ce51] := by
      simp [tr', trMid, trEnd, List.map_append, List.append_assoc]
    let obsMid : List (Cpu × Instr) := [(fc1, ce23), (s6, ce28), (s7, ce31), (s8, ce33), (s9, ce37), (s10, ce42)]
    let obsEnd : List (Cpu × Instr) := [(fc2, ce47), (s12, ce51)]
    have hobs : observe s (tr'.map Prod.snd) =
        obsPre ++ observe s5 (trC1.map Prod.snd) ++ obsMid ++ observe s11 (trC2.map Prod.snd) ++ obsEnd := by
      have hp1 : observe s [ce0, ce4, ce8, ce13, ce18] = obsPre := by
        rw [observe.eq_def]; dsimp only; rw [← hs1_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs2_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs3_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs4_eq]
        rw [observe.eq_def]; rfl
      have hfold_pre : ([ce0, ce4, ce8, ce13, ce18] : List Instr).foldl (fun st i => X86.step i st) s = s5 := by
        dsimp only [List.foldl]; rw [← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq]
      have hfold_c1 : (trC1.map Prod.snd).foldl (fun st i => X86.step i st) s5 = fc1 := run_foldl_eq hrunC1
      let fc1c : Cpu := fc1
      have hp2 : observe fc1c [ce23, ce28, ce31, ce33, ce37, ce42] = obsMid := by
        change observe fc1c [ce23, ce28, ce31, ce33, ce37, ce42] =
          [(fc1c, ce23), (s6, ce28), (s7, ce31), (s8, ce33), (s9, ce37), (s10, ce42)]
        rw [observe.eq_def]; dsimp only; rw [← hs6_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs7_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs8_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs9_eq]
        rw [observe.eq_def]; dsimp only; rw [← hs10_eq]
        rw [observe.eq_def]; rfl
      have hfold_mid : ([ce23, ce28, ce31, ce33, ce37, ce42] : List Instr).foldl (fun st i => X86.step i st) fc1c = s11 := by
        dsimp only [List.foldl]; rw [← hs6_eq, ← hs7_eq, ← hs8_eq, ← hs9_eq, ← hs10_eq, ← hs11_eq]
      have hfold_c2 : (trC2.map Prod.snd).foldl (fun st i => X86.step i st) s11 = fc2 := run_foldl_eq hrunC2
      let fc2c : Cpu := fc2
      have hp3 : observe fc2c [ce47, ce51] = obsEnd := by
        change observe fc2c [ce47, ce51] = [(fc2c, ce47), (s12, ce51)]
        rw [observe.eq_def]; dsimp only; rw [← hs12_eq]
        rw [observe.eq_def]; rfl
      have htr_map' : tr'.map Prod.snd =
          [ce0, ce4, ce8, ce13, ce18] ++ (trC1.map Prod.snd ++ ([ce23, ce28, ce31, ce33, ce37, ce42] ++ (trC2.map Prod.snd ++ [ce47, ce51]))) := by
        simp only [tr', trMid, trEnd, List.map_cons, List.map_append, List.map_nil, List.cons_append, List.nil_append]
      rw [htr_map']
      rw [observe_append, hp1, hfold_pre]
      rw [observe_append, hfold_c1]
      change obsPre ++ (observe s5 (trC1.map Prod.snd) ++ observe fc1c ([ce23, ce28, ce31, ce33, ce37, ce42] ++ (trC2.map Prod.snd ++ [ce47, ce51]))) = _
      rw [observe_append, hp2, hfold_mid]
      rw [observe_append, hfold_c2]
      change obsPre ++ (observe s5 (trC1.map Prod.snd) ++ (obsMid ++ (observe s11 (trC2.map Prod.snd) ++ observe fc2c [ce47, ce51]))) = _
      rw [hp3]
      simp only [List.append_assoc]
    have hMid_acc : accessList obsMid =
        [⟨false, fc1.regs.get .rsp + 16#64, 8⟩, ⟨false, s8.regs.get .rsp + 0#64, 8⟩,
         ⟨false, s9.regs.get .rsp + 8#64, 8⟩, ⟨true, s10.regs.get .rsp - 8#64, 8⟩] := by
      dsimp only [obsMid, ce23, ce28, ce31, ce33, ce37, ce42]
      simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
    have hMid_dataR : dataBytes e false obsMid = [] := by
      have hflt : (accessList obsMid).filter (·.write == false) =
          [⟨false, fc1.regs.get .rsp + 16#64, 8⟩, ⟨false, s8.regs.get .rsp + 0#64, 8⟩,
           ⟨false, s9.regs.get .rsp + 8#64, 8⟩] := by rw [hMid_acc]; rfl
      unfold dataBytes; rw [hflt]
      apply filter_stack_addresses_nil
      intro d hd j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · dsimp only at hj; rw [hfc1_rsp, val_sub104_add16_addj_eq']
        exact hstackIn (24 + j) (by omega)
      · dsimp only at hj; rw [BitVec.add_zero, hrsp8, val_sub104_addj_eq']
        exact hstackIn (8 + j) (by omega)
      · dsimp only at hj; rw [hrsp9, val_sub104_add8_addj_eq']
        exact hstackIn (16 + j) (by omega)
    have hMid_dataW : dataBytes e true obsMid = [] := by
      have hflt : (accessList obsMid).filter (·.write == true) = [⟨true, s10.regs.get .rsp - 8#64, 8⟩] := by
        rw [hMid_acc]; rfl
      unfold dataBytes; rw [hflt]
      apply filter_stack_addresses_nil
      intro d hd j hj
      simp only [List.mem_singleton] at hd; subst hd
      dsimp only at hj
      rw [hrsp10, val_sub104_sub8_addj_eq']
      exact hstackIn j (by omega)
    have hMid_calls : calls e obsMid = ["lantern_has_compounding_withdrawal_credential"] := by
      dsimp only [obsMid, ce23, ce28, ce31, ce33, ce37, ce42]
      simp only [calls, List.filterMap_cons, List.filterMap_nil, callName]
      have ht : s10.rip + BitVec.ofNat 64 5 + disp2 = c2Base := by
        rw [hpc10]; dsimp only [disp2]; exact call_target_42 cExecBase c2Base
      change [e.calleeName (s10.rip + BitVec.ofNat 64 5 + disp2)] = _
      rw [ht, hc2Name]
    have hC2_dataR : dataBytes e false (observe s11 (trC2.map Prod.snd)) =
        [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (code e p)) := by
      unfold dataBytes; rw [hreadsC2]
      have hrdi11' : s11.regs.get .rdi + 48#64 = addr (a.validator + 48) := by
        rw [hrdi11, addr_add_nat a.validator 48 (by unfold Fits at hfitVal; omega)]
      have hrsp11_in : ∀ j < 8, stack e (s11.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj; rw [hrsp11_eq]; exact hstackIn j (by omega)
      have hret_empty : (((⟨false, s11.regs.get .rsp, 8⟩ : DataAccess).addresses).filter
          fun p => !decide (stack e p) && !decide (code e p)) = [] := by
        simpa using filter_stack_addresses_nil e [⟨false, s11.regs.get .rsp, 8⟩] (fun d hd j hj => by
          simp only [List.mem_singleton] at hd; subst hd; exact hrsp11_in j hj)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
        hret_empty, List.append_nil]
      simp [DataAccess.addresses, hrdi11']
    have hC2_dataW : dataBytes e true (observe s11 (trC2.map Prod.snd)) = [] := by
      unfold dataBytes; rw [hwritesC2]
      apply filter_stack_addresses_nil
      intro d hd j hj
      simp only [List.mem_singleton] at hd; subst hd
      dsimp only at hj
      rw [hrsi11, ← htmp2_addr]
      exact htmp2_in j hj
    have hC2_calls : calls e (observe s11 (trC2.map Prod.snd)) = [] :=
      calls_eq_nil_of_no_call e _ hnocallC2
    have hEnd_acc : accessList obsEnd = [⟨false, s12.regs.get .rsp, 8⟩] := by
      dsimp only [obsEnd, ce47, ce51]
      simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
    have hEnd_dataR : dataBytes e false obsEnd = [] := by
      have hflt : (accessList obsEnd).filter (·.write == false) = [⟨false, s12.regs.get .rsp, 8⟩] := by
        rw [hEnd_acc]; rfl
      unfold dataBytes; rw [hflt]
      apply filter_stack_addresses_nil
      intro d hd j hj
      simp only [List.mem_singleton] at hd; subst hd
      dsimp only at hj
      rw [hrsp12_eq, val_sub64_addj_eq]
      exact hstackIn (48 + j) (by omega)
    have hEnd_dataW : dataBytes e true obsEnd = [] := by
      unfold dataBytes; rw [hEnd_acc]; rfl
    have hEnd_calls : calls e obsEnd = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx
      dsimp only [obsEnd] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hf12_eq]; exact (step_ret s12 hlive12 hcanon12).1
    · simp [tr', trMid, trEnd, hlenC1, hlenC2, heth1_false]
    · rw [hobs, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hPre_dataR, hC1_dataR, hMid_dataR, hC2_dataR, hEnd_dataR, heth1_false]
      simp only [List.nil_append, List.append_nil, ← List.filter_append, List.cons_append]; rfl
    · rw [hobs, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hPre_dataW, hC1_dataW, hMid_dataW, hC2_dataW, hEnd_dataW]; rfl
    · rw [hobs, calls_append, calls_append, calls_append, calls_append,
        hPre_calls, hC1_calls, hMid_calls, hC2_calls, hEnd_calls, heth1_false]
      rfl

/-! ### Main Evaluation Theorem (`eval_fn`) -/

private theorem foldl_max_le {α : Type} (f : α → Nat) :
    ∀ (init : Nat) (xs : List α) (b : Nat),
      xs.foldl (fun acc x => max acc (f x)) init ≤ b →
      init ≤ b ∧ ∀ x ∈ xs, f x ≤ b
  | init, [], b, h => ⟨h, fun _ hx => nomatch hx⟩
  | init, x :: xs, b, h => by
    simp only [List.foldl_cons] at h
    have ih := foldl_max_le f (max init (f x)) xs b h
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih.1, fun y hy => ?_⟩
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Nat.le_trans (Nat.le_max_right _ _) ih.1
    · exact ih.2 y hy

set_option maxHeartbeats 1200000 in
private theorem eval_fn (e : Contract.Env) (m : Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfkEnv : HasForkEnv e a.fork) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      trace.length = stepBound m a ∧
      dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        (if isElectraOrLater a.fork then
          if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
            [addr (a.validator + 48)]
          else
            [addr (a.validator + 48), addr (a.validator + 48)]
        else
          [addr (a.validator + 48)]).filter (fun p => !decide (stack e p) && !decide (code e p)) ++
        (((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
          (List.range 8).map (fun j => addr (a.validator + 120) + BitVec.ofNat 64 j)) ++
          (List.range 8).map (fun j => addr a.balance + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      calls e (observe e.cpu (trace.map Prod.snd)) =
        (if isElectraOrLater a.fork then
          if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
            ["lantern_has_execution_withdrawal_credential", "lantern_has_eth1_withdrawal_credential"]
          else
            ["lantern_has_execution_withdrawal_credential", "lantern_has_eth1_withdrawal_credential",
             "lantern_has_compounding_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential"]) := by
  have hval8 : a.validator % 8 = 0 := hent.2.1
  have hfitVal : Fits a.validator 128 := hent.2.2.1
  have hfitBal : Fits a.balance 8 := hent.2.2.2.2.1
  have hfitEpoch : Fits a.epoch 8 := hent.2.2.2.2.2.2.1
  have ho8 : a.out % 8 = 0 := hent.2.2.2.2.2.2.2.1
  have hfitOut : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.1
  have hrdi0 : e.cpu.regs.get .rdi = addr a.validator := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 0 (by simp [argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.balance := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 1 (by simp [argsList])
  have hrdx0 : e.cpu.regs.get .rdx = addr a.epoch := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 2 (by simp [argsList])
  have hrcx0 : e.cpu.regs.get .rcx = addr a.out := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 3 (by simp [argsList])
  have hsf := hadm.stackFits
  have hb64le : 72 ≤ e.bound := by
    change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound
    rw [hbound]; cases isElectraOrLater a.fork <;> decide
  have hrsp0_ge : 64 ≤ (e.cpu.regs.get .rsp).toNat := by have := hsf.1; omega
  have hrsp0_le : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hsf.2
  have hstackIn : ∀ off : Nat, off < e.bound →
      stack e (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound + BitVec.ofNat 64 off) := by
    intro off hoff
    have hb_lt : e.bound < 2 ^ 64 := by
      change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound
      rw [hbound]; cases isElectraOrLater a.fork <;> decide
    unfold stack stackLow
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hoff
  have hstack64In : ∀ off : Nat, off < 64 →
      stack e (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off) := by
    intro off hoff
    have hlow : e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off =
        e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound + BitVec.ofNat 64 (e.bound - 64 + off) := by
      change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound
      rw [hbound]; cases isElectraOrLater a.fork <;> simp <;> bv_omega
    rw [hlow]
    exact hstackIn (e.bound - 64 + off) (by have := hb64le; omega)
  have hstack_no_read : ∀ p, stack e p → ¬spec.readable m a p :=
    fun p hp hr => (hadm.stackApart p hp).2.1 hr
  have hstack_no_write : ∀ p, stack e p → ¬spec.writable m a p :=
    fun p hp hw => (hadm.stackApart p hp).2.2 hw
  have hstack_no_code : ∀ p, stack e p → ¬code e p :=
    fun p hp hc => (hadm.stackApart p hp).1 hc
  let tmpSlot : Nat := (e.cpu.regs.get .rsp - 24#64).toNat
  have htmp_addr : addr tmpSlot = e.cpu.regs.get .rsp - 24#64 := by
    apply BitVec.eq_of_toNat_eq; simp [addr, tmpSlot]
  have htmp_fit : Fits tmpSlot 8 := by
    unfold Fits tmpSlot
    rw [show e.cpu.regs.get .rsp - 24#64 = e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 32 from by bv_omega,
      val_sub_56_add_off_toNat _ (by omega) 32 (by omega)]
    omega
  have htmp_8 : tmpSlot % 8 = 0 := val_sub_24_aligned _ (by omega) hadm.aligned
  have htmp_in : ∀ j < 8, stack e (addr tmpSlot + BitVec.ofNat 64 j) := by
    intro j hj
    rw [htmp_addr, show e.cpu.regs.get .rsp - 24#64 = e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 32 from by bv_omega,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hstack64In (32 + j) (by omega)
  have htmp_sub : ∀ p, Within tmpSlot 8 p → stack e p := by
    intro p hp
    have hpeq : addr tmpSlot + BitVec.ofNat 64 (p.toNat - tmpSlot) = p := by
      apply BitVec.eq_of_toNat_eq; unfold Within at hp; unfold addr
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htmp_fit; omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [← hpeq]; exact htmp_in (p.toNat - tmpSlot) (by unfold Within at hp; omega)
  have htmp_apart : Apart tmpSlot 8 a.validator 128 := by
    unfold Apart
    by_cases h1 : tmpSlot + 8 ≤ a.validator
    · exact Or.inl h1
    · by_cases h2 : a.validator + 128 ≤ tmpSlot
      · exact Or.inr h2
      · exfalso
        by_cases hle : tmpSlot ≤ a.validator
        · exact hstack_no_read (addr a.validator) (htmp_sub _ (by
            unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitVal; omega)]; omega))
            (Or.inl (by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitVal; omega)]; omega))
        · exact hstack_no_read (addr tmpSlot) (htmp_sub _ (by
            unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htmp_fit; omega)]; omega))
            (Or.inl (by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htmp_fit; omega)]; omega))
  have hPrefixSetup :
      ∃ (calleeBase : Val) (calleeFetch : Cpu → Option Instr),
        let disp := calleeBase - (e.base + 33#64)
        disp = (disp.setWidth 32).signExtend 64 ∧
        e.entryOffset = 0 ∧
        e.valid = True ∧
        e.textSize = bytes0.size ∧
        e.fetch = combinedFetch (linkedBytes disp) (instrAt disp) e.base calleeFetch ∧
        bytesLoaded (linkedBytes disp) e.base e.cpu.mem ∧
        canonical calleeBase = true ∧
        (∀ s i, calleeFetch s = some i → e.fetch s = some i) ∧
        (∀ (s7 : Cpu),
          s7.ms = none →
          s7.rip = calleeBase →
          s7.regs.get .rdi = addr a.validator →
          s7.regs.get .rsi = addr tmpSlot →
          s7.regs.get .rsp = e.cpu.regs.get .rsp - 64#64 →
          s7.flags.df = false →
          (∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g) →
          s7.mem.readSize .q (s7.regs.get .rsp) = e.base + 33#64 →
          (∀ p, ¬stack e p → s7.mem.read p = m p) →
          bytesLoaded (linkedBytes disp) e.base s7.mem →
          (∀ j < 8, s7.mem.read (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 j) =
            (addr a.validator).extractLsb' (8 * j) 8) →
          (∀ j < 8, s7.mem.read (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 (8 + j)) =
            (addr a.balance).extractLsb' (8 * j) 8) →
          (∀ j < 8, s7.mem.read (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 (16 + j)) =
            (addr a.epoch).extractLsb' (8 * j) 8) →
          (∀ j < 8, s7.mem.read (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 (24 + j)) =
            (addr a.out).extractLsb' (8 * j) 8) →
          (∀ j < 8, s7.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
            m (e.cpu.regs.get .rsp + BitVec.ofNat 64 j)) →
          ∃ fc trC,
            Run calleeFetch s7 trC fc ∧
            closes 0 trC = true ∧
            fc.ms = none ∧
            fc.rip = e.base + 33#64 ∧
            fc.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 ∧
            fc.flags.df = false ∧
            (∀ g ∈ sysvCalleeSaved, fc.regs.get g = e.cpu.regs.get g) ∧
            HoldsU64 fc.mem.read tmpSlot (if credBool m a then 1 else 0) ∧
            (∀ p, ¬stack e p → fc.mem.read p = m p) ∧
            (∀ j < 8, fc.mem.read (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 j) =
              (addr a.validator).extractLsb' (8 * j) 8) ∧
            (∀ j < 8, fc.mem.read (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 (8 + j)) =
              (addr a.balance).extractLsb' (8 * j) 8) ∧
            (∀ j < 8, fc.mem.read (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 (16 + j)) =
              (addr a.epoch).extractLsb' (8 * j) 8) ∧
            (∀ j < 8, fc.mem.read (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 (24 + j)) =
              (addr a.out).extractLsb' (8 * j) 8) ∧
            (∀ j < 8, fc.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
              m (e.cpu.regs.get .rsp + BitVec.ofNat 64 j)) ∧
            bytesLoaded (linkedBytes disp) e.base fc.mem ∧
            trC.length = (if isElectraOrLater a.fork then
              (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 19 else 27)
              else 6) ∧
            dataBytes e false (observe s7 (trC.map Prod.snd)) =
              (if isElectraOrLater a.fork then
                (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
                  [addr (a.validator + 48)]
                else
                  [addr (a.validator + 48), addr (a.validator + 48)])
              else
                [addr (a.validator + 48)]).filter (fun p => !decide (stack e p) && !decide (code e p)) ∧
            dataBytes e true (observe s7 (trC.map Prod.snd)) = [] ∧
            calls e (observe s7 (trC.map Prod.snd)) =
              (if isElectraOrLater a.fork then
                (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
                  ["lantern_has_eth1_withdrawal_credential"]
                else
                  ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential"])
              else
                []) ∧
            (∀ x ∈ observe s7 (trC.map Prod.snd),
              (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ e.bound) ∧
            e.calleeName calleeBase =
              (if isElectraOrLater a.fork then "lantern_has_execution_withdrawal_credential"
              else "lantern_has_eth1_withdrawal_credential")) := by
    by_cases hfk : isElectraOrLater a.fork = true
    · -- Electra..Gloas branch (`HasExecEnv`)
      have hExec : HasExecEnv e := by simpa [HasForkEnv, hfk] using hfkEnv
      rcases hExec with ⟨heo, hval, htext, cExecBase, c1Base, c2Base, c3Base,
        hdisp, hdisp1, hdisp2, hcExecName, hc1Name, hc2Name,
        hAuthE, hAuth1, hAuth3, hdisj0E, hdisj01, hdisj03, hdisjE1, hdisjE3, hdisj13, hC2Branches⟩
      have hdisj0E' : ∀ p, (p - e.base).toNat < bytes1.size → ¬((p - cExecBase).toNat < cExecBytes.size) :=
        fun p hp => hdisj0E p (by simpa [code, htext] using hp)
      have hdisj01' : ∀ p, (p - e.base).toNat < bytes1.size → ¬((p - c1Base).toNat < c1Bytes.size) :=
        fun p hp => hdisj01 p (by simpa [code, htext] using hp)
      have hdisj03' : ∀ p, (p - e.base).toNat < bytes1.size → ¬((p - c3Base).toNat < c3Bytes.size) :=
        fun p hp => hdisj03 p (by simpa [code, htext] using hp)
      have hb120 : e.bound = 120 := by change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound; simp [hbound, hfk]
      rcases hC2Branches with
        ⟨hc3rel, hAuth2, hdisj02, hdisjE2, hdisj12, hdisj23, hfetch, hload⟩ |
        ⟨hdisp3, hAuth2, hdisj02, hdisjE2, hdisj12, hdisj23, hfetch, hload⟩
      · -- Case 1: Linux ELF c2Bytes0
        have hdisj02' : ∀ p, (p - e.base).toNat < bytes1.size → ¬((p - c2Base).toNat < c2Bytes0.size) :=
          fun p hp => hdisj02 p (by simpa [code, htext] using hp)
        have hloadPair : bytesLoaded (linkedBytes (cExecBase - (e.base + 33#64))) e.base e.cpu.mem ∧
            bytesLoaded (cExecLinkedBytes (c1Base - (cExecBase + 23#64)) (c2Base - (cExecBase + 47#64))) cExecBase e.cpu.mem ∧
            bytesLoaded c1Bytes c1Base e.cpu.mem ∧
            bytesLoaded c2Bytes0 c2Base e.cpu.mem ∧
            bytesLoaded c3Bytes c3Base e.cpu.mem := by
          simpa [hload] using hadm.loaded
        obtain ⟨hloadCaller, hloadE0, hload1_0, hload2_0, hload3_0⟩ := hloadPair
        have hcanonE : canonical cExecBase = true := by
          have hc := bytesLoaded_canonical_at hloadE0 0 (by rw [cExecLinkedBytes_size]; omega)
          rw [show (BitVec.ofNat 64 0 : Val) = 0#64 from rfl, BitVec.add_zero] at hc; exact hc
        let fetchCallee := cExecCombinedFetch
          (cExecLinkedBytes (c1Base - (cExecBase + 23#64)) (c2Base - (cExecBase + 47#64)))
          (cExecInstrAt (c1Base - (cExecBase + 23#64)) (c2Base - (cExecBase + 47#64)))
          cExecBase c1Base (c2CombinedFetch c2Bytes0 c2InstrAt0 c2Base c3Base)
        refine ⟨cExecBase, fetchCallee, hdisp, heo, hval, by simpa [bytes0_size, bytes1_size] using htext,
          hfetch, hloadCaller, hcanonE, fun s i hf => ?_, ?_⟩
        · rw [hfetch]
          exact fetchAt_exec_lift e.base cExecBase c1Base c2Base c3Base _ _ _
            (fun _ _ h => c2InstrAt0_lt h) hdisj0E' hdisj01' hdisj02' hdisj03' s i hf
        · intro s7 hlive7 hpc7 hrdi7 hrsi7 hrsp7 hdf7 hsaved7 hret7 hmem_noStk7 hload7
            hs7_0 hs7_8 hs7_16 hs7_24 hs7_ret
          have hstack_no_c : ∀ {bs : ByteArray} {b : Val},
              (∀ p, stack e p → ¬((p - b).toNat < bs.size)) →
              bs.size < 2 ^ 64 →
              bytesLoaded bs b e.cpu.mem → bytesLoaded bs b s7.mem := by
            intro bs b hno hsz ⟨hfit, hb⟩
            refine ⟨hfit, fun k => ⟨(hb k).1, ?_⟩⟩
            have hnot : ¬stack e (b + BitVec.ofNat 64 k.val) := fun hst =>
              hno _ hst (by
                rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (Nat.lt_trans k.isLt hsz)]; exact k.isLt)
            rw [hmem_noStk7 _ hnot, ← hadm.memory]; exact (hb k).2
          have hloadE7 : bytesLoaded (cExecLinkedBytes _ _) cExecBase s7.mem :=
            hstack_no_c (fun p hp hc => (hAuthE p (by rwa [cExecLinkedBytes_size] at hc)).2.2 (hadm.stackPerm p hp).2)
              (by rw [cExecLinkedBytes_size]; omega) hloadE0
          have hload1_7 : bytesLoaded c1Bytes c1Base s7.mem :=
            hstack_no_c (fun p hp hc => (hAuth1 p hc).2.2 (hadm.stackPerm p hp).2) (by decide) hload1_0
          have hload2_7 : bytesLoaded c2Bytes0 c2Base s7.mem :=
            hstack_no_c (fun p hp hc => (hAuth2 p hc).2.2 (hadm.stackPerm p hp).2) (by decide) hload2_0
          have hload3_7 : bytesLoaded c3Bytes c3Base s7.mem :=
            hstack_no_c (fun p hp hc => (hAuth3 p hc).2.2 (hadm.stackPerm p hp).2) (by decide) hload3_0
          let eExec : Contract.Env :=
            { base := cExecBase
              textSize := cExecBytes.size
              fetch := fetchCallee
              loaded := fun mem =>
                bytesLoaded (cExecLinkedBytes (c1Base - (cExecBase + 23#64)) (c2Base - (cExecBase + 47#64))) cExecBase mem ∧
                bytesLoaded c1Bytes c1Base mem ∧
                bytesLoaded c2Bytes0 c2Base mem ∧
                bytesLoaded c3Bytes c3Base mem
              valid := True
              calleeName := e.calleeName
              cpu := s7
              authority := e.authority
              bound := 56
              entryOffset := 0 }
          let cExecArgs : HasExecutionWithdrawalCredential.Args := ⟨a.validator, tmpSlot⟩
          have hcExecEnt : HasExecutionWithdrawalCredential.spec.entry s7.mem.read cExecArgs :=
            ⟨hval8, hfitVal, htmp_8, htmp_fit, htmp_apart⟩
          have hcExecFix : Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.fixEnv eExec := by
            refine ⟨rfl, rfl, rfl, c1Base, c2Base, c3Base, hdisp1, hdisp2, hc1Name, hc2Name,
              hAuth1, hAuth3, ?_, ?_, hdisj13, Or.inl ⟨hc3rel, hAuth2, ?_, hdisj12, hdisj23, rfl, rfl⟩⟩
            · intro p hp; exact hdisjE1 p (by simpa [code, eExec] using hp)
            · intro p hp; exact hdisjE3 p (by simpa [code, eExec] using hp)
            · intro p hp; exact hdisjE2 p (by simpa [code, eExec] using hp)
          have hcExecStack_sub : ∀ p, stack eExec p → stack e p := by
            intro p hp
            change (p - (s7.regs.get .rsp + 8 - BitVec.ofNat 64 56)).toNat < 56 at hp
            unfold stack stackLow; rw [hrsp7] at hp; rw [hb120]
            have hlow1 : e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 56 = e.cpu.regs.get .rsp - 112#64 := by bv_omega
            have hlow2 : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 120 = e.cpu.regs.get .rsp - 112#64 := val_add8_sub120 _
            rw [hlow1] at hp; rw [hlow2]; omega
          have hcExecAdm : Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.machine.admissible
              eExec s7.mem.read cExecArgs := by
            refine ⟨hcExecFix, ?_, rfl⟩
            refine
              { valid := trivial
                loaded := ⟨hloadE7, hload1_7, hload2_7, hload3_7⟩
                live := hlive7
                pc := by simpa [eExec] using hpc7
                memory := fun _ => rfl
                argCount := by simp [HasExecutionWithdrawalCredential.argsList]
                argFit := by
                  intro x hx
                  simp only [cExecArgs, HasExecutionWithdrawalCredential.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · unfold Fits at hfitVal; omega
                  · unfold Fits at htmp_fit; omega
                argValues := by
                  intro i hi
                  match i with
                  | 0 => simpa [eExec, cExecArgs, HasExecutionWithdrawalCredential.argsList, sysvArgRegs] using hrdi7
                  | 1 => simpa [eExec, cExecArgs, HasExecutionWithdrawalCredential.argsList, sysvArgRegs] using hrsi7
                  | _ + 2 => change _ < 2 at hi; omega
                direction := hdf7
                aligned := by rw [hrsp7]; exact val_sub_64_aligned _ hrsp0_ge hadm.aligned
                stackFits := by
                  have hsf120 : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 := by rw [← hb120]; exact hsf.1
                  rw [hrsp7]; exact val_sub_64_stackFits _ hrsp0_ge hrsp0_le 56 (by omega)
                returnCanonical := by
                  rw [hret7]
                  exact bytesLoaded_canonical_at hload7 33 (by rw [linkedBytes_size]; omega)
                stackApart := fun p hp => by
                  have hp' := hcExecStack_sub p hp
                  refine ⟨fun hc => (hAuthE p hc).2.2 (hadm.stackPerm p hp').2,
                    fun hr => hstack_no_read p hp' (Or.inl hr), fun hw => ?_⟩
                  change Within tmpSlot 8 p at hw
                  change (p - (s7.regs.get .rsp + 8 - BitVec.ofNat 64 56)).toNat < 56 at hp
                  rw [hrsp7, val_sub_64_add8_sub56] at hp
                  have hsf120 : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 := by rw [← hb120]; exact hsf.1
                  have hlt : p.toNat < (e.cpu.regs.get .rsp).toNat - 56 :=
                    lt_sub_56_of_sub_112 p (e.cpu.regs.get .rsp) (by omega) hp
                  unfold Within at hw
                  have htmp : tmpSlot = (e.cpu.regs.get .rsp).toNat - 24 := by
                    unfold tmpSlot; exact val_sub_24_toNat _ (by omega)
                  omega
                dataApart := fun p hp hc => (hAuthE p hc).2.2 (hadm.stackPerm p (htmp_sub p hp)).2
                codePerm := fun p hc => ⟨(hAuthE p hc).1, (hAuthE p hc).2.1⟩
                stackPerm := fun p hp => hadm.stackPerm p (hcExecStack_sub p hp)
                readPerm := fun p hp => hadm.readPerm p (Or.inl hp)
                writePerm := fun p hp => hadm.stackPerm p (htmp_sub p hp) }
          obtain ⟨⟨fc, runC, trC, hrunC, hclC, rfl⟩, hForallC⟩ :=
            Lantern.X86_64.lantern_has_execution_withdrawal_credential.equal eExec s7.mem.read cExecArgs hcExecEnt hcExecAdm
          obtain ⟨hGC, hRetC⟩ := hForallC fc (project eExec fc trC) ⟨trC, hrunC, hclC, rfl⟩
          have hvalRead7 : ∀ p, Within a.validator 128 p → s7.mem.read p = m p :=
            fun p hp => hmem_noStk7 p (fun hst => hstack_no_read p hst (Or.inl hp))
          have hcanonRet7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
            rw [hret7]; exact bytesLoaded_canonical_at hload7 33 (by rw [linkedBytes_size]; omega)
          obtain ⟨hfc_live, htrLen, htrReads, htrWrites, htrCalls⟩ :=
            exec_trace_info e m a hent hadm hbound hfk cExecBase c1Base c2Base c3Base
              (Or.inl ⟨rfl, rfl, hc3rel⟩) hc1Name hc2Name hdisjE1 hdisjE2 hdisjE3 hdisj12 hdisj13 hdisj23
              hAuthE hAuth1 hAuth2 hAuth3 s7 trC fc hloadE7 hload1_7 hload2_7 hload3_7
              hlive7 hpc7 hrdi7 (by rw [hrsi7, htmp_addr]) hrsp7 hdf7 hvalRead7 hcanonRet7 hrunC hclC
          have hfc_out : ∀ p, ¬Within tmpSlot 8 p → ¬stack eExec p → fc.mem.read p = s7.mem.read p :=
            fun p hnw hnst => hGC.unchanged p hnw (fun h => h) hnst
          have hfc_not_eExec_32 : ∀ off : Nat, off < 32 →
              ¬stack eExec (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off) := by
            intro off hoff hst
            change (_ - (s7.regs.get .rsp + 8 - BitVec.ofNat 64 56)).toNat < 56 at hst; rw [hrsp7] at hst
            have hlow : e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 56 = e.cpu.regs.get .rsp - 112#64 := by bv_omega
            rw [hlow] at hst
            have hsub : (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off - (e.cpu.regs.get .rsp - 112#64)).toNat = 56 + off := by
              rw [show e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off - (e.cpu.regs.get .rsp - 112#64) =
                BitVec.ofNat 64 (56 + off) from by bv_omega, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hst; omega
          have hfc_not_tmp_32 : ∀ off : Nat, off < 32 →
              ¬Within tmpSlot 8 (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off) := by
            intro off hoff hw
            unfold Within at hw
            rw [val_sub_56_add_off_toNat _ (by omega) off (by omega)] at hw
            have htmp : tmpSlot = (e.cpu.regs.get .rsp).toNat - 24 := by unfold tmpSlot; exact val_sub_24_toNat _ (by omega)
            omega
          have hfc_not_eExec_ret : ∀ j < 8,
              ¬stack eExec (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
            intro j hj hst
            change (_ - (s7.regs.get .rsp + 8 - BitVec.ofNat 64 56)).toNat < 56 at hst; rw [hrsp7] at hst
            have hlow : e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 56 = e.cpu.regs.get .rsp - 112#64 := by bv_omega
            rw [hlow] at hst
            have hsub : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 112#64)).toNat = 112 + j := by
              rw [show e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 112#64) =
                BitVec.ofNat 64 (112 + j) from by bv_omega, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hst; omega
          have hfc_not_tmp_ret : ∀ j < 8,
              ¬Within tmpSlot 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
            intro j hj hw
            unfold Within at hw
            have hadd : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat + j := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hadd] at hw
            have htmp : tmpSlot = (e.cpu.regs.get .rsp).toNat - 24 := by unfold tmpSlot; exact val_sub_24_toNat _ (by omega)
            omega
          have hcred_eq : HasExecutionWithdrawalCredential.hasExecutionBool s7.mem.read cExecArgs =
              credBool m a := by
            simp only [credBool, hfk, ↓reduceIte, HasExecutionWithdrawalCredential.hasExecutionBool_eq, cExecArgs]
            have hr48 : s7.mem.read (addr (a.validator + 48)) = m (addr (a.validator + 48)) :=
              hvalRead7 _ (by
                unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitVal; omega)]; omega)
            simp only [hr48]
          have hfc_hold : HoldsU64 fc.mem.read tmpSlot (if credBool m a then 1 else 0) := by
            have hres := hGC.result.2
            change HoldsU64 fc.mem.read tmpSlot
              (if HasExecutionWithdrawalCredential.hasExecutionBool s7.mem.read cExecArgs then 1 else 0) at hres
            rwa [hcred_eq] at hres
          have hfc_load : bytesLoaded (linkedBytes (cExecBase - (e.base + 33#64))) e.base fc.mem := by
            obtain ⟨hfitB, hkb⟩ := hload7
            refine ⟨hfitB, fun k => ⟨(hkb k).1, ?_⟩⟩
            have hnotS : ¬stack e (e.base + BitVec.ofNat 64 k.val) := by
              intro hst; apply hstack_no_code _ hst
              change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
              have hkl : k.val < 88 := by rw [← linkedBytes_size _]; exact k.isLt
              rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [htext, bytes1_size]; exact hkl
            rw [hfc_out _ (fun hw => hnotS (htmp_sub _ hw)) (fun hs => hnotS (hcExecStack_sub _ hs))]
            exact (hkb k).2
          have hfc_stkLe : ∀ x ∈ observe s7 (trC.map Prod.snd),
              (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ e.bound := by
            intro x hx
            have hsu : stackUse eExec (observe s7 (trC.map Prod.snd)) ≤ 56 := hGC.stack
            have hxle : (s7.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 56 := by
              unfold stackUse at hsu
              exact (foldl_max_le _ 0 (observe s7 (trC.map Prod.snd)) 56 hsu).2 x hx
            have hdiff : e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp =
                64#64 + (s7.regs.get .rsp + 8 - x.1.regs.get .rsp) :=
              bitvec_add_sub_64 (e.cpu.regs.get .rsp) (s7.regs.get .rsp) (x.1.regs.get .rsp) hrsp7
            rw [hdiff, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega), hb120]
            omega
          refine ⟨fc, trC, hrunC, hclC, hfc_live, ?_, ?_, hRetC.2.2.2, ?_, hfc_hold, ?_, ?_, ?_, ?_, ?_, ?_,
            hfc_load, ?_, ?_, htrWrites, ?_, hfc_stkLe, ?_⟩
          · rw [hRetC.1, hret7]
          · rw [hRetC.2.1, hrsp7]; bv_omega
          · intro g hg; rw [hRetC.2.2.1 g hg, hsaved7 g hg]
          · intro p hp
            rw [hfc_out p (fun hw => hp (htmp_sub p hw)) (fun hs => hp (hcExecStack_sub p hs)), hmem_noStk7 p hp]
          · intro j hj
            rw [hfc_out _ (hfc_not_tmp_32 j (by omega)) (hfc_not_eExec_32 j (by omega))]; exact hs7_0 j hj
          · intro j hj
            rw [hfc_out _ (hfc_not_tmp_32 (8 + j) (by omega)) (hfc_not_eExec_32 (8 + j) (by omega))]; exact hs7_8 j hj
          · intro j hj
            rw [hfc_out _ (hfc_not_tmp_32 (16 + j) (by omega)) (hfc_not_eExec_32 (16 + j) (by omega))]; exact hs7_16 j hj
          · intro j hj
            rw [hfc_out _ (hfc_not_tmp_32 (24 + j) (by omega)) (hfc_not_eExec_32 (24 + j) (by omega))]; exact hs7_24 j hj
          · intro j hj
            rw [hfc_out _ (hfc_not_tmp_ret j hj) (hfc_not_eExec_ret j hj)]; exact hs7_ret j hj
          · simp [hfk, htrLen]
          · simp only [hfk, ↓reduceIte]; rw [htrReads]
            cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> rfl
          · simp only [hfk, ↓reduceIte]; rw [htrCalls]
          · simp [hfk, hcExecName]
      · -- Case 2: Windows/macOS c2LinkedBytes1
        have hdisj02' : ∀ p, (p - e.base).toNat < bytes1.size → ¬((p - c2Base).toNat < (c2LinkedBytes1 (c3Base - (c2Base + 9#64))).size) := by
          rw [c2LinkedBytes1_size]
          intro p hp; exact hdisj02 p (by simpa [code, htext] using hp)
        have hloadPair : bytesLoaded (linkedBytes (cExecBase - (e.base + 33#64))) e.base e.cpu.mem ∧
            bytesLoaded (cExecLinkedBytes (c1Base - (cExecBase + 23#64)) (c2Base - (cExecBase + 47#64))) cExecBase e.cpu.mem ∧
            bytesLoaded c1Bytes c1Base e.cpu.mem ∧
            bytesLoaded (c2LinkedBytes1 (c3Base - (c2Base + 9#64))) c2Base e.cpu.mem ∧
            bytesLoaded c3Bytes c3Base e.cpu.mem := by
          simpa [hload] using hadm.loaded
        obtain ⟨hloadCaller, hloadE0, hload1_0, hload2_0, hload3_0⟩ := hloadPair
        have hcanonE : canonical cExecBase = true := by
          have hc := bytesLoaded_canonical_at hloadE0 0 (by rw [cExecLinkedBytes_size]; omega)
          rw [show (BitVec.ofNat 64 0 : Val) = 0#64 from rfl, BitVec.add_zero] at hc; exact hc
        let disp3 := c3Base - (c2Base + 9#64)
        let fetchCallee := cExecCombinedFetch
          (cExecLinkedBytes (c1Base - (cExecBase + 23#64)) (c2Base - (cExecBase + 47#64)))
          (cExecInstrAt (c1Base - (cExecBase + 23#64)) (c2Base - (cExecBase + 47#64)))
          cExecBase c1Base (c2CombinedFetch (c2LinkedBytes1 disp3) (c2InstrAt1 disp3) c2Base c3Base)
        refine ⟨cExecBase, fetchCallee, hdisp, heo, hval, by simpa [bytes0_size, bytes1_size] using htext,
          hfetch, hloadCaller, hcanonE, fun s i hf => ?_, ?_⟩
        · rw [hfetch]
          exact fetchAt_exec_lift e.base cExecBase c1Base c2Base c3Base _ _ _
            (fun _ _ h => by rw [c2LinkedBytes1_size]; exact c2InstrAt1_lt h)
            hdisj0E' hdisj01' hdisj02' hdisj03' s i hf
        · intro s7 hlive7 hpc7 hrdi7 hrsi7 hrsp7 hdf7 hsaved7 hret7 hmem_noStk7 hload7
            hs7_0 hs7_8 hs7_16 hs7_24 hs7_ret
          have hstack_no_c : ∀ {bs : ByteArray} {b : Val},
              (∀ p, stack e p → ¬((p - b).toNat < bs.size)) →
              bs.size < 2 ^ 64 →
              bytesLoaded bs b e.cpu.mem → bytesLoaded bs b s7.mem := by
            intro bs b hno hsz ⟨hfit, hb⟩
            refine ⟨hfit, fun k => ⟨(hb k).1, ?_⟩⟩
            have hnot : ¬stack e (b + BitVec.ofNat 64 k.val) := fun hst =>
              hno _ hst (by
                rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (Nat.lt_trans k.isLt hsz)]; exact k.isLt)
            rw [hmem_noStk7 _ hnot, ← hadm.memory]; exact (hb k).2
          have hloadE7 : bytesLoaded (cExecLinkedBytes _ _) cExecBase s7.mem :=
            hstack_no_c (fun p hp hc => (hAuthE p (by rwa [cExecLinkedBytes_size] at hc)).2.2 (hadm.stackPerm p hp).2)
              (by rw [cExecLinkedBytes_size]; omega) hloadE0
          have hload1_7 : bytesLoaded c1Bytes c1Base s7.mem :=
            hstack_no_c (fun p hp hc => (hAuth1 p hc).2.2 (hadm.stackPerm p hp).2) (by decide) hload1_0
          have hload2_7 : bytesLoaded (c2LinkedBytes1 disp3) c2Base s7.mem :=
            hstack_no_c (fun p hp hc => (hAuth2 p (by rwa [c2LinkedBytes1_size] at hc)).2.2 (hadm.stackPerm p hp).2)
              (by rw [c2LinkedBytes1_size]; omega) hload2_0
          have hload3_7 : bytesLoaded c3Bytes c3Base s7.mem :=
            hstack_no_c (fun p hp hc => (hAuth3 p hc).2.2 (hadm.stackPerm p hp).2) (by decide) hload3_0
          let eExec : Contract.Env :=
            { base := cExecBase
              textSize := cExecBytes.size
              fetch := fetchCallee
              loaded := fun mem =>
                bytesLoaded (cExecLinkedBytes (c1Base - (cExecBase + 23#64)) (c2Base - (cExecBase + 47#64))) cExecBase mem ∧
                bytesLoaded c1Bytes c1Base mem ∧
                bytesLoaded (c2LinkedBytes1 disp3) c2Base mem ∧
                bytesLoaded c3Bytes c3Base mem
              valid := True
              calleeName := e.calleeName
              cpu := s7
              authority := e.authority
              bound := 56
              entryOffset := 0 }
          let cExecArgs : HasExecutionWithdrawalCredential.Args := ⟨a.validator, tmpSlot⟩
          have hcExecEnt : HasExecutionWithdrawalCredential.spec.entry s7.mem.read cExecArgs :=
            ⟨hval8, hfitVal, htmp_8, htmp_fit, htmp_apart⟩
          have hcExecFix : Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.fixEnv eExec := by
            refine ⟨rfl, rfl, rfl, c1Base, c2Base, c3Base, hdisp1, hdisp2, hc1Name, hc2Name,
              hAuth1, hAuth3, ?_, ?_, hdisj13, Or.inr ⟨hdisp3, hAuth2, ?_, hdisj12, hdisj23, rfl, rfl⟩⟩
            · intro p hp; exact hdisjE1 p (by simpa [code, eExec] using hp)
            · intro p hp; exact hdisjE3 p (by simpa [code, eExec] using hp)
            · intro p hp; exact hdisjE2 p (by simpa [code, eExec] using hp)
          have hcExecStack_sub : ∀ p, stack eExec p → stack e p := by
            intro p hp
            change (p - (s7.regs.get .rsp + 8 - BitVec.ofNat 64 56)).toNat < 56 at hp
            unfold stack stackLow; rw [hrsp7] at hp; rw [hb120]
            have hlow1 : e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 56 = e.cpu.regs.get .rsp - 112#64 := by bv_omega
            have hlow2 : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 120 = e.cpu.regs.get .rsp - 112#64 := val_add8_sub120 _
            rw [hlow1] at hp; rw [hlow2]; omega
          have hcExecAdm : Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.machine.admissible
              eExec s7.mem.read cExecArgs := by
            refine ⟨hcExecFix, ?_, rfl⟩
            refine
              { valid := trivial
                loaded := ⟨hloadE7, hload1_7, hload2_7, hload3_7⟩
                live := hlive7
                pc := by simpa [eExec] using hpc7
                memory := fun _ => rfl
                argCount := by simp [HasExecutionWithdrawalCredential.argsList]
                argFit := by
                  intro x hx
                  simp only [cExecArgs, HasExecutionWithdrawalCredential.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · unfold Fits at hfitVal; omega
                  · unfold Fits at htmp_fit; omega
                argValues := by
                  intro i hi
                  match i with
                  | 0 => simpa [eExec, cExecArgs, HasExecutionWithdrawalCredential.argsList, sysvArgRegs] using hrdi7
                  | 1 => simpa [eExec, cExecArgs, HasExecutionWithdrawalCredential.argsList, sysvArgRegs] using hrsi7
                  | _ + 2 => change _ < 2 at hi; omega
                direction := hdf7
                aligned := by rw [hrsp7]; exact val_sub_64_aligned _ hrsp0_ge hadm.aligned
                stackFits := by
                  have hsf120 : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 := by rw [← hb120]; exact hsf.1
                  rw [hrsp7]; exact val_sub_64_stackFits _ hrsp0_ge hrsp0_le 56 (by omega)
                returnCanonical := by
                  rw [hret7]
                  exact bytesLoaded_canonical_at hload7 33 (by rw [linkedBytes_size]; omega)
                stackApart := fun p hp => by
                  have hp' := hcExecStack_sub p hp
                  refine ⟨fun hc => (hAuthE p hc).2.2 (hadm.stackPerm p hp').2,
                    fun hr => hstack_no_read p hp' (Or.inl hr), fun hw => ?_⟩
                  change Within tmpSlot 8 p at hw
                  change (p - (s7.regs.get .rsp + 8 - BitVec.ofNat 64 56)).toNat < 56 at hp
                  rw [hrsp7, val_sub_64_add8_sub56] at hp
                  have hsf120 : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 := by rw [← hb120]; exact hsf.1
                  have hlt : p.toNat < (e.cpu.regs.get .rsp).toNat - 56 :=
                    lt_sub_56_of_sub_112 p (e.cpu.regs.get .rsp) (by omega) hp
                  unfold Within at hw
                  have htmp : tmpSlot = (e.cpu.regs.get .rsp).toNat - 24 := by
                    unfold tmpSlot; exact val_sub_24_toNat _ (by omega)
                  omega
                dataApart := fun p hp hc => (hAuthE p hc).2.2 (hadm.stackPerm p (htmp_sub p hp)).2
                codePerm := fun p hc => ⟨(hAuthE p hc).1, (hAuthE p hc).2.1⟩
                stackPerm := fun p hp => hadm.stackPerm p (hcExecStack_sub p hp)
                readPerm := fun p hp => hadm.readPerm p (Or.inl hp)
                writePerm := fun p hp => hadm.stackPerm p (htmp_sub p hp) }
          obtain ⟨⟨fc, runC, trC, hrunC, hclC, rfl⟩, hForallC⟩ :=
            Lantern.X86_64.lantern_has_execution_withdrawal_credential.equal eExec s7.mem.read cExecArgs hcExecEnt hcExecAdm
          obtain ⟨hGC, hRetC⟩ := hForallC fc (project eExec fc trC) ⟨trC, hrunC, hclC, rfl⟩
          have hvalRead7 : ∀ p, Within a.validator 128 p → s7.mem.read p = m p :=
            fun p hp => hmem_noStk7 p (fun hst => hstack_no_read p hst (Or.inl hp))
          have hcanonRet7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
            rw [hret7]; exact bytesLoaded_canonical_at hload7 33 (by rw [linkedBytes_size]; omega)
          obtain ⟨hfc_live, htrLen, htrReads, htrWrites, htrCalls⟩ :=
            exec_trace_info e m a hent hadm hbound hfk cExecBase c1Base c2Base c3Base
              (Or.inr ⟨rfl, rfl, hdisp3⟩) hc1Name hc2Name hdisjE1 hdisjE2 hdisjE3 hdisj12 hdisj13 hdisj23
              hAuthE hAuth1 hAuth2 hAuth3 s7 trC fc hloadE7 hload1_7 hload2_7 hload3_7
              hlive7 hpc7 hrdi7 (by rw [hrsi7, htmp_addr]) hrsp7 hdf7 hvalRead7 hcanonRet7 hrunC hclC
          have hfc_out : ∀ p, ¬Within tmpSlot 8 p → ¬stack eExec p → fc.mem.read p = s7.mem.read p :=
            fun p hnw hnst => hGC.unchanged p hnw (fun h => h) hnst
          have hfc_not_eExec_32 : ∀ off : Nat, off < 32 →
              ¬stack eExec (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off) := by
            intro off hoff hst
            change (_ - (s7.regs.get .rsp + 8 - BitVec.ofNat 64 56)).toNat < 56 at hst; rw [hrsp7] at hst
            have hlow : e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 56 = e.cpu.regs.get .rsp - 112#64 := by bv_omega
            rw [hlow] at hst
            have hsub : (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off - (e.cpu.regs.get .rsp - 112#64)).toNat = 56 + off := by
              rw [show e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off - (e.cpu.regs.get .rsp - 112#64) =
                BitVec.ofNat 64 (56 + off) from by bv_omega, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hst; omega
          have hfc_not_tmp_32 : ∀ off : Nat, off < 32 →
              ¬Within tmpSlot 8 (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off) := by
            intro off hoff hw
            unfold Within at hw
            rw [val_sub_56_add_off_toNat _ (by omega) off (by omega)] at hw
            have htmp : tmpSlot = (e.cpu.regs.get .rsp).toNat - 24 := by unfold tmpSlot; exact val_sub_24_toNat _ (by omega)
            omega
          have hfc_not_eExec_ret : ∀ j < 8,
              ¬stack eExec (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
            intro j hj hst
            change (_ - (s7.regs.get .rsp + 8 - BitVec.ofNat 64 56)).toNat < 56 at hst; rw [hrsp7] at hst
            have hlow : e.cpu.regs.get .rsp - 64#64 + 8 - BitVec.ofNat 64 56 = e.cpu.regs.get .rsp - 112#64 := by bv_omega
            rw [hlow] at hst
            have hsub : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 112#64)).toNat = 112 + j := by
              rw [show e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 112#64) =
                BitVec.ofNat 64 (112 + j) from by bv_omega, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hst; omega
          have hfc_not_tmp_ret : ∀ j < 8,
              ¬Within tmpSlot 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
            intro j hj hw
            unfold Within at hw
            have hadd : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat + j := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hadd] at hw
            have htmp : tmpSlot = (e.cpu.regs.get .rsp).toNat - 24 := by unfold tmpSlot; exact val_sub_24_toNat _ (by omega)
            omega
          have hcred_eq : HasExecutionWithdrawalCredential.hasExecutionBool s7.mem.read cExecArgs =
              credBool m a := by
            simp only [credBool, hfk, ↓reduceIte, HasExecutionWithdrawalCredential.hasExecutionBool_eq, cExecArgs]
            have hr48 : s7.mem.read (addr (a.validator + 48)) = m (addr (a.validator + 48)) :=
              hvalRead7 _ (by
                unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitVal; omega)]; omega)
            simp only [hr48]
          have hfc_hold : HoldsU64 fc.mem.read tmpSlot (if credBool m a then 1 else 0) := by
            have hres := hGC.result.2
            change HoldsU64 fc.mem.read tmpSlot
              (if HasExecutionWithdrawalCredential.hasExecutionBool s7.mem.read cExecArgs then 1 else 0) at hres
            rwa [hcred_eq] at hres
          have hfc_load : bytesLoaded (linkedBytes (cExecBase - (e.base + 33#64))) e.base fc.mem := by
            obtain ⟨hfitB, hkb⟩ := hload7
            refine ⟨hfitB, fun k => ⟨(hkb k).1, ?_⟩⟩
            have hnotS : ¬stack e (e.base + BitVec.ofNat 64 k.val) := by
              intro hst; apply hstack_no_code _ hst
              change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
              have hkl : k.val < 88 := by rw [← linkedBytes_size _]; exact k.isLt
              rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [htext, bytes1_size]; exact hkl
            rw [hfc_out _ (fun hw => hnotS (htmp_sub _ hw)) (fun hs => hnotS (hcExecStack_sub _ hs))]
            exact (hkb k).2
          have hfc_stkLe : ∀ x ∈ observe s7 (trC.map Prod.snd),
              (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ e.bound := by
            intro x hx
            have hsu : stackUse eExec (observe s7 (trC.map Prod.snd)) ≤ 56 := hGC.stack
            have hxle : (s7.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 56 := by
              unfold stackUse at hsu
              exact (foldl_max_le _ 0 (observe s7 (trC.map Prod.snd)) 56 hsu).2 x hx
            have hdiff : e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp =
                64#64 + (s7.regs.get .rsp + 8 - x.1.regs.get .rsp) :=
              bitvec_add_sub_64 (e.cpu.regs.get .rsp) (s7.regs.get .rsp) (x.1.regs.get .rsp) hrsp7
            rw [hdiff, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega), hb120]
            omega
          refine ⟨fc, trC, hrunC, hclC, hfc_live, ?_, ?_, hRetC.2.2.2, ?_, hfc_hold, ?_, ?_, ?_, ?_, ?_, ?_,
            hfc_load, ?_, ?_, htrWrites, ?_, hfc_stkLe, ?_⟩
          · rw [hRetC.1, hret7]
          · rw [hRetC.2.1, hrsp7]; bv_omega
          · intro g hg; rw [hRetC.2.2.1 g hg, hsaved7 g hg]
          · intro p hp
            rw [hfc_out p (fun hw => hp (htmp_sub p hw)) (fun hs => hp (hcExecStack_sub p hs)), hmem_noStk7 p hp]
          · intro j hj
            rw [hfc_out _ (hfc_not_tmp_32 j (by omega)) (hfc_not_eExec_32 j (by omega))]; exact hs7_0 j hj
          · intro j hj
            rw [hfc_out _ (hfc_not_tmp_32 (8 + j) (by omega)) (hfc_not_eExec_32 (8 + j) (by omega))]; exact hs7_8 j hj
          · intro j hj
            rw [hfc_out _ (hfc_not_tmp_32 (16 + j) (by omega)) (hfc_not_eExec_32 (16 + j) (by omega))]; exact hs7_16 j hj
          · intro j hj
            rw [hfc_out _ (hfc_not_tmp_32 (24 + j) (by omega)) (hfc_not_eExec_32 (24 + j) (by omega))]; exact hs7_24 j hj
          · intro j hj
            rw [hfc_out _ (hfc_not_tmp_ret j hj) (hfc_not_eExec_ret j hj)]; exact hs7_ret j hj
          · simp [hfk, htrLen]
          · simp only [hfk, ↓reduceIte]; rw [htrReads]
            cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> rfl
          · simp only [hfk, ↓reduceIte]; rw [htrCalls]
          · simp [hfk, hcExecName]
    · -- Capella..Deneb branch (`HasEth1Env`)
      have hfkFalse : isElectraOrLater a.fork = false := Bool.eq_false_iff.mpr hfk
      have hEth1 : HasEth1Env e := by simpa [HasForkEnv, hfkFalse] using hfkEnv
      rcases hEth1 with ⟨heo, hval, htext, c1Base, hdisp, hc1Name, hAuth1, hdisj01, hfetch, hload⟩
      have hdisj01' : ∀ p, (p - e.base).toNat < bytes0.size → ¬((p - c1Base).toNat < c1Bytes.size) :=
        fun p hp => hdisj01 p (by simpa [code, htext] using hp)
      have hb72 : e.bound = 72 := by change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound; simp [hbound, hfkFalse]
      have hloadPair : bytesLoaded (linkedBytes (c1Base - (e.base + 33#64))) e.base e.cpu.mem ∧
          bytesLoaded c1Bytes c1Base e.cpu.mem := by
        simpa [hload] using hadm.loaded
      obtain ⟨hloadCaller, hload1_0⟩ := hloadPair
      have hcanon1 : canonical c1Base = true := by
        have hc := bytesLoaded_canonical_at hload1_0 0 (by decide)
        rw [show (BitVec.ofNat 64 0 : Val) = 0#64 from rfl, BitVec.add_zero] at hc; exact hc
      refine ⟨c1Base, fetchAt c1Bytes c1InstrAt c1Base, hdisp, heo, hval, htext, hfetch, hloadCaller,
        hcanon1, fun s i hf => ?_, ?_⟩
      · rw [hfetch]; exact fetchAt_eth1_lift e.base c1Base _ hdisj01' s i hf
      · intro s7 hlive7 hpc7 hrdi7 hrsi7 hrsp7 hdf7 hsaved7 hret7 hmem_noStk7 hload7
          hs7_0 hs7_8 hs7_16 hs7_24 hs7_ret
        have hload1_7 : bytesLoaded c1Bytes c1Base s7.mem := by
          obtain ⟨hfit1, hb1⟩ := hload1_0
          refine ⟨hfit1, fun k => ⟨(hb1 k).1, ?_⟩⟩
          have hnot : ¬stack e (c1Base + BitVec.ofNat 64 k.val) := fun hst =>
            (hAuth1 _ (by
              have hkl : k.val < c1Bytes.size := k.isLt
              have hkl15 : k.val < 15 := by simpa [c1Bytes_size] using hkl
              rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              exact hkl)).2.2 (hadm.stackPerm _ hst).2
          rw [hmem_noStk7 _ hnot, ← hadm.memory]; exact (hb1 k).2
        let eC1 : Contract.Env :=
          { base := c1Base
            textSize := c1Bytes.size
            fetch := fetchAt c1Bytes c1InstrAt c1Base
            loaded := fun mem => bytesLoaded c1Bytes c1Base mem
            valid := True
            calleeName := e.calleeName
            cpu := s7
            authority := e.authority
            bound := 8
            entryOffset := 0 }
        let c1Args : HasEth1WithdrawalCredential.Args := ⟨a.validator, tmpSlot⟩
        have hc1Ent : HasEth1WithdrawalCredential.spec.entry s7.mem.read c1Args :=
          ⟨hval8, hfitVal, htmp_8, htmp_fit, htmp_apart⟩
        have hc1Fix : Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.fixEnv eC1 :=
          ⟨⟨none, .mainnet, some .capella, 0⟩, by decide, rfl, rfl, rfl, rfl, rfl⟩
        have hc1Stack_sub : ∀ p, stack eC1 p → stack e p := by
          intro p hp
          change (p - (s7.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
          unfold stack stackLow; rw [hrsp7] at hp; rw [hb72]
          rw [val_sub64_add8_sub8] at hp; rw [val_add8_sub72]; omega
        have hsf72 := hsf; rw [hb72] at hsf72
        have hc1Adm : Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.machine.admissible
            eC1 s7.mem.read c1Args := by
          refine ⟨hc1Fix, ?_, rfl⟩
          refine
            { valid := trivial
              loaded := hload1_7
              live := hlive7
              pc := by simpa [eC1] using hpc7
              memory := fun _ => rfl
              argCount := by simp [HasEth1WithdrawalCredential.argsList]
              argFit := by
                intro x hx
                simp only [c1Args, HasEth1WithdrawalCredential.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · unfold Fits at hfitVal; omega
                · unfold Fits at htmp_fit; omega
              argValues := by
                intro i hi
                match i with
                | 0 => simpa [eC1, c1Args, HasEth1WithdrawalCredential.argsList, sysvArgRegs] using hrdi7
                | 1 => simpa [eC1, c1Args, HasEth1WithdrawalCredential.argsList, sysvArgRegs] using hrsi7
                | _ + 2 => change _ < 2 at hi; omega
              direction := hdf7
              aligned := by rw [hrsp7]; exact val_sub_64_aligned _ (by omega) hadm.aligned
              stackFits := by
                rw [hrsp7]; exact val_sub_64_stackFits _ (by omega) hrsp0_le 8 hsf72.1
              returnCanonical := by
                rw [hret7]; exact bytesLoaded_canonical_at hload7 33 (by rw [linkedBytes_size]; omega)
              stackApart := fun p hp => by
                have hp' := hc1Stack_sub p hp
                refine ⟨fun hc => (hAuth1 p hc).2.2 (hadm.stackPerm p hp').2,
                  fun hr => hstack_no_read p hp' (Or.inl hr), fun hw => ?_⟩
                change Within tmpSlot 8 p at hw
                change (p - (s7.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
                rw [hrsp7, val_sub64_add8_sub8] at hp
                have hlt : p.toNat < (e.cpu.regs.get .rsp).toNat - 56 :=
                  lt_sub_56_of_sub_64 p (e.cpu.regs.get .rsp) hrsp0_ge hp
                unfold Within at hw
                have htmp : tmpSlot = (e.cpu.regs.get .rsp).toNat - 24 := by
                  unfold tmpSlot; exact val_sub_24_toNat _ (by omega)
                omega
              dataApart := fun p hp hc => (hAuth1 p hc).2.2 (hadm.stackPerm p (htmp_sub p hp)).2
              codePerm := fun p hc => ⟨(hAuth1 p hc).1, (hAuth1 p hc).2.1⟩
              stackPerm := fun p hp => hadm.stackPerm p (hc1Stack_sub p hp)
              readPerm := fun p hp => hadm.readPerm p (Or.inl hp)
              writePerm := fun p hp => hadm.stackPerm p (htmp_sub p hp) }
        obtain ⟨⟨fc, runC, trC, hrunC, hclC, rfl⟩, hForallC⟩ :=
          Lantern.X86_64.lantern_has_eth1_withdrawal_credential.equal eC1 s7.mem.read c1Args hc1Ent hc1Adm
        obtain ⟨hGC, hRetC⟩ := hForallC fc (project eC1 fc trC) ⟨trC, hrunC, hclC, rfl⟩
        have hdisjOutC1 : ∀ k < 15, ¬Within tmpSlot 8 (c1Base + BitVec.ofNat 64 k) := by
          intro k hk hw
          exact (hAuth1 _ (by
            rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; rw [c1Bytes_size]; exact hk)).2.2
            (hadm.stackPerm _ (htmp_sub _ hw)).2
        have hdisjStkC1 : ∀ j < 8, ¬Within tmpSlot 8 (s7.regs.get .rsp + BitVec.ofNat 64 j) := by
          intro j hj hw
          rw [hrsp7] at hw; unfold Within at hw
          rw [val_sub_64_add_off_toNat _ hrsp0_ge j (by omega)] at hw
          have htmp : tmpSlot = (e.cpu.regs.get .rsp).toNat - 24 := by
            unfold tmpSlot; exact val_sub_24_toNat _ (by omega)
          omega
        have hcanonRet7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
          rw [hret7]; exact bytesLoaded_canonical_at hload7 33 (by rw [linkedBytes_size]; omega)
        obtain ⟨hfc_live, htrLen, htrReads, htrWrites, htrCalls, htrRsp⟩ :=
          eth1_trace_info hload1_7 hlive7 hpc7 (by rw [hrsi7, htmp_addr]) htmp_fit hdisjOutC1 hdisjStkC1
            hcanonRet7 hrunC hclC
        have hfc_out : ∀ p, ¬Within tmpSlot 8 p → ¬stack eC1 p → fc.mem.read p = s7.mem.read p :=
          fun p hnw hnst => hGC.unchanged p hnw (fun h => h) hnst
        have hfc_not_eC1_32 : ∀ off : Nat, off < 32 →
            ¬stack eC1 (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off) := by
          intro off hoff hst
          change (_ - (s7.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hst
          rw [hrsp7, val_sub64_add8_sub8] at hst
          have hsub : (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off - (e.cpu.regs.get .rsp - 64#64)).toNat = 8 + off := by
            rw [show e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off - (e.cpu.regs.get .rsp - 64#64) =
              BitVec.ofNat 64 (8 + off) from by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hst; omega
        have hfc_not_tmp_32 : ∀ off : Nat, off < 32 →
            ¬Within tmpSlot 8 (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off) := by
          intro off hoff hw
          unfold Within at hw
          rw [val_sub_56_add_off_toNat _ (by omega) off (by omega)] at hw
          have htmp : tmpSlot = (e.cpu.regs.get .rsp).toNat - 24 := by unfold tmpSlot; exact val_sub_24_toNat _ (by omega)
          omega
        have hfc_not_eC1_ret : ∀ j < 8,
            ¬stack eC1 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          intro j hj hst
          change (_ - (s7.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hst
          rw [hrsp7, val_sub64_add8_sub8] at hst
          have hsub : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 64#64)).toNat = 64 + j := by
            rw [show e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 64#64) =
              BitVec.ofNat 64 (64 + j) from by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hst; omega
        have hfc_not_tmp_ret : ∀ j < 8,
            ¬Within tmpSlot 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          intro j hj hw
          unfold Within at hw
          have hadd : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat + j := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hadd] at hw
          have htmp : tmpSlot = (e.cpu.regs.get .rsp).toNat - 24 := by unfold tmpSlot; exact val_sub_24_toNat _ (by omega)
          omega
        have hcred_eq : HasEth1WithdrawalCredential.hasEth1Bool s7.mem.read c1Args = credBool m a := by
          simp only [credBool, hfkFalse, Bool.false_eq_true, ↓reduceIte,
            HasEth1WithdrawalCredential.hasEth1Bool_eq, c1Args]
          have hr48 : s7.mem.read (addr (a.validator + 48)) = m (addr (a.validator + 48)) :=
            hmem_noStk7 _ (fun hst => hstack_no_read _ hst (Or.inl (by
              unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitVal; omega)]; omega)))
          simp only [hr48]
        have hfc_hold : HoldsU64 fc.mem.read tmpSlot (if credBool m a then 1 else 0) := by
          have hres := hGC.result.2
          change HoldsU64 fc.mem.read tmpSlot
            (if HasEth1WithdrawalCredential.hasEth1Bool s7.mem.read c1Args then 1 else 0) at hres
          rwa [hcred_eq] at hres
        have hfc_load : bytesLoaded (linkedBytes (c1Base - (e.base + 33#64))) e.base fc.mem := by
          obtain ⟨hfitB, hkb⟩ := hload7
          refine ⟨hfitB, fun k => ⟨(hkb k).1, ?_⟩⟩
          have hnotS : ¬stack e (e.base + BitVec.ofNat 64 k.val) := by
            intro hst; apply hstack_no_code _ hst
            change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
            have hkl : k.val < 88 := by rw [← linkedBytes_size _]; exact k.isLt
            rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [htext, bytes0_size]; exact hkl
          rw [hfc_out _ (fun hw => hnotS (htmp_sub _ hw)) (fun hs => hnotS (hc1Stack_sub _ hs))]
          exact (hkb k).2
        have hfc_dataR : dataBytes e false (observe s7 (trC.map Prod.snd)) =
            [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (code e p)) := by
          unfold dataBytes; rw [htrReads]
          have hrdi7' : s7.regs.get .rdi + 48#64 = addr (a.validator + 48) := by
            rw [hrdi7, addr_add_nat a.validator 48 (by unfold Fits at hfitVal; omega)]
          have hrsp7_in : ∀ j < 8, stack e (s7.regs.get .rsp + BitVec.ofNat 64 j) := by
            intro j hj; rw [hrsp7]
            rw [show e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j =
              e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound + BitVec.ofNat 64 j from by
              rw [hb72]; bv_omega]
            exact hstackIn j (by rw [hb72]; omega)
          have hret_empty : (((⟨false, s7.regs.get .rsp, 8⟩ : DataAccess).addresses).filter
              fun p => !decide (stack e p) && !decide (code e p)) = [] := by
            simpa using filter_stack_addresses_nil e [⟨false, s7.regs.get .rsp, 8⟩] (fun d hd j hj => by
              simp only [List.mem_singleton] at hd; subst hd; exact hrsp7_in j hj)
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
            hret_empty, List.append_nil]
          simp [DataAccess.addresses, hrdi7']
        have hfc_dataW : dataBytes e true (observe s7 (trC.map Prod.snd)) = [] := by
          unfold dataBytes; rw [htrWrites]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
            List.filter_eq_nil_iff, List.mem_map, List.mem_range]
          rintro p ⟨j, hj, rfl⟩
          rw [hrsi7]
          simp [htmp_in j hj]
        have hfc_calls : calls e (observe s7 (trC.map Prod.snd)) = [] :=
          calls_eq_nil_of_no_call e _ htrCalls
        have hfc_stkLe : ∀ x ∈ observe s7 (trC.map Prod.snd),
            (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ e.bound := by
          intro x hx
          rw [htrRsp x hx, hrsp7, hb72]
          have hsub : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 64#64) = 72#64 := by bv_omega
          rw [hsub]; decide
        refine ⟨fc, trC, hrunC, hclC, hfc_live, ?_, ?_, hRetC.2.2.2, ?_, hfc_hold, ?_, ?_, ?_, ?_, ?_, ?_,
          hfc_load, ?_, ?_, hfc_dataW, ?_, hfc_stkLe, ?_⟩
        · rw [hRetC.1, hret7]
        · rw [hRetC.2.1, hrsp7]; bv_omega
        · intro g hg; rw [hRetC.2.2.1 g hg, hsaved7 g hg]
        · intro p hp
          rw [hfc_out p (fun hw => hp (htmp_sub p hw)) (fun hs => hp (hc1Stack_sub p hs)), hmem_noStk7 p hp]
        · intro j hj
          rw [hfc_out _ (hfc_not_tmp_32 j (by omega)) (hfc_not_eC1_32 j (by omega))]; exact hs7_0 j hj
        · intro j hj
          rw [hfc_out _ (hfc_not_tmp_32 (8 + j) (by omega)) (hfc_not_eC1_32 (8 + j) (by omega))]; exact hs7_8 j hj
        · intro j hj
          rw [hfc_out _ (hfc_not_tmp_32 (16 + j) (by omega)) (hfc_not_eC1_32 (16 + j) (by omega))]; exact hs7_16 j hj
        · intro j hj
          rw [hfc_out _ (hfc_not_tmp_32 (24 + j) (by omega)) (hfc_not_eC1_32 (24 + j) (by omega))]; exact hs7_24 j hj
        · intro j hj
          rw [hfc_out _ (hfc_not_tmp_ret j hj) (hfc_not_eC1_ret j hj)]; exact hs7_ret j hj
        · simp [hfkFalse, htrLen]
        · simp only [hfkFalse, Bool.false_eq_true, ↓reduceIte]; exact hfc_dataR
        · simp only [hfkFalse, Bool.false_eq_true, ↓reduceIte]; exact hfc_calls
        · simp [hfkFalse, hc1Name]
  -- Now execute the 7-instruction prefix `(i0..i28)`, the callee, and the 15-instruction suffix `(i33..i87)`!
  obtain ⟨calleeBase, calleeFetch, hdisp_se, heo, hval, htext, hfetch_eq, hload0, hcanonCallee,
    hCalleeLift, hCalleeExec⟩ := hPrefixSetup
  let disp := calleeBase - (e.base + 33#64)
  have hFetchCaller : ∀ (sc : Cpu) (off : Nat) (ins : Instr),
      bytesLoaded (linkedBytes disp) e.base sc.mem →
      sc.rip = e.base + BitVec.ofNat 64 off →
      instrAt disp off = some ins →
      off + ins.len ≤ (linkedBytes disp).size →
      e.fetch sc = some ins := by
    intro sc off ins hld hrip hi hlen
    have h := fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base sc off ins hld hrip hi hlen
      (by rw [linkedBytes_size] at hlen; omega)
    rw [hfetch_eq]; simp only [combinedFetch]; dsimp only [disp] at h; rw [h]
  let s0 := e.cpu
  have hlive0 : s0.ms = none := hadm.live
  have hpc0 : s0.rip = e.base + BitVec.ofNat 64 0 := by
    change e.cpu.rip = e.base + BitVec.ofNat 64 0
    rw [hadm.pc, heo]
  have hf0 : e.fetch s0 = some i0 :=
    hFetchCaller s0 0 i0 hload0 hpc0 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i0 s0 := ⟨_, rfl⟩
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrsp1, hother1⟩ := step_sub_rsp s0 56#64 4 hlive0 (by decide)
  rw [← hs1_eq] at hlive1 hmem1 hrip1 hdf1 hrsp1 hother1
  have hpc1 : s1.rip = e.base + BitVec.ofNat 64 4 := by rw [hrip1, hpc0, BitVec.add_assoc]; rfl
  have hrsp1_eq : s1.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := hrsp1
  have hmem1' : s1.mem = e.cpu.mem := hmem1
  have hload1 : bytesLoaded (linkedBytes disp) e.base s1.mem := by rw [hmem1']; exact hload0
  have hf1 : e.fetch s1 = some i4 :=
    hFetchCaller s1 4 i4 hload1 hpc1 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i4 s1 := ⟨_, rfl⟩
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hregs2⟩ := step_mov_store_rsp s1 0#64 .rdi 4 hlive1
  rw [← hs2_eq] at hlive2 hmem2 hrip2 hdf2 hregs2
  have hpc2 : s2.rip = e.base + BitVec.ofNat 64 8 := by rw [hrip2, hpc1, BitVec.add_assoc]; rfl
  have hmem2' : s2.mem = s1.mem.writeN (e.cpu.regs.get .rsp - 56#64 + 0#64) (addr a.validator) 8 := by
    rw [hmem2, hrsp1_eq, hother1 .rdi (by decide), hrdi0]
  have hmem_pres_pre : ∀ (off : Nat) (v : Val) (mem : Mem), off + 8 ≤ 64 →
      bytesLoaded (linkedBytes disp) e.base mem →
      bytesLoaded (linkedBytes disp) e.base (mem.writeN (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off) v 8) := by
    intro off v mem hoff ⟨hfitB, hbB⟩
    refine ⟨hfitB, fun k => ⟨(hbB k).1, ?_⟩⟩
    rw [writeN_read_outside _ _ _ _ 8 (fun j hj heq => by
      have hst : stack e (e.base + BitVec.ofNat 64 k.val) := by
        rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hstack64In (off + j) (by omega)
      apply hstack_no_code _ hst
      change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
      have hkl : k.val < 88 := by rw [← linkedBytes_size _]; exact k.isLt
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [htext]; cases isElectraOrLater a.fork <;> simp only [bytes0_size] <;> exact hkl)]
    exact (hbB k).2
  have hload2 : bytesLoaded (linkedBytes disp) e.base s2.mem := by
    rw [hmem2']; exact hmem_pres_pre 0 (addr a.validator) s1.mem (by omega) hload1
  have hf2 : e.fetch s2 = some i8 :=
    hFetchCaller s2 8 i8 hload2 hpc2 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i8 s2 := ⟨_, rfl⟩
  obtain ⟨hlive3, hmem3, hrip3, hdf3, hregs3⟩ := step_mov_store_rsp s2 8#64 .rsi 5 hlive2
  rw [← hs3_eq] at hlive3 hmem3 hrip3 hdf3 hregs3
  have hpc3 : s3.rip = e.base + BitVec.ofNat 64 13 := by rw [hrip3, hpc2, BitVec.add_assoc]; rfl
  have hmem3' : s3.mem = s2.mem.writeN (e.cpu.regs.get .rsp - 56#64 + 8#64) (addr a.balance) 8 := by
    rw [hmem3, hregs2, hrsp1_eq, hother1 .rsi (by decide), hrsi0]
  have hload3 : bytesLoaded (linkedBytes disp) e.base s3.mem := by
    rw [hmem3']; exact hmem_pres_pre 8 (addr a.balance) s2.mem (by omega) hload2
  have hf3 : e.fetch s3 = some i13 :=
    hFetchCaller s3 13 i13 hload3 hpc3 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i13 s3 := ⟨_, rfl⟩
  obtain ⟨hlive4, hmem4, hrip4, hdf4, hregs4⟩ := step_mov_store_rsp s3 16#64 .rdx 5 hlive3
  rw [← hs4_eq] at hlive4 hmem4 hrip4 hdf4 hregs4
  have hpc4 : s4.rip = e.base + BitVec.ofNat 64 18 := by rw [hrip4, hpc3, BitVec.add_assoc]; rfl
  have hmem4' : s4.mem = s3.mem.writeN (e.cpu.regs.get .rsp - 56#64 + 16#64) (addr a.epoch) 8 := by
    rw [hmem4, hregs3, hregs2, hrsp1_eq, hother1 .rdx (by decide), hrdx0]
  have hload4 : bytesLoaded (linkedBytes disp) e.base s4.mem := by
    rw [hmem4']; exact hmem_pres_pre 16 (addr a.epoch) s3.mem (by omega) hload3
  have hf4 : e.fetch s4 = some i18 :=
    hFetchCaller s4 18 i18 hload4 hpc4 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i18 s4 := ⟨_, rfl⟩
  obtain ⟨hlive5, hmem5, hrip5, hdf5, hregs5⟩ := step_mov_store_rsp s4 24#64 .rcx 5 hlive4
  rw [← hs5_eq] at hlive5 hmem5 hrip5 hdf5 hregs5
  have hpc5 : s5.rip = e.base + BitVec.ofNat 64 23 := by rw [hrip5, hpc4, BitVec.add_assoc]; rfl
  have hmem5' : s5.mem = s4.mem.writeN (e.cpu.regs.get .rsp - 56#64 + 24#64) (addr a.out) 8 := by
    rw [hmem5, hregs4, hregs3, hregs2, hrsp1_eq, hother1 .rcx (by decide), hrcx0]
  have hload5 : bytesLoaded (linkedBytes disp) e.base s5.mem := by
    rw [hmem5']; exact hmem_pres_pre 24 (addr a.out) s4.mem (by omega) hload4
  have hf5 : e.fetch s5 = some i23 :=
    hFetchCaller s5 23 i23 hload5 hpc5 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i23 s5 := ⟨_, rfl⟩
  obtain ⟨hlive6, hmem6, hrip6, hdf6, hrsi6, hother6⟩ := step_lea_rsi_rsp s5 32#64 5 hlive5
  rw [← hs6_eq] at hlive6 hmem6 hrip6 hdf6 hrsi6 hother6
  have hpc6 : s6.rip = e.base + BitVec.ofNat 64 28 := by rw [hrip6, hpc5, BitVec.add_assoc]; rfl
  have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp - 56#64 := by
    rw [hother6 .rsp (by decide), hregs5, hregs4, hregs3, hregs2, hrsp1_eq]
  have hrsi6_eq : s6.regs.get .rsi = addr tmpSlot := by
    rw [hrsi6, hregs5, hregs4, hregs3, hregs2, hrsp1_eq, htmp_addr]; exact val_sub_56_add32_eq _
  have hrdi6 : s6.regs.get .rdi = addr a.validator := by
    rw [hother6 .rdi (by decide), hregs5, hregs4, hregs3, hregs2, hother1 .rdi (by decide), hrdi0]
  have hf6 : e.fetch s6 = some (i28 disp) :=
    hFetchCaller s6 28 (i28 disp) (by rw [hmem6]; exact hload5) hpc6 rfl (by rw [linkedBytes_size]; simp)
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step (i28 disp) s6 := ⟨_, rfl⟩
  have hcanonTgt : canonical (s6.rip + 5#64 + (disp.setWidth 32).signExtend 64) = true := by
    rw [← hdisp_se, hpc6]
    have ht : e.base + BitVec.ofNat 64 28 + 5#64 + disp = calleeBase := bitvec_call_target e.base calleeBase
    rwa [ht]
  have hi28_eq : i28 disp = ⟨.call (.rel ((disp.setWidth 32).signExtend 64)), 5⟩ := by
    rw [← hdisp_se]
  obtain ⟨hlive7, hmem7, hrip7, hdf7, hrsp7, hother7⟩ := by
    have h := step_call_rel s6 ((disp.setWidth 32).signExtend 64) hlive6 hcanonTgt
    simpa [← hi28_eq] using h
  rw [← hs7_eq] at hlive7 hmem7 hrip7 hdf7 hrsp7 hother7
  have hpc7 : s7.rip = calleeBase := by
    rw [hrip7, ← hdisp_se, hpc6]; exact bitvec_call_target e.base calleeBase
  have hrsp7_eq : s7.regs.get .rsp = e.cpu.regs.get .rsp - 64#64 := by
    rw [hrsp7, hrsp6]; exact val_sub56_sub8 _
  have hrdi7 : s7.regs.get .rdi = addr a.validator := by
    rw [hother7 .rdi (by decide), hrdi6]
  have hrsi7 : s7.regs.get .rsi = addr tmpSlot := by
    rw [hother7 .rsi (by decide), hrsi6_eq]
  have hdf7_eq : s7.flags.df = false := by
    rw [hdf7, hdf6, hdf5, hdf4, hdf3, hdf2, hdf1]; exact hadm.direction
  have hsaved7 : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := by
    intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hg1 : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hg2 : g ≠ .rsi := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hother7 g hg1, hother6 g hg2, hregs5, hregs4, hregs3, hregs2, hother1 g hg1]
  have hmem7' : s7.mem = s6.mem.writeN (e.cpu.regs.get .rsp - 64#64) (e.base + 33#64) 8 := by
    rw [hmem7, hrsp6, hpc6, BitVec.add_assoc, val_sub56_sub8]; rfl
  have hret7 : s7.mem.readSize .q (s7.regs.get .rsp) = e.base + 33#64 := by
    rw [hrsp7_eq, hmem7']
    exact readSize_q_writeN_self _ _ _ (by unfold Fits; rw [val_sub_64_toNat _ hrsp0_ge]; omega)
  have hmem_noStk7 : ∀ p, ¬stack e p → s7.mem.read p = m p := by
    intro p hp
    have hnot_pre : ∀ off : Nat, off < 64 → p ≠ e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 off := by
      intro off hoff heq; subst heq; exact hp (hstack64In off hoff)
    have hnot_64 : ∀ j < 8, p ≠ e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j := by
      intro j hj heq; subst heq
      change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound
      cases hfk' : isElectraOrLater a.fork
      · have hsub : e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j =
            e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound + BitVec.ofNat 64 (e.bound - 72 + j) := by
          rw [hbound, hfk']; exact val_sub64_addj_72 _ _
        rw [hsub] at hp; exact hp (hstackIn (e.bound - 72 + j) (by rw [hbound, hfk']; simp; omega))
      · have hsub : e.cpu.regs.get .rsp - 64#64 + BitVec.ofNat 64 j =
            e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound + BitVec.ofNat 64 (e.bound - 72 + j) := by
          rw [hbound, hfk']; exact val_sub64_addj_120 _ _
        rw [hsub] at hp; exact hp (hstackIn (e.bound - 72 + j) (by rw [hbound, hfk']; simp; omega))
    rw [hmem7', writeN_read_outside _ _ _ _ 8 (fun k hk heq => hnot_64 k hk heq)]
    rw [hmem6, hmem5', writeN_read_outside _ _ _ _ 8 (fun k hk heq => hnot_pre (24 + k) (by omega) (by rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]))]
    rw [hmem4', writeN_read_outside _ _ _ _ 8 (fun k hk heq => hnot_pre (16 + k) (by omega) (by rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]))]
    rw [hmem3', writeN_read_outside _ _ _ _ 8 (fun k hk heq => hnot_pre (8 + k) (by omega) (by rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]))]
    rw [hmem2', writeN_read_outside _ _ _ _ 8 (fun k hk heq => hnot_pre (0 + k) (by omega) (by rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]))]
    rw [hmem1', hadm.memory]
  have hload7 : bytesLoaded (linkedBytes disp) e.base s7.mem := by
    obtain ⟨hfitB, hbB⟩ := hload0
    refine ⟨hfitB, fun k => ⟨(hbB k).1, ?_⟩⟩
    have hnotS : ¬stack e (e.base + BitVec.ofNat 64 k.val) := by
      intro hst; apply hstack_no_code _ hst
      change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
      have hkl : k.val < 88 := by rw [← linkedBytes_size _]; exact k.isLt
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [htext]; cases isElectraOrLater a.fork <;> simp only [bytes0_size] <;> exact hkl
    rw [hmem_noStk7 _ hnotS, ← hadm.memory]
    exact (hbB k).2
  have hs7_0 : ∀ j < 8, s7.mem.read (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 j) =
      (addr a.validator).extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hmem7', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 64#64)).mp (val_sub56_addj_64_8 _ _ ▸ heq))
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at h1; omega)]
    rw [hmem6, hmem5', writeN_read_outside s4.mem (e.cpu.regs.get .rsp - 56#64 + 24#64) (addr a.out) _ 8 (fun k hk heq => bitvec_ne_of_add_lt (e.cpu.regs.get .rsp - 56#64) j 24 (by omega) (by omega) (fun _ _ => by omega) k hk heq)]
    rw [hmem4', writeN_read_outside s3.mem (e.cpu.regs.get .rsp - 56#64 + 16#64) (addr a.epoch) _ 8 (fun k hk heq => bitvec_ne_of_add_lt (e.cpu.regs.get .rsp - 56#64) j 16 (by omega) (by omega) (fun _ _ => by omega) k hk heq)]
    rw [hmem3', writeN_read_outside s2.mem (e.cpu.regs.get .rsp - 56#64 + 8#64) (addr a.balance) _ 8 (fun k hk heq => bitvec_ne_of_add_lt (e.cpu.regs.get .rsp - 56#64) j 8 (by omega) (by omega) (fun _ _ => by omega) k hk heq)]
    rw [hmem2', BitVec.add_zero]
    exact writeN_read_inside_val _ _ _ (by unfold Fits; rw [val_sub_56_toNat _ (by omega)]; omega) j hj
  have hs7_8 : ∀ j < 8, s7.mem.read (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 (8 + j)) =
      (addr a.balance).extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hmem7', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 64#64)).mp (val_sub56_add8j_64_16 _ _ ▸ heq))
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at h1; omega)]
    rw [hmem6, hmem5', writeN_read_outside s4.mem (e.cpu.regs.get .rsp - 56#64 + 24#64) (addr a.out) _ 8 (fun k hk heq => bitvec_ne_of_add_lt (e.cpu.regs.get .rsp - 56#64) (8 + j) 24 (by omega) (by omega) (fun _ _ => by omega) k hk heq)]
    rw [hmem4', writeN_read_outside s3.mem (e.cpu.regs.get .rsp - 56#64 + 16#64) (addr a.epoch) _ 8 (fun k hk heq => bitvec_ne_of_add_lt (e.cpu.regs.get .rsp - 56#64) (8 + j) 16 (by omega) (by omega) (fun _ _ => by omega) k hk heq)]
    rw [hmem3', BitVec.ofNat_add, ← BitVec.add_assoc]
    exact writeN_read_inside_val _ _ _ (by unfold Fits; rw [val_sub_56_add_off_toNat _ (by omega) 8 (by omega)]; omega) j hj
  have hs7_16 : ∀ j < 8, s7.mem.read (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 (16 + j)) =
      (addr a.epoch).extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hmem7', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 64#64)).mp (val_sub56_add16j_64_24 _ _ ▸ heq))
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at h1; omega)]
    rw [hmem6, hmem5', writeN_read_outside s4.mem (e.cpu.regs.get .rsp - 56#64 + 24#64) (addr a.out) _ 8 (fun k hk heq => bitvec_ne_of_add_lt (e.cpu.regs.get .rsp - 56#64) (16 + j) 24 (by omega) (by omega) (fun _ _ => by omega) k hk heq)]
    rw [hmem4', BitVec.ofNat_add, ← BitVec.add_assoc]
    exact writeN_read_inside_val _ _ _ (by unfold Fits; rw [val_sub_56_add_off_toNat _ (by omega) 16 (by omega)]; omega) j hj
  have hs7_24 : ∀ j < 8, s7.mem.read (e.cpu.regs.get .rsp - 56#64 + BitVec.ofNat 64 (24 + j)) =
      (addr a.out).extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hmem7', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 64#64)).mp (val_sub56_add24j_64_32 _ _ ▸ heq))
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at h1; omega)]
    rw [hmem6, hmem5', BitVec.ofNat_add, ← BitVec.add_assoc]
    exact writeN_read_inside_val _ _ _ (by unfold Fits; rw [val_sub_56_add_off_toNat _ (by omega) 24 (by omega)]; omega) j hj
  have hs7_ret : ∀ j < 8, s7.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
      m (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj
    rw [hmem7', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 64#64)).mp (val_addj_sub64_64 _ _ ▸ heq))
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at h1; omega)]
    rw [hmem6, hmem5', writeN_read_outside _ _ _ _ 8 (fun k hk heq =>
      bitvec_ne_of_add_lt _ (56 + j) 24 (by omega) (by omega) (fun _ _ => by omega) k hk (val_addj_sub56_56 _ j ▸ heq))]
    rw [hmem4', writeN_read_outside _ _ _ _ 8 (fun k hk heq =>
      bitvec_ne_of_add_lt _ (56 + j) 16 (by omega) (by omega) (fun _ _ => by omega) k hk (val_addj_sub56_56 _ j ▸ heq))]
    rw [hmem3', writeN_read_outside _ _ _ _ 8 (fun k hk heq =>
      bitvec_ne_of_add_lt _ (56 + j) 8 (by omega) (by omega) (fun _ _ => by omega) k hk (val_addj_sub56_56 _ j ▸ heq))]
    rw [hmem2', writeN_read_outside _ _ _ _ 8 (fun k hk heq =>
      bitvec_ne_of_add_lt _ (56 + j) 0 (by omega) (by omega) (fun _ _ => by omega) k hk (val_addj_sub56_56 _ j ▸ heq))]
    rw [hmem1', hadm.memory]
  obtain ⟨fc, trC, hrunC, hclC, hfc_live, hfc_rip, hfc_rsp, hfc_df, hfc_saved, hfc_hold,
      hfc_noStk, hfc_0, hfc_8, hfc_16, hfc_24, hfc_ret, hfc_load,
      htrC_len, htrC_dataR, htrC_dataW, htrC_calls, htrC_stk, hCalleeName⟩ :=
    hCalleeExec s7 hlive7 hpc7 hrdi7 hrsi7 hrsp7_eq hdf7_eq hsaved7 hret7 hmem_noStk7 hload7
      hs7_0 hs7_8 hs7_16 hs7_24 hs7_ret
  -- Suffix: 15 instructions i33..i87
  have hf8 : e.fetch fc = some i33 :=
    hFetchCaller fc 33 i33 hfc_load (by simpa using hfc_rip) rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = X86.step i33 fc := ⟨_, rfl⟩
  obtain ⟨hlive9, hmem9, hrip9, hdf9, hrdi9, hother9⟩ := step_mov_load_reg fc .rdi .rsp 0#64 4 hfc_live
  rw [← hs9_eq] at hlive9 hmem9 hrip9 hdf9 hrdi9 hother9
  have hpc9 : s9.rip = e.base + BitVec.ofNat 64 37 := by rw [hrip9, hfc_rip, BitVec.add_assoc]; rfl
  have hrdi9_eq : s9.regs.get .rdi = addr a.validator := by
    rw [hrdi9, hfc_rsp, BitVec.add_zero]
    have hfit : Fits (e.cpu.regs.get .rsp - 56#64).toNat 8 := by
      unfold Fits; rw [val_sub_56_toNat _ (by omega)]; omega
    rw [readSize_q_eq_of_bytes fc.mem (fc.mem.writeN (e.cpu.regs.get .rsp - 56#64) (addr a.validator) 8)
      (e.cpu.regs.get .rsp - 56#64) (fun j hj => by
        rw [writeN_read_inside_val _ _ _ hfit j hj]; exact hfc_0 j hj)]
    exact readSize_q_writeN_self _ _ _ hfit
  have hf9 : e.fetch s9 = some i37 :=
    hFetchCaller s9 37 i37 (hmem9 ▸ hfc_load) hpc9 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = X86.step i37 s9 := ⟨_, rfl⟩
  obtain ⟨hlive10, hmem10, hrip10, hdf10, hrax10, hother10⟩ := step_mov_load_reg s9 .rax .rsp 32#64 5 hlive9
  rw [← hs10_eq] at hlive10 hmem10 hrip10 hdf10 hrax10 hother10
  have hpc10 : s10.rip = e.base + BitVec.ofNat 64 42 := by rw [hrip10, hpc9, BitVec.add_assoc]; rfl
  have hrax10_eq : s10.regs.get .rax = BitVec.ofNat 64 (if credBool m a then 1 else 0) := by
    rw [hrax10, hmem9, hother9 .rsp (by decide), hfc_rsp,
      show e.cpu.regs.get .rsp - 56#64 + 32#64 = addr tmpSlot from by rw [htmp_addr]; exact val_sub_56_add32_eq _]
    rw [readSize_q_eq_ofNat_u64At fc.mem fc.mem.read tmpSlot (fun _ => rfl) htmp_fit, hfc_hold.2]
  have hf10 : e.fetch s10 = some i42 :=
    hFetchCaller s10 42 i42 (hmem10 ▸ hmem9 ▸ hfc_load) hpc10 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = X86.step i42 s10 := ⟨_, rfl⟩
  obtain ⟨hlive11, hmem11, hrip11, hdf11, hrdx11, hother11⟩ := step_mov_load_reg s10 .rdx .rsp 16#64 5 hlive10
  rw [← hs11_eq] at hlive11 hmem11 hrip11 hdf11 hrdx11 hother11
  have hpc11 : s11.rip = e.base + BitVec.ofNat 64 47 := by rw [hrip11, hpc10, BitVec.add_assoc]; rfl
  have hrdx11_eq : s11.regs.get .rdx = addr a.epoch := by
    rw [hrdx11, hmem10, hmem9, hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
    have hfit : Fits (e.cpu.regs.get .rsp - 56#64 + 16#64).toNat 8 := by
      unfold Fits; rw [val_sub_56_add_off_toNat _ (by omega) 16 (by omega)]; omega
    rw [readSize_q_eq_of_bytes fc.mem (fc.mem.writeN (e.cpu.regs.get .rsp - 56#64 + 16#64) (addr a.epoch) 8)
      (e.cpu.regs.get .rsp - 56#64 + 16#64) (fun j hj => by
        rw [writeN_read_inside_val _ _ _ hfit j hj, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hfc_16 j hj)]
    exact readSize_q_writeN_self _ _ _ hfit
  have hf11 : e.fetch s11 = some i47 :=
    hFetchCaller s11 47 i47 (hmem11 ▸ hmem10 ▸ hmem9 ▸ hfc_load) hpc11 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = X86.step i47 s11 := ⟨_, rfl⟩
  obtain ⟨hlive12, hmem12, hrip12, hdf12, hrdx12, hother12⟩ := step_mov_load_reg s11 .rdx .rdx 0#64 3 hlive11
  rw [← hs12_eq] at hlive12 hmem12 hrip12 hdf12 hrdx12 hother12
  have hpc12 : s12.rip = e.base + BitVec.ofNat 64 50 := by rw [hrip12, hpc11, BitVec.add_assoc]; rfl
  have hrdx12_eq : s12.regs.get .rdx = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hrdx12, hmem11, hmem10, hmem9, hrdx11_eq, BitVec.add_zero]
    exact readSize_q_u64At_local fc.mem m a.epoch hfitEpoch (fun j hj => hfc_noStk _ (fun hst =>
      hstack_no_read _ hst (Or.inr (Or.inr (within_of_add hfitEpoch hj)))))
  have hf12 : e.fetch s12 = some i50 :=
    hFetchCaller s12 50 i50 (hmem12 ▸ hmem11 ▸ hmem10 ▸ hmem9 ▸ hfc_load) hpc12 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = X86.step i50 s12 := ⟨_, rfl⟩
  obtain ⟨hlive13, hmem13, hrip13, hdf13, hrcx13, hother13⟩ := step_xor_self_d s12 .rcx hlive12
  rw [← hs13_eq] at hlive13 hmem13 hrip13 hdf13 hrcx13 hother13
  have hpc13 : s13.rip = e.base + BitVec.ofNat 64 52 := by rw [hrip13, hpc12, BitVec.add_assoc]; rfl
  have hf13 : e.fetch s13 = some i52 :=
    hFetchCaller s13 52 i52 (hmem13 ▸ hmem12 ▸ hmem11 ▸ hmem10 ▸ hmem9 ▸ hfc_load) hpc13 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s14, hs14_eq⟩ : ∃ s14, s14 = X86.step i52 s13 := ⟨_, rfl⟩
  obtain ⟨hlive14, hmem14, hrip14, hdf14, hflags14, hregs14⟩ := step_cmp_mem_reg_q s13 .rdi .rdx 0x78#64 4 hlive13
  rw [← hs14_eq] at hlive14 hmem14 hrip14 hdf14 hflags14 hregs14
  have hpc14 : s14.rip = e.base + BitVec.ofNat 64 56 := by rw [hrip14, hpc13, BitVec.add_assoc]; rfl
  have hrdi13 : s13.regs.get .rdi = addr a.validator := by
    rw [hother13 .rdi (by decide), hother12 .rdi (by decide), hother11 .rdi (by decide), hother10 .rdi (by decide), hrdi9_eq]
  have hrdx13 : s13.regs.get .rdx = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hother13 .rdx (by decide), hrdx12_eq]
  have hfitVal120 : Fits (a.validator + 120) 8 := by unfold Fits at hfitVal ⊢; omega
  have hmem_val120 : s13.mem.readSize .q (s13.regs.get .rdi + 0x78#64) =
      BitVec.ofNat 64 (u64At m (a.validator + 120)) := by
    rw [hmem13, hmem12, hmem11, hmem10, hmem9, hrdi13,
      show (0x78#64 : Val) = BitVec.ofNat 64 120 from rfl,
      addr_add_nat a.validator 120 (by unfold Fits at hfitVal; omega)]
    exact readSize_q_u64At_local fc.mem m (a.validator + 120) hfitVal120 (fun j hj => hfc_noStk _ (fun hst =>
      hstack_no_read _ hst (Or.inl (addr_add_within_lt a.validator 128 120 hfitVal (by omega) j hj))))
  have hf14 : e.fetch s14 = some i56 :=
    hFetchCaller s14 56 i56 (hmem14 ▸ hmem13 ▸ hmem12 ▸ hmem11 ▸ hmem10 ▸ hmem9 ▸ hfc_load) hpc14 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s15, hs15_eq⟩ : ∃ s15, s15 = X86.step i56 s14 := ⟨_, rfl⟩
  obtain ⟨hlive15, hmem15, hrip15, hdf15, hrax15, hother15⟩ := step_cmov_q s14 .a .rax .rcx 4 hlive14
  rw [← hs15_eq] at hlive15 hmem15 hrip15 hdf15 hrax15 hother15
  have hpc15 : s15.rip = e.base + BitVec.ofNat 64 60 := by rw [hrip15, hpc14, BitVec.add_assoc]; rfl
  have hrax14 : s14.regs.get .rax = BitVec.ofNat 64 (if credBool m a then 1 else 0) := by
    rw [hregs14, hother13 .rax (by decide), hother12 .rax (by decide), hother11 .rax (by decide), hrax10_eq]
  have hrcx14 : s14.regs.get .rcx = 0#64 := by rw [hregs14, hrcx13]
  have hrax15_eq : s15.regs.get .rax =
      BitVec.ofNat 64 (if (credBool m a && decide (u64At m (a.validator + 120) ≤ u64At m a.epoch)) then 1 else 0) := by
    rw [hrax15, hflags14, hmem_val120, hrdx13, cc_a_sub_q, hrax14, hrcx14]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Lantern.Reference.IsFullyWithdrawableValidator.u64At_lt m a.epoch), Nat.mod_eq_of_lt (Lantern.Reference.IsFullyWithdrawableValidator.u64At_lt m (a.validator + 120))]
    by_cases hc : credBool m a = true <;> by_cases hle : u64At m (a.validator + 120) ≤ u64At m a.epoch
    · have hlt : ¬(u64At m a.epoch < u64At m (a.validator + 120)) := by omega
      simp [hc, hle, hlt]
    · have hlt : u64At m a.epoch < u64At m (a.validator + 120) := by omega
      simp [hc, hle, hlt]
    · have hlt : ¬(u64At m a.epoch < u64At m (a.validator + 120)) := by omega
      simp [hc, hle, hlt]
    · have hlt : u64At m a.epoch < u64At m (a.validator + 120) := by omega
      simp [hc, hle, hlt]
  have hf15 : e.fetch s15 = some i60 :=
    hFetchCaller s15 60 i60 (hmem15 ▸ hmem14 ▸ hmem13 ▸ hmem12 ▸ hmem11 ▸ hmem10 ▸ hmem9 ▸ hfc_load) hpc15 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s16, hs16_eq⟩ : ∃ s16, s16 = X86.step i60 s15 := ⟨_, rfl⟩
  obtain ⟨hlive16, hmem16, hrip16, hdf16, hrsi16, hother16⟩ := step_mov_load_reg s15 .rsi .rsp 8#64 5 hlive15
  rw [← hs16_eq] at hlive16 hmem16 hrip16 hdf16 hrsi16 hother16
  have hpc16 : s16.rip = e.base + BitVec.ofNat 64 65 := by rw [hrip16, hpc15, BitVec.add_assoc]; rfl
  have hrsi16_eq : s16.regs.get .rsi = addr a.balance := by
    rw [hrsi16, hmem15, hmem14, hmem13, hmem12, hmem11, hmem10, hmem9,
      hother15 .rsp (by decide), hregs14, hother13 .rsp (by decide), hother12 .rsp (by decide),
      hother11 .rsp (by decide), hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
    have hfit : Fits (e.cpu.regs.get .rsp - 56#64 + 8#64).toNat 8 := by
      unfold Fits; rw [val_sub_56_add_off_toNat _ (by omega) 8 (by omega)]; omega
    rw [readSize_q_eq_of_bytes fc.mem (fc.mem.writeN (e.cpu.regs.get .rsp - 56#64 + 8#64) (addr a.balance) 8)
      (e.cpu.regs.get .rsp - 56#64 + 8#64) (fun j hj => by
        rw [writeN_read_inside_val _ _ _ hfit j hj, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hfc_8 j hj)]
    exact readSize_q_writeN_self _ _ _ hfit
  have hf16 : e.fetch s16 = some i65 :=
    hFetchCaller s16 65 i65 (hmem16 ▸ hmem15 ▸ hmem14 ▸ hmem13 ▸ hmem12 ▸ hmem11 ▸ hmem10 ▸ hmem9 ▸ hfc_load) hpc16 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s17, hs17_eq⟩ : ∃ s17, s17 = X86.step i65 s16 := ⟨_, rfl⟩
  obtain ⟨hlive17, hmem17, hrip17, hdf17, hflags17, hregs17⟩ := step_cmp_mem_imm_q s16 .rsi 0#64 4 hlive16
  rw [← hs17_eq] at hlive17 hmem17 hrip17 hdf17 hflags17 hregs17
  have hpc17 : s17.rip = e.base + BitVec.ofNat 64 69 := by rw [hrip17, hpc16, BitVec.add_assoc]; rfl
  have hmem_bal : s16.mem.readSize .q (s16.regs.get .rsi) = BitVec.ofNat 64 (u64At m a.balance) := by
    rw [hmem16, hmem15, hmem14, hmem13, hmem12, hmem11, hmem10, hmem9, hrsi16_eq]
    exact readSize_q_u64At_local fc.mem m a.balance hfitBal (fun j hj => hfc_noStk _ (fun hst =>
      hstack_no_read _ hst (Or.inr (Or.inl (within_of_add hfitBal hj)))))
  have hf17 : e.fetch s17 = some i69 :=
    hFetchCaller s17 69 i69 (hmem17 ▸ hmem16 ▸ hmem15 ▸ hmem14 ▸ hmem13 ▸ hmem12 ▸ hmem11 ▸ hmem10 ▸ hmem9 ▸ hfc_load) hpc17 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s18, hs18_eq⟩ : ∃ s18, s18 = X86.step i69 s17 := ⟨_, rfl⟩
  obtain ⟨hlive18, hmem18, hrip18, hdf18, hrax18, hother18⟩ := step_cmov_q s17 .e .rax .rcx 4 hlive17
  rw [← hs18_eq] at hlive18 hmem18 hrip18 hdf18 hrax18 hother18
  have hpc18 : s18.rip = e.base + BitVec.ofNat 64 73 := by rw [hrip18, hpc17, BitVec.add_assoc]; rfl
  have hrax17 : s17.regs.get .rax =
      BitVec.ofNat 64 (if (credBool m a && decide (u64At m (a.validator + 120) ≤ u64At m a.epoch)) then 1 else 0) := by
    rw [hregs17, hother16 .rax (by decide), hrax15_eq]
  have hrcx17 : s17.regs.get .rcx = 0#64 := by
    rw [hregs17, hother16 .rcx (by decide), hother15 .rcx (by decide), hrcx14]
  have hrax18_eq : s18.regs.get .rax = BitVec.ofNat 64 (if isFullyWithdrawableBool m a then 1 else 0) := by
    rw [hrax18, hflags17, hmem_bal, cc_e_sub_zero_q, hrax17, hrcx17, isFullyWithdrawableBool_eq]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Reference.IsFullyWithdrawableValidator.u64At_lt m a.balance)]
    by_cases hb0 : u64At m a.balance = 0
    · simp [hb0]
    · have hpos : 0 < u64At m a.balance := Nat.pos_of_ne_zero hb0
      simp [hb0, hpos]
  have hf18 : e.fetch s18 = some i73 :=
    hFetchCaller s18 73 i73 (hmem18 ▸ hmem17 ▸ hmem16 ▸ hmem15 ▸ hmem14 ▸ hmem13 ▸ hmem12 ▸ hmem11 ▸ hmem10 ▸ hmem9 ▸ hfc_load) hpc18 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s19, hs19_eq⟩ : ∃ s19, s19 = X86.step i73 s18 := ⟨_, rfl⟩
  obtain ⟨hlive19, hmem19, hrip19, hdf19, hrcx19, hother19⟩ := step_mov_load_reg s18 .rcx .rsp 24#64 5 hlive18
  rw [← hs19_eq] at hlive19 hmem19 hrip19 hdf19 hrcx19 hother19
  have hpc19 : s19.rip = e.base + BitVec.ofNat 64 78 := by rw [hrip19, hpc18, BitVec.add_assoc]; rfl
  have hrcx19_eq : s19.regs.get .rcx = addr a.out := by
    rw [hrcx19, hmem18, hmem17, hmem16, hmem15, hmem14, hmem13, hmem12, hmem11, hmem10, hmem9,
      hother18 .rsp (by decide), hregs17, hother16 .rsp (by decide), hother15 .rsp (by decide),
      hregs14, hother13 .rsp (by decide), hother12 .rsp (by decide), hother11 .rsp (by decide),
      hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
    have hfit : Fits (e.cpu.regs.get .rsp - 56#64 + 24#64).toNat 8 := by
      unfold Fits; rw [val_sub_56_add_off_toNat _ (by omega) 24 (by omega)]; omega
    rw [readSize_q_eq_of_bytes fc.mem (fc.mem.writeN (e.cpu.regs.get .rsp - 56#64 + 24#64) (addr a.out) 8)
      (e.cpu.regs.get .rsp - 56#64 + 24#64) (fun j hj => by
        rw [writeN_read_inside_val _ _ _ hfit j hj, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hfc_24 j hj)]
    exact readSize_q_writeN_self _ _ _ hfit
  have hf19 : e.fetch s19 = some i78 :=
    hFetchCaller s19 78 i78 (hmem19 ▸ hmem18 ▸ hmem17 ▸ hmem16 ▸ hmem15 ▸ hmem14 ▸ hmem13 ▸ hmem12 ▸ hmem11 ▸ hmem10 ▸ hmem9 ▸ hfc_load) hpc19 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s20, hs20_eq⟩ : ∃ s20, s20 = X86.step i78 s19 := ⟨_, rfl⟩
  obtain ⟨hlive20, hmem20, hrip20, hdf20, hregs20⟩ := step_mov_store_reg0 s19 .rcx .rax 3 hlive19
  rw [← hs20_eq] at hlive20 hmem20 hrip20 hdf20 hregs20
  have hpc20 : s20.rip = e.base + BitVec.ofNat 64 81 := by rw [hrip20, hpc19, BitVec.add_assoc]; rfl
  have hmem20_eq : s20.mem = fc.mem.writeN (addr a.out) (BitVec.ofNat 64 (if isFullyWithdrawableBool m a then 1 else 0)) 8 := by
    rw [hmem20, hrcx19_eq, hother19 .rax (by decide), hrax18_eq,
      hmem19, hmem18, hmem17, hmem16, hmem15, hmem14, hmem13, hmem12, hmem11, hmem10, hmem9]
  have hload20 : bytesLoaded (linkedBytes disp) e.base s20.mem := by
    rw [hmem20_eq]
    obtain ⟨hfitB, hbB⟩ := hfc_load
    refine ⟨hfitB, fun k => ⟨(hbB k).1, ?_⟩⟩
    rw [writeN_read_outside_within _ _ 8 _ hfitOut _ (fun hw => by
      apply hadm.dataApart _ hw
      change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
      have hkl : k.val < 88 := by rw [← linkedBytes_size _]; exact k.isLt
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [htext]; cases isElectraOrLater a.fork <;> simp only [bytes0_size] <;> exact hkl)]
    exact (hbB k).2
  have hf20 : e.fetch s20 = some i81 :=
    hFetchCaller s20 81 i81 hload20 hpc20 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s21, hs21_eq⟩ : ∃ s21, s21 = X86.step i81 s20 := ⟨_, rfl⟩
  obtain ⟨hlive21, hmem21, hrip21, hdf21, hrax21, hother21⟩ := step_xor_self_d s20 .rax hlive20
  rw [← hs21_eq] at hlive21 hmem21 hrip21 hdf21 hrax21 hother21
  have hpc21 : s21.rip = e.base + BitVec.ofNat 64 83 := by rw [hrip21, hpc20, BitVec.add_assoc]; rfl
  have hf21 : e.fetch s21 = some i83 :=
    hFetchCaller s21 83 i83 (hmem21 ▸ hload20) hpc21 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨s22, hs22_eq⟩ : ∃ s22, s22 = X86.step i83 s21 := ⟨_, rfl⟩
  obtain ⟨hlive22, hmem22, hrip22, hdf22, hrsp22, hother22⟩ := step_add_rsp s21 56#64 4 hlive21 (by decide)
  rw [← hs22_eq] at hlive22 hmem22 hrip22 hdf22 hrsp22 hother22
  have hpc22 : s22.rip = e.base + BitVec.ofNat 64 87 := by rw [hrip22, hpc21, BitVec.add_assoc]; rfl
  have hrsp22_eq : s22.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hrsp22, hother21 .rsp (by decide), hregs20, hother19 .rsp (by decide), hother18 .rsp (by decide),
      hregs17, hother16 .rsp (by decide), hother15 .rsp (by decide), hregs14,
      hother13 .rsp (by decide), hother12 .rsp (by decide), hother11 .rsp (by decide),
      hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
    exact val_sub56_add56 _
  have hmem22_eq : s22.mem = s20.mem := by rw [hmem22, hmem21]
  have hcanon22 : canonical (s22.mem.readSize .q (s22.regs.get .rsp)) = true := by
    rw [hmem22_eq, hmem20_eq, hrsp22_eq]
    have hbytes : ∀ j < 8,
        (fc.mem.writeN (addr a.out) (BitVec.ofNat 64 (if isFullyWithdrawableBool m a then 1 else 0)) 8).read
          (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
        e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj
      rw [writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
        have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          have hsub : e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
              e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound + BitVec.ofNat 64 (e.bound - 8 + j) := by
            change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound; change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound; rw [hbound]; cases isElectraOrLater a.fork <;> simp <;> bv_omega
          rw [hsub]; exact hstackIn _ (by change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound; change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound; rw [hbound]; cases isElectraOrLater a.fork <;> simp <;> omega)
        apply hstack_no_write _ hstk
        rw [heq]; exact within_of_add hfitOut hk)]
      rw [hfc_ret j hj, hadm.memory]
    rw [readSize_q_eq_of_bytes _ e.cpu.mem _ hbytes]
    exact hadm.returnCanonical
  have hf22 : e.fetch s22 = some i87 :=
    hFetchCaller s22 87 i87 (hmem22_eq ▸ hload20) hpc22 rfl (by rw [linkedBytes_size]; decide)
  obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step i87 s22 := ⟨_, rfl⟩
  obtain ⟨hliveF, hmemF, hripF, hrspF, hotherF, hdfF⟩ := step_ret s22 hlive22 hcanon22
  rw [← hf_eq] at hliveF hmemF hripF hrspF hotherF hdfF
  -- Combine prefix + callee + suffix trace
  let trPost : List (Val × Instr) :=
    [(fc.rip, i33), (s9.rip, i37), (s10.rip, i42), (s11.rip, i47), (s12.rip, i50),
     (s13.rip, i52), (s14.rip, i56), (s15.rip, i60), (s16.rip, i65), (s17.rip, i69),
     (s18.rip, i73), (s19.rip, i78), (s20.rip, i81), (s21.rip, i83), (s22.rip, i87)]
  let trPre : List (Val × Instr) :=
    [(s0.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i13), (s4.rip, i18), (s5.rip, i23), (s6.rip, i28 disp)]
  let tr : List (Val × Instr) := trPre ++ (trC ++ trPost)
  have hrunC_lifted : Run e.fetch s7 trC fc := run_mono hCalleeLift hrunC
  have hrunPost : Run e.fetch fc trPost f :=
    .step hfc_live hf8 (hs9_eq ▸
      .step hlive9 hf9 (hs10_eq ▸
        .step hlive10 hf10 (hs11_eq ▸
          .step hlive11 hf11 (hs12_eq ▸
            .step hlive12 hf12 (hs13_eq ▸
              .step hlive13 hf13 (hs14_eq ▸
                .step hlive14 hf14 (hs15_eq ▸
                  .step hlive15 hf15 (hs16_eq ▸
                    .step hlive16 hf16 (hs17_eq ▸
                      .step hlive17 hf17 (hs18_eq ▸
                        .step hlive18 hf18 (hs19_eq ▸
                          .step hlive19 hf19 (hs20_eq ▸
                            .step hlive20 hf20 (hs21_eq ▸
                              .step hlive21 hf21 (hs22_eq ▸
                                .step hlive22 hf22 (hf_eq ▸ .nil _)))))))))))))))
  have hrunCPost : Run e.fetch s7 (trC ++ trPost) f := run_append hrunC_lifted hrunPost
  have hrun : Run e.fetch e.cpu tr f :=
    .step hlive0 hf0 (hs1_eq ▸
      .step hlive1 hf1 (hs2_eq ▸
        .step hlive2 hf2 (hs3_eq ▸
          .step hlive3 hf3 (hs4_eq ▸
            .step hlive4 hf4 (hs5_eq ▸
              .step hlive5 hf5 (hs6_eq ▸
                .step hlive6 hf6 (hs7_eq ▸ hrunCPost)))))))
  have hclPost : closes 0 trPost = true := by
    dsimp only [trPost]
    repeat rw [closes_prefix_noncall_nonret (by rfl) (by rfl)]
    rfl
  have hcl : closes 0 tr = true := by
    dsimp only [tr, trPre]
    simp only [List.cons_append, List.nil_append]
    repeat rw [closes_prefix_noncall_nonret (by rfl) (by rfl)]
    exact closes_call_append (by rfl) (by rfl) hclC hclPost
  have hlen : tr.length = stepBound m a := by
    simp only [tr, trPre, trPost, List.length_cons, List.length_nil, List.length_append, htrC_len, stepBound]
    cases isElectraOrLater a.fork
    · simp
    · cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> simp
  have htr_map : tr.map Prod.snd =
      [i0, i4, i8, i13, i18, i23, i28 disp] ++ (trC.map Prod.snd) ++
      [i33, i37, i42, i47, i50, i52, i56, i60, i65, i69, i73, i78, i81, i83, i87] := by
    simp [tr, trPre, trPost, List.map_append]
  let obsPre := [(s0, i0), (s1, i4), (s2, i8), (s3, i13), (s4, i18), (s5, i23), (s6, i28 disp)]
  let obsPost := [(fc, i33), (s9, i37), (s10, i42), (s11, i47), (s12, i50),
    (s13, i52), (s14, i56), (s15, i60), (s16, i65), (s17, i69),
    (s18, i73), (s19, i78), (s20, i81), (s21, i83), (s22, i87)]
  have hobs : observe e.cpu (tr.map Prod.snd) =
      obsPre ++ observe s7 (trC.map Prod.snd) ++ obsPost := by
    rw [htr_map, observe_append, observe_append, List.foldl_append]
    have hp1 : observe e.cpu [i0, i4, i8, i13, i18, i23, i28 disp] = obsPre := by
      rw [observe.eq_def]; dsimp only; rw [← hs1_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs2_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs3_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs4_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs5_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs6_eq]
      rw [observe.eq_def]; rfl
    have hfold_pre : ([i0, i4, i8, i13, i18, i23, i28 disp] : List Instr).foldl (fun st i => X86.step i st) e.cpu = s7 := by
      dsimp only [List.foldl]; rw [← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq, ← hs6_eq, ← hs7_eq]
    have hfold_c : (trC.map Prod.snd).foldl (fun st i => X86.step i st) s7 = fc := run_foldl_eq hrunC
    have hp2 : observe fc [i33, i37, i42, i47, i50, i52, i56, i60, i65, i69, i73, i78, i81, i83, i87] = obsPost := by
      rw [observe.eq_def]; dsimp only; rw [← hs9_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs10_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs11_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs12_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs13_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs14_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs15_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs16_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs17_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs18_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs19_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs20_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs21_eq]
      rw [observe.eq_def]; dsimp only; rw [← hs22_eq]
      rw [observe.eq_def]; rfl
    rw [hp1, hfold_pre, hfold_c, hp2]
  have hPre_acc : accessList obsPre =
      [⟨true, s1.regs.get .rsp + 0#64, 8⟩, ⟨true, s2.regs.get .rsp + 8#64, 8⟩,
       ⟨true, s3.regs.get .rsp + 16#64, 8⟩, ⟨true, s4.regs.get .rsp + 24#64, 8⟩,
       ⟨true, s6.regs.get .rsp - 8#64, 8⟩] := by
    simp [obsPre, accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have hPre_dataR : dataBytes e false obsPre = [] := by
    unfold dataBytes; rw [hPre_acc]; rfl
  have hPre_dataW : dataBytes e true obsPre = [] := by
    have hflt : (accessList obsPre).filter (·.write == true) =
        [⟨true, s1.regs.get .rsp + 0#64, 8⟩, ⟨true, s2.regs.get .rsp + 8#64, 8⟩,
         ⟨true, s3.regs.get .rsp + 16#64, 8⟩, ⟨true, s4.regs.get .rsp + 24#64, 8⟩,
         ⟨true, s6.regs.get .rsp - 8#64, 8⟩] := by rw [hPre_acc]; rfl
    unfold dataBytes; rw [hflt]
    apply filter_stack_addresses_nil
    intro d hd j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · dsimp only at hj; rw [BitVec.add_zero, hrsp1_eq]; exact hstack64In j (by omega)
    · dsimp only at hj; rw [hregs2, hrsp1_eq, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstack64In (8 + j) (by omega)
    · dsimp only at hj; rw [hregs3, hregs2, hrsp1_eq, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstack64In (16 + j) (by omega)
    · dsimp only at hj; rw [hregs4, hregs3, hregs2, hrsp1_eq, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstack64In (24 + j) (by omega)
    · dsimp only at hj; rw [hrsp6, show e.cpu.regs.get .rsp - 56#64 - 8#64 + BitVec.ofNat 64 j =
        e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound + BitVec.ofNat 64 (e.bound - 72 + j) from by
        change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound; change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound; rw [hbound]; cases isElectraOrLater a.fork <;> simp <;> bv_omega]
      exact hstackIn _ (by change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound; change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound; rw [hbound]; cases isElectraOrLater a.fork <;> simp <;> omega)
  have hPre_calls : calls e obsPre =
      [if isElectraOrLater a.fork then "lantern_has_execution_withdrawal_credential"
       else "lantern_has_eth1_withdrawal_credential"] := by
    simp only [obsPre, calls, List.filterMap_cons, List.filterMap_nil, callName]
    change [e.calleeName (s6.rip + 5#64 + disp)] = _
    rw [hpc6, bitvec_call_target e.base calleeBase, hCalleeName]
  have hPost_acc : accessList obsPost =
      [⟨false, fc.regs.get .rsp, 8⟩,
       ⟨false, s9.regs.get .rsp + 32#64, 8⟩,
       ⟨false, s10.regs.get .rsp + 16#64, 8⟩,
       ⟨false, s11.regs.get .rdx, 8⟩,
       ⟨false, s13.regs.get .rdi + 0x78#64, 8⟩,
       ⟨false, s15.regs.get .rsp + 8#64, 8⟩,
       ⟨false, s16.regs.get .rsi, 8⟩,
       ⟨false, s18.regs.get .rsp + 24#64, 8⟩,
       ⟨true, s19.regs.get .rcx, 8⟩,
       ⟨false, s22.regs.get .rsp, 8⟩] := by
    simp [obsPost, accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have hPost_dataR : dataBytes e false obsPost =
      (((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (a.validator + 120) + BitVec.ofNat 64 j)) ++
        (List.range 8).map (fun j => addr a.balance + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    have hflt : (accessList obsPost).filter (·.write == false) =
        [⟨false, fc.regs.get .rsp, 8⟩,
         ⟨false, s9.regs.get .rsp + 32#64, 8⟩,
         ⟨false, s10.regs.get .rsp + 16#64, 8⟩,
         ⟨false, s11.regs.get .rdx, 8⟩,
         ⟨false, s13.regs.get .rdi + 0x78#64, 8⟩,
         ⟨false, s15.regs.get .rsp + 8#64, 8⟩,
         ⟨false, s16.regs.get .rsi, 8⟩,
         ⟨false, s18.regs.get .rsp + 24#64, 8⟩,
         ⟨false, s22.regs.get .rsp, 8⟩] := by rw [hPost_acc]; rfl
    have hstk_nil : ∀ d ∈ ([⟨false, fc.regs.get .rsp, 8⟩,
         ⟨false, s9.regs.get .rsp + 32#64, 8⟩,
         ⟨false, s10.regs.get .rsp + 16#64, 8⟩,
         ⟨false, s15.regs.get .rsp + 8#64, 8⟩,
         ⟨false, s18.regs.get .rsp + 24#64, 8⟩,
         ⟨false, s22.regs.get .rsp, 8⟩] : List DataAccess),
        ∀ j < 8, stack e (d.address + BitVec.ofNat 64 j) := by
      intro d hd j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; rw [hfc_rsp]; exact hstack64In j (by omega)
      · dsimp only; rw [hother9 .rsp (by decide), hfc_rsp, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hstack64In (32 + j) (by omega)
      · dsimp only; rw [hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hstack64In (16 + j) (by omega)
      · dsimp only; rw [hother15 .rsp (by decide), hregs14, hother13 .rsp (by decide), hother12 .rsp (by decide),
          hother11 .rsp (by decide), hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hstack64In (8 + j) (by omega)
      · dsimp only; rw [hother18 .rsp (by decide), hregs17, hother16 .rsp (by decide), hother15 .rsp (by decide),
          hregs14, hother13 .rsp (by decide), hother12 .rsp (by decide), hother11 .rsp (by decide),
          hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hstack64In (24 + j) (by omega)
      · dsimp only; rw [hrsp22_eq]
        change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound
        cases hfk' : isElectraOrLater a.fork
        · rw [show e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
              e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound + BitVec.ofNat 64 (e.bound - 8 + j) from by
            rw [hbound, hfk']; exact val_addj_72_8 _ _]
          exact hstackIn _ (by rw [hbound, hfk']; simp; omega)
        · rw [show e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
              e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound + BitVec.ofNat 64 (e.bound - 8 + j) from by
            rw [hbound, hfk']; exact val_addj_120_8 _ _]
          exact hstackIn _ (by rw [hbound, hfk']; simp; omega)
    have h0 := filter_stack_addresses_nil e [⟨false, fc.regs.get .rsp, 8⟩] (fun d hd j hj => by simp only [List.mem_singleton] at hd; subst hd; exact hstk_nil _ (by simp) j hj)
    have h1 := filter_stack_addresses_nil e [⟨false, s9.regs.get .rsp + 32#64, 8⟩] (fun d hd j hj => by simp only [List.mem_singleton] at hd; subst hd; exact hstk_nil _ (by simp) j hj)
    have h2 := filter_stack_addresses_nil e [⟨false, s10.regs.get .rsp + 16#64, 8⟩] (fun d hd j hj => by simp only [List.mem_singleton] at hd; subst hd; exact hstk_nil _ (by simp) j hj)
    have h5 := filter_stack_addresses_nil e [⟨false, s15.regs.get .rsp + 8#64, 8⟩] (fun d hd j hj => by simp only [List.mem_singleton] at hd; subst hd; exact hstk_nil _ (by simp) j hj)
    have h7 := filter_stack_addresses_nil e [⟨false, s18.regs.get .rsp + 24#64, 8⟩] (fun d hd j hj => by simp only [List.mem_singleton] at hd; subst hd; exact hstk_nil _ (by simp) j hj)
    have h8 := filter_stack_addresses_nil e [⟨false, s22.regs.get .rsp, 8⟩] (fun d hd j hj => by simp only [List.mem_singleton] at hd; subst hd; exact hstk_nil _ (by simp) j hj)
    have hrdi13_off : s13.regs.get .rdi + 0x78#64 = addr (a.validator + 120) := by
      rw [hrdi13, show (0x78#64 : Val) = BitVec.ofNat 64 120 from rfl,
        addr_add_nat a.validator 120 (by unfold Fits at hfitVal; omega)]
    unfold dataBytes; rw [hflt]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses, List.filter_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses] at h0 h1 h2 h5 h7 h8
    rw [h0, h1, h2, h5, h7, h8]
    simp only [List.nil_append, List.append_nil, hrdx11_eq, hrdi13_off, hrsi16_eq, List.append_assoc]
  have hPost_dataW : dataBytes e true obsPost =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    have hflt : (accessList obsPost).filter (·.write == true) = [⟨true, s19.regs.get .rcx, 8⟩] := by
      rw [hPost_acc]; rfl
    unfold dataBytes; rw [hflt]
    simp [DataAccess.addresses, hrcx19_eq]
  have hPost_calls : calls e obsPost = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    dsimp only [obsPost] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hDataR : dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
      (if isElectraOrLater a.fork then
        if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then [addr (a.validator + 48)]
        else [addr (a.validator + 48), addr (a.validator + 48)]
      else [addr (a.validator + 48)]).filter (fun p => !decide (stack e p) && !decide (code e p)) ++
      (((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr (a.validator + 120) + BitVec.ofNat 64 j)) ++
        (List.range 8).map (fun j => addr a.balance + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs, dataBytes_append, dataBytes_append, hPre_dataR, htrC_dataR, hPost_dataR]
    simp
  have hDataW : dataBytes e true (observe e.cpu (tr.map Prod.snd)) =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs, dataBytes_append, dataBytes_append, hPre_dataW, htrC_dataW, hPost_dataW]
    simp
  have hCalls : calls e (observe e.cpu (tr.map Prod.snd)) =
      (if isElectraOrLater a.fork then
        if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          ["lantern_has_execution_withdrawal_credential", "lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_execution_withdrawal_credential", "lantern_has_eth1_withdrawal_credential",
           "lantern_has_compounding_withdrawal_credential"]
      else ["lantern_has_eth1_withdrawal_credential"]) := by
    rw [hobs, calls_append, calls_append, hPre_calls, htrC_calls, hPost_calls]
    cases isElectraOrLater a.fork
    · simp
    · cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> simp
  have hStkLe : stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ e.bound := by
    rw [hobs]
    apply stackUse_le_of_all
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · have h64le : 64 ≤ e.bound := by rw [hbound]; unfold spec IsFullyWithdrawableValidator.spec; dsimp only; cases isElectraOrLater a.fork <;> decide
      dsimp only [obsPre] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 from by bv_omega]; omega
      · rw [hrsp1_eq, val_add8_sub_sub56 _, show (64#64 : Val).toNat = 64 from rfl]; omega
      · rw [hregs2, hrsp1_eq, val_add8_sub_sub56 _, show (64#64 : Val).toNat = 64 from rfl]; omega
      · rw [hregs3, hregs2, hrsp1_eq, val_add8_sub_sub56 _, show (64#64 : Val).toNat = 64 from rfl]; omega
      · rw [hregs4, hregs3, hregs2, hrsp1_eq, val_add8_sub_sub56 _, show (64#64 : Val).toNat = 64 from rfl]; omega
      · rw [hregs5, hregs4, hregs3, hregs2, hrsp1_eq, val_add8_sub_sub56 _, show (64#64 : Val).toNat = 64 from rfl]; omega
      · rw [hrsp6, val_add8_sub_sub56 _, show (64#64 : Val).toNat = 64 from rfl]; omega
    · exact htrC_stk x hx
    · have h64le : 64 ≤ e.bound := by rw [hbound]; unfold spec IsFullyWithdrawableValidator.spec; dsimp only; cases isElectraOrLater a.fork <;> decide
      have h56 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 56#64)).toNat ≤ e.bound := by
        rw [val_add8_sub_sub56 _, show (64#64 : Val).toNat = 64 from rfl]; omega
      dsimp only [obsPost] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rwa [hfc_rsp]
      · rwa [hother9 .rsp (by decide), hfc_rsp]
      · rwa [hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
      · rwa [hother11 .rsp (by decide), hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
      · rwa [hother12 .rsp (by decide), hother11 .rsp (by decide), hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
      · rwa [hother13 .rsp (by decide), hother12 .rsp (by decide), hother11 .rsp (by decide), hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
      · rwa [hregs14, hother13 .rsp (by decide), hother12 .rsp (by decide), hother11 .rsp (by decide), hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
      · rwa [hother15 .rsp (by decide), hregs14, hother13 .rsp (by decide), hother12 .rsp (by decide), hother11 .rsp (by decide), hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
      · rwa [hother16 .rsp (by decide), hother15 .rsp (by decide), hregs14, hother13 .rsp (by decide), hother12 .rsp (by decide), hother11 .rsp (by decide), hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
      · rwa [hregs17, hother16 .rsp (by decide), hother15 .rsp (by decide), hregs14, hother13 .rsp (by decide), hother12 .rsp (by decide), hother11 .rsp (by decide), hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
      · rwa [hother18 .rsp (by decide), hregs17, hother16 .rsp (by decide), hother15 .rsp (by decide), hregs14, hother13 .rsp (by decide), hother12 .rsp (by decide), hother11 .rsp (by decide), hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
      · rwa [hother19 .rsp (by decide), hother18 .rsp (by decide), hregs17, hother16 .rsp (by decide), hother15 .rsp (by decide), hregs14, hother13 .rsp (by decide), hother12 .rsp (by decide), hother11 .rsp (by decide), hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
      · rwa [hregs20, hother19 .rsp (by decide), hother18 .rsp (by decide), hregs17, hother16 .rsp (by decide), hother15 .rsp (by decide), hregs14, hother13 .rsp (by decide), hother12 .rsp (by decide), hother11 .rsp (by decide), hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
      · rwa [hother21 .rsp (by decide), hregs20, hother19 .rsp (by decide), hother18 .rsp (by decide), hregs17, hother16 .rsp (by decide), hother15 .rsp (by decide), hregs14, hother13 .rsp (by decide), hother12 .rsp (by decide), hother11 .rsp (by decide), hother10 .rsp (by decide), hother9 .rsp (by decide), hfc_rsp]
      · rw [hrsp22_eq, show (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 from by bv_omega]; omega
  have hResult : spec.result m a (f.regs.get .rax).toNat f.mem.read := by
    refine ⟨?_, ?_⟩
    · have hraxF : f.regs.get .rax = 0#64 := by
        rw [hotherF .rax (by decide), hother22 .rax (by decide), hrax21]
      rw [hraxF]; rfl
    · have hmemF_eq : f.mem = fc.mem.writeN (addr a.out) (BitVec.ofNat 64 (if isFullyWithdrawableBool m a then 1 else 0)) 8 := by
        rw [hmemF, hmem22_eq, hmem20_eq]
      rw [hmemF_eq]
      refine ⟨by cases isFullyWithdrawableBool m a <;> decide, ?_⟩
      unfold u64At; rw [readLE_write8 fc.mem a.out _ hfitOut, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by cases isFullyWithdrawableBool m a <;> decide)]
  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p := by
    intro p hnw hnst
    rw [hmemF, hmem22_eq, hmem20_eq, writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      apply hnw; rw [heq]; exact within_of_add hfitOut hk)]
    exact hfc_noStk p hnst
  have hReturned : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hripF, hmem22_eq, hmem20_eq, hrsp22_eq]
      have hbytes : ∀ j < 8,
          (fc.mem.writeN (addr a.out) (BitVec.ofNat 64 (if isFullyWithdrawableBool m a then 1 else 0)) 8).read
            (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
          e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj
        rw [writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
          have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
            change e.bound = if isElectraOrLater a.fork then 120 else 72 at hbound
            cases hfk' : isElectraOrLater a.fork
            · rw [show e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
                  e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound + BitVec.ofNat 64 (e.bound - 8 + j) from by
                rw [hbound, hfk']; exact val_addj_72_8 _ _]
              exact hstackIn _ (by rw [hbound, hfk']; simp; omega)
            · rw [show e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
                  e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound + BitVec.ofNat 64 (e.bound - 8 + j) from by
                rw [hbound, hfk']; exact val_addj_120_8 _ _]
              exact hstackIn _ (by rw [hbound, hfk']; simp; omega)
          apply hstack_no_write _ hstk
          rw [heq]; exact within_of_add hfitOut hk)]
        rw [hfc_ret j hj, hadm.memory]
      exact readSize_q_eq_of_bytes _ e.cpu.mem _ hbytes
    · rw [hrspF, hrsp22_eq]; rfl
    · intro g hg
      have hg' := hg
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg'
      have hnr : g ≠ .rsp := by rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hni : g ≠ .rdi := by rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hna : g ≠ .rax := by rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hnd : g ≠ .rdx := by rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hnc : g ≠ .rcx := by rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hns : g ≠ .rsi := by rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hotherF g hnr, hother22 g hnr, hother21 g hna, hregs20, hother19 g hnc, hother18 g hna,
        hregs17, hother16 g hns, hother15 g hna, hregs14, hother13 g hnc, hother12 g hnd,
        hother11 g hnd, hother10 g hna, hother9 g hni, hfc_saved g hg]
    · rw [hdfF, hdf22, hdf21, hdf20, hdf19, hdf18, hdf17, hdf16, hdf15, hdf14, hdf13, hdf12,
        hdf11, hdf10, hdf9, hfc_df]
  have hStatus0 : (project e f tr).status = 0 := by
    simp only [project]
    rw [hotherF .rax (by decide), hother22 .rax (by decide), hrax21]; rfl
  have hGuar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) :=
    { result := hResult
      writes := by
        intro p hp
        simp only [project] at hp
        rw [hDataW] at hp
        simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          List.mem_map, List.mem_range] at hp
        rcases hp with ⟨⟨j, hj, rfl⟩, _, _⟩
        exact Or.inl (within_of_add hfitOut hj)
      reads := by
        intro p hp
        simp only [project] at hp
        rw [hDataR] at hp
        simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨hp, _, _⟩ | ⟨hp, _, _⟩
        · have h48 : p = addr (a.validator + 48) := by
            split at hp
            · split at hp <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
                rcases hp with rfl | rfl <;> rfl
            · simp only [List.mem_singleton] at hp; exact hp
          subst h48
          refine Or.inl (Or.inl ?_)
          unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitVal; omega)]; omega
        · rcases hp with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
          · exact Or.inl (Or.inr (Or.inr (within_of_add hfitEpoch hj)))
          · exact Or.inl (Or.inl (addr_add_within_lt a.validator 128 120 hfitVal (by omega) j hj))
          · exact Or.inl (Or.inr (Or.inl (within_of_add hfitBal hj)))
      unchanged := fun p hnw _ hnst => hUnchanged p hnw hnst
      rollback := fun h _ => absurd hStatus0 h
      noFailedEffects := fun h => absurd hStatus0 h
      calls := by
        intro c hc
        simp only [project] at hc
        rw [hCalls] at hc
        by_cases hfkc : isElectraOrLater a.fork = true
        · simp only [hfkc, ↓reduceIte] at hc
          by_cases hethc : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true
          · simp only [hethc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> decide
          · simp only [hethc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl <;> decide
        · simp only [hfkc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl <;> decide
      stack := by simpa [project, ← hbound] using hStkLe
      steps := Nat.le_of_eq (by simpa [project] using hlen)
      effects := rfl }
  exact ⟨f, tr, hrun, hcl, hGuar, hReturned, hlen, hDataR, hDataW, hCalls⟩


theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent hadm
  rcases hadm with ⟨⟨hfix, hadm_base, hbound⟩, hfkEnv⟩
  obtain ⟨f, tr, hrun, hcl, hG, hRet, _⟩ := eval_fn e m a hent hfix hadm_base hbound hfkEnv
  refine ⟨⟨f, project e f tr, tr, hrun, hcl, rfl⟩, fun f' r' hr' => ?_⟩
  rcases hr' with ⟨tr', hrun', hcl', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun' hcl' hrun hcl
  exact ⟨hG, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub hmemPub hex1 hex2
  change Lantern.Proofs.X86_64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨⟨hfix1, hadm1_base, hbound1⟩, hfk1⟩
  rcases hadm2 with ⟨⟨hfix2, hadm2_base, hbound2⟩, hfk2⟩
  obtain ⟨f1', tr1, hrun1, hcl1, _, _, hlen1, hreads1, hwrites1, hcalls1⟩ :=
    eval_fn e₁ m₁ a he1 hfix1 hadm1_base hbound1 hfk1
  obtain ⟨f2', tr2, hrun2, hcl2, _, _, hlen2, hreads2, hwrites2, hcalls2⟩ :=
    eval_fn e₂ m₂ a he2 hfix2 hadm2_base hbound2 hfk2
  rcases hex1 with ⟨tr1', hrun1', hcl1', rfl⟩
  rcases hex2 with ⟨tr2', hrun2', hcl2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hrun2 hcl2
  rcases hpub with ⟨hbase, htext, _, hbd, _, hrsp, _, _⟩
  have hfilt_eq : ∀ (xs : List Lantern.Reference.Address),
      xs.filter (fun p => !decide (stack e₁ p) && !decide (code e₁ p)) =
      xs.filter (fun p => !decide (stack e₂ p) && !decide (code e₂ p)) := by
    intro xs
    congr 1
    funext p
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      rw [decide_eq_decide]; simp [stack, stackLow, hrsp, hbd]
    have hc : decide (code e₁ p) = decide (code e₂ p) := by
      rw [decide_eq_decide]; simp [code, hbase, htext]
    rw [hs, hc]
  have hm48 : m₁ (addr (a.validator + 48)) = m₂ (addr (a.validator + 48)) := by
    apply hmemPub
    · refine Or.inl ?_
      show Within a.validator 128 (addr (a.validator + 48))
      unfold Within
      have hv := he1.2.2.1; unfold Fits at hv
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro h; cases h
  have heth_eq : HasEth1WithdrawalCredential.hasEth1Bool m₁ ⟨a.validator, a.out⟩ =
      HasEth1WithdrawalCredential.hasEth1Bool m₂ ⟨a.validator, a.out⟩ := by
    simp only [HasEth1WithdrawalCredential.hasEth1Bool_eq, hm48]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, hreads1, hreads2, heth_eq, hfilt_eq]
  · simp only [project, hwrites1, hwrites2]
    exact hfilt_eq _
  · simp only [project, hcalls1, hcalls2, heth_eq]
  · simp only [project, hlen1, hlen2, stepBound, heth_eq]

section Witness

private def wArgs : Args := ⟨.capella, 0x100000, 0x100100, 0x100110, 0x100120⟩
private def wBase : Val := 0x400000#64
private def wC1Base : Val := 0x401000#64
private def wDisp : Val := wC1Base - (wBase + 33#64)
private def wRsp : Val := 0x2000f8#64
private def wRet : Val := 0x500000#64

private def wMem : Mem :=
  let codeBytes : List (Val × BitVec 8) :=
    (mkCodeMem wBase (linkedBytes wDisp)).bytes ++
    (mkCodeMem wC1Base c1Bytes).bytes
  ({ bytes := codeBytes } : Mem).writeN wRsp wRet 8

private def wM : Lantern.Reference.Memory := wMem.read

private def wCpu : Cpu :=
  { regs := { rdi := addr wArgs.validator, rsi := addr wArgs.balance, rdx := addr wArgs.epoch, rcx := addr wArgs.out, rsp := wRsp }
    rip := wBase
    mem := wMem }

private def wEnv : Contract.Env :=
  { base := wBase
    textSize := bytes0.size
    fetch := combinedFetch (linkedBytes wDisp) (instrAt wDisp) wBase (fetchAt c1Bytes c1InstrAt wC1Base)
    loaded := fun mem => bytesLoaded (linkedBytes wDisp) wBase mem ∧ bytesLoaded c1Bytes wC1Base mem
    valid := True
    calleeName := fun p => if p == wC1Base then "lantern_has_eth1_withdrawal_credential" else ""
    cpu := wCpu
    authority :=
      { readable := fun _ => True
        writable := fun p => Within wArgs.out 8 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 72)).toNat < 72
        executable := fun p => (p - wBase).toNat < bytes0.size ∨ (p - wC1Base).toNat < c1Bytes.size }
    bound := 72
    entryOffset := 0 }

private theorem wLoaded :
    bytesLoaded (linkedBytes wDisp) wBase wMem ∧ bytesLoaded c1Bytes wC1Base wMem := by
  refine ⟨⟨by decide, fun k => ⟨?_, ?_⟩⟩, ⟨by decide, fun k => ⟨?_, ?_⟩⟩⟩
  · have hDec : ∀ j : Fin (linkedBytes wDisp).size, canonical (wBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin (linkedBytes wDisp).size,
        wMem.read (wBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 ((linkedBytes wDisp)[j.val]).toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin c1Bytes.size, canonical (wC1Base + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin c1Bytes.size,
        wMem.read (wC1Base + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (c1Bytes[j.val]).toNat := by decide
    exact hDec k

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hEth1 : HasEth1Env wEnv := by
    refine ⟨rfl, rfl, rfl, wC1Base, by decide, by decide, ?_, ?_, rfl, rfl⟩
    · intro p hp
      refine ⟨trivial, Or.inr hp, ?_⟩
      rw [c1Bytes_size] at hp
      change ¬(Within wArgs.out 8 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 72)).toNat < 72)
      unfold Within wArgs wC1Base wRsp at *; dsimp only at *
      intro hbad; rcases hbad with hw | hst <;> bv_omega
    · intro p hc
      unfold code wEnv wBase at hc; dsimp only at hc; rw [bytes0_size] at hc
      rw [c1Bytes_size]; unfold wC1Base at *; bv_omega
  refine ⟨wEnv, wM, wArgs, ?_, ⟨⟨Or.inl hEth1, ?_, rfl⟩, hEth1⟩⟩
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
        argFit := by
          intro x hx
          simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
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
        stackPerm := fun p hs => ⟨trivial, Or.inr (by
          change (p - (wRsp + 8 - BitVec.ofNat 64 72)).toNat < 72
          exact hs)⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hstk
      change (p - (wRsp + 8 - BitVec.ofNat 64 72)).toNat < 72 at hstk
      unfold wRsp at hstk
      refine ⟨?_, ?_, ?_⟩
      · intro hcode; unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega
      · change ¬(Within wArgs.validator 128 p ∨ Within wArgs.balance 8 p ∨ Within wArgs.epoch 8 p)
        unfold Within wArgs; dsimp only; bv_omega
      · change ¬Within wArgs.out 8 p; unfold Within wArgs; dsimp only; bv_omega
    · intro p hw hcode
      change Within wArgs.out 8 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega

end Witness

end Lantern.Proofs.X86_64.lantern_is_fully_withdrawable_validator

namespace Lantern.X86_64.lantern_is_fully_withdrawable_validator

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsFullyWithdrawableValidator.Args :=
  Lantern.Proofs.X86_64.lantern_is_fully_withdrawable_validator.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.IsFullyWithdrawableValidator.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_is_fully_withdrawable_validator.stepBound

abbrev equal :
    Lantern.Reference.IsFullyWithdrawableValidator.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_is_fully_withdrawable_validator.equal

abbrev publicTrace :
    Lantern.Reference.IsFullyWithdrawableValidator.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_is_fully_withdrawable_validator.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.IsFullyWithdrawableValidator.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_is_fully_withdrawable_validator.nonVacuity

end Lantern.X86_64.lantern_is_fully_withdrawable_validator
