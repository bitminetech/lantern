import LanternReference.HasEth1WithdrawalCredential
import LanternReference.IsCompoundingWithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternReference.HasExecutionWithdrawalCredential
import LanternModels.X86_64.lantern_has_eth1_withdrawal_credentialImage
import LanternModels.X86_64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.X86_64.lantern_has_compounding_withdrawal_credentialImage
import LanternModels.X86_64.lantern_has_execution_withdrawal_credentialImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_has_eth1_withdrawal_credential.Equal
import LanternProofs.X86_64.lantern_has_compounding_withdrawal_credential.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_has_execution_withdrawal_credential` (`<fork>.o`, electra..gloas × 2 presets).

Composes the pre-verified `Lantern.X86_64.lantern_has_eth1_withdrawal_credential` and
`Lantern.X86_64.lantern_has_compounding_withdrawal_credential` contracts across the
`call rel32` sites at `+0x12` and `+0x2a`.
-/
namespace Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_has_execution_withdrawal_credential
open Lantern.Reference
open Lantern.Reference.HasExecutionWithdrawalCredential
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

def stepBound : Memory → Args → Nat := fun _ _ => 27

private abbrev i0 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev i4 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdi false), 4⟩
private abbrev i8 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.reg .rsi false), 5⟩
private abbrev i13 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 16#64 }, 5⟩
private abbrev i18 (disp1 : Val) : Instr := ⟨.call (.rel disp1), 5⟩
private abbrev i23 : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .rsp, disp := 16#64 }), 5⟩
private abbrev i28 : Instr := ⟨.bin .test .q (.reg .rax false) (.reg .rax false), 3⟩
private abbrev i31 : Instr := ⟨.jcc .ne 0x13#64, 2⟩
private abbrev i33 : Instr := ⟨.mov .q (.reg .rdi false) (.mem { base := some .rsp }), 4⟩
private abbrev i37 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private abbrev i42 (disp2 : Val) : Instr := ⟨.call (.rel disp2), 5⟩
private abbrev i47 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev i51 : Instr := ⟨.ret, 1⟩
private abbrev i52 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private abbrev i57 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩
private abbrev i60 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i62 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev i66 : Instr := ⟨.ret, 1⟩

def instrAt (disp1 disp2 : Val) : Nat → Option Instr
  | 0  => some i0
  | 4  => some i4
  | 8  => some i8
  | 13 => some i13
  | 18 => some (i18 disp1)
  | 23 => some i23
  | 28 => some i28
  | 31 => some i31
  | 33 => some i33
  | 37 => some i37
  | 42 => some (i42 disp2)
  | 47 => some i47
  | 51 => some i51
  | 52 => some i52
  | 57 => some i57
  | 60 => some i60
  | 62 => some i62
  | 66 => some i66
  | _  => none

def linkedBytes (disp1 disp2 : Val) : ByteArray :=
  ByteArray.mk #[0x48, 0x83, 0xec, 0x28, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0x74, 0x24, 0x08] ++
  ByteArray.mk #[0x48, 0x8d, 0x74, 0x24, 0x10, 0xe8, UInt8.ofNat disp1.toNat,
    UInt8.ofNat (disp1.toNat >>> 8), UInt8.ofNat (disp1.toNat >>> 16), UInt8.ofNat (disp1.toNat >>> 24)] ++
  ByteArray.mk #[0x48, 0x8b, 0x44, 0x24, 0x10, 0x48, 0x85, 0xc0, 0x75, 0x13] ++
  ByteArray.mk #[0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x74, 0x24, 0x08, 0xe8, UInt8.ofNat disp2.toNat,
    UInt8.ofNat (disp2.toNat >>> 8), UInt8.ofNat (disp2.toNat >>> 16), UInt8.ofNat (disp2.toNat >>> 24)] ++
  ByteArray.mk #[0x48, 0x83, 0xc4, 0x28, 0xc3, 0x48, 0x8b, 0x74, 0x24, 0x08, 0x48, 0x89, 0x06,
    0x31, 0xc0, 0x48, 0x83, 0xc4, 0x28, 0xc3]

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

def combinedFetch (callerBytes : ByteArray) (callerInstrAt : Nat → Option Instr)
    (callerBase callee1Base : Val) (callee2Fetch : Cpu → Option Instr) (s : Cpu) : Option Instr :=
  match fetchAt callerBytes callerInstrAt callerBase s with
  | some i => some i
  | none =>
    match fetchAt c1Bytes c1InstrAt callee1Base s with
    | some i => some i
    | none => callee2Fetch s

def fixEnv (e : Contract.Env) : Prop :=
  e.entryOffset = 0 ∧
  e.valid = True ∧
  e.textSize = bytes0.size ∧
  ∃ callee1Base callee2Base callee3Base : Val,
    let disp1 := callee1Base - (e.base + 23#64)
    let disp2 := callee2Base - (e.base + 47#64)
    disp1 = (disp1.setWidth 32).signExtend 64 ∧
    disp2 = (disp2.setWidth 32).signExtend 64 ∧
    e.calleeName callee1Base = "lantern_has_eth1_withdrawal_credential" ∧
    e.calleeName callee2Base = "lantern_has_compounding_withdrawal_credential" ∧
    (∀ p, (p - callee1Base).toNat < c1Bytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
    (∀ p, (p - callee3Base).toNat < c3Bytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
    (∀ p, code e p → ¬((p - callee1Base).toNat < c1Bytes.size)) ∧
    (∀ p, code e p → ¬((p - callee3Base).toNat < c3Bytes.size)) ∧
    (∀ p, (p - callee1Base).toNat < c1Bytes.size → ¬((p - callee3Base).toNat < c3Bytes.size)) ∧
    ((callee3Base = callee2Base + 6#64 - 22#64 ∧
      (∀ p, (p - callee2Base).toNat < c2Bytes0.size →
        e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
      (∀ p, code e p → ¬((p - callee2Base).toNat < c2Bytes0.size)) ∧
      (∀ p, (p - callee1Base).toNat < c1Bytes.size → ¬((p - callee2Base).toNat < c2Bytes0.size)) ∧
      (∀ p, (p - callee2Base).toNat < c2Bytes0.size → ¬((p - callee3Base).toNat < c3Bytes.size)) ∧
      e.fetch = combinedFetch (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base callee1Base
        (c2CombinedFetch c2Bytes0 c2InstrAt0 callee2Base callee3Base) ∧
      e.loaded = (fun mem =>
        bytesLoaded (linkedBytes disp1 disp2) e.base mem ∧
        bytesLoaded c1Bytes callee1Base mem ∧
        bytesLoaded c2Bytes0 callee2Base mem ∧
        bytesLoaded c3Bytes callee3Base mem)) ∨
     (let disp3 := callee3Base - (callee2Base + 9#64)
      disp3 = (disp3.setWidth 32).signExtend 64 ∧
      (∀ p, (p - callee2Base).toNat < c2Bytes1.size →
        e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
      (∀ p, code e p → ¬((p - callee2Base).toNat < c2Bytes1.size)) ∧
      (∀ p, (p - callee1Base).toNat < c1Bytes.size → ¬((p - callee2Base).toNat < c2Bytes1.size)) ∧
      (∀ p, (p - callee2Base).toNat < c2Bytes1.size → ¬((p - callee3Base).toNat < c3Bytes.size)) ∧
      e.fetch = combinedFetch (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base callee1Base
        (c2CombinedFetch (c2LinkedBytes1 disp3) (c2InstrAt1 disp3) callee2Base callee3Base) ∧
      e.loaded = (fun mem =>
        bytesLoaded (linkedBytes disp1 disp2) e.base mem ∧
        bytesLoaded c1Bytes callee1Base mem ∧
        bytesLoaded (c2LinkedBytes1 disp3) callee2Base mem ∧
        bytesLoaded c3Bytes callee3Base mem)))

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 67 := rfl
private theorem linkedBytes_size (d1 d2 : Val) : (linkedBytes d1 d2).size = 67 := by
  simp [linkedBytes, ByteArray.size]
private theorem c1Bytes_size : c1Bytes.size = 15 := rfl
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

private theorem instrAt_lt {d1 d2 : Val} {n : Nat} {i : Instr} (h : instrAt d1 d2 n = some i) :
    n < bytes0.size := by
  by_cases hlt : n < 67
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

private theorem fetchAt_callee1_agree
    (base c1Base d1 d2 : Val) (c2Fetch : Cpu → Option Instr)
    (hdisj : ∀ p, (p - base).toNat < bytes0.size → ¬((p - c1Base).toNat < c1Bytes.size))
    (s : Cpu) (i : Instr)
    (hf : fetchAt c1Bytes c1InstrAt c1Base s = some i) :
    combinedFetch (linkedBytes d1 d2) (instrAt d1 d2) base c1Base c2Fetch s = some i := by
  have hmemC : (s.rip - c1Base).toNat < c1Bytes.size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : c1InstrAt (s.rip - c1Base).toNat with
    | none => rw [hi] at hf; cases hf
    | some ins => exact c1InstrAt_lt hi
  have hncode : ¬((s.rip - base).toNat < (linkedBytes d1 d2).size) := by
    rw [linkedBytes_size]; exact fun hc => hdisj s.rip hc hmemC
  have hcallerNone : fetchAt (linkedBytes d1 d2) (instrAt d1 d2) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt d1 d2 (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (by rw [linkedBytes_size]; exact instrAt_lt hi) hncode
  simp [combinedFetch, hcallerNone, hf]

private theorem fetchAt_callee2_agree0
    (base c1Base c2Base c3Base d1 d2 : Val)
    (hdisj02 : ∀ p, (p - base).toNat < bytes0.size → ¬((p - c2Base).toNat < c2Bytes0.size))
    (hdisj03 : ∀ p, (p - base).toNat < bytes0.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (hdisj12 : ∀ p, (p - c1Base).toNat < c1Bytes.size → ¬((p - c2Base).toNat < c2Bytes0.size))
    (hdisj13 : ∀ p, (p - c1Base).toNat < c1Bytes.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (s : Cpu) (i : Instr)
    (hf : c2CombinedFetch c2Bytes0 c2InstrAt0 c2Base c3Base s = some i) :
    combinedFetch (linkedBytes d1 d2) (instrAt d1 d2) base c1Base
      (c2CombinedFetch c2Bytes0 c2InstrAt0 c2Base c3Base) s = some i := by
  have hloc : (s.rip - c2Base).toNat < c2Bytes0.size ∨ (s.rip - c3Base).toNat < c3Bytes.size := by
    unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch fetchAt at hf
    dsimp only at hf
    cases hi2 : c2InstrAt0 (s.rip - c2Base).toNat with
    | some ins => exact Or.inl (c2InstrAt0_lt hi2)
    | none =>
      rw [hi2] at hf
      dsimp only at hf
      cases hi3 : Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt (s.rip - c3Base).toNat with
      | none => rw [hi3] at hf; cases hf
      | some ins => exact Or.inr (c3InstrAt_lt hi3)
  have hncode : ¬((s.rip - base).toNat < (linkedBytes d1 d2).size) := by
    rw [linkedBytes_size]
    intro hc
    rcases hloc with h2 | h3
    · exact hdisj02 s.rip hc h2
    · exact hdisj03 s.rip hc h3
  have hnc1 : ¬((s.rip - c1Base).toNat < c1Bytes.size) := by
    intro h1
    rcases hloc with h2 | h3
    · exact hdisj12 s.rip h1 h2
    · exact hdisj13 s.rip h1 h3
  have hcallerNone : fetchAt (linkedBytes d1 d2) (instrAt d1 d2) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt d1 d2 (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (by rw [linkedBytes_size]; exact instrAt_lt hi) hncode
  have hc1None : fetchAt c1Bytes c1InstrAt c1Base s = none := by
    unfold fetchAt; dsimp only
    cases hi : c1InstrAt (s.rip - c1Base).toNat with
    | none => rfl
    | some ins => exact absurd (c1InstrAt_lt hi) hnc1
  simp [combinedFetch, hcallerNone, hc1None, hf]

private theorem fetchAt_callee2_agree1
    (base c1Base c2Base c3Base d1 d2 d3 : Val)
    (hdisj02 : ∀ p, (p - base).toNat < bytes0.size → ¬((p - c2Base).toNat < c2Bytes1.size))
    (hdisj03 : ∀ p, (p - base).toNat < bytes0.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (hdisj12 : ∀ p, (p - c1Base).toNat < c1Bytes.size → ¬((p - c2Base).toNat < c2Bytes1.size))
    (hdisj13 : ∀ p, (p - c1Base).toNat < c1Bytes.size → ¬((p - c3Base).toNat < c3Bytes.size))
    (s : Cpu) (i : Instr)
    (hf : c2CombinedFetch (c2LinkedBytes1 d3) (c2InstrAt1 d3) c2Base c3Base s = some i) :
    combinedFetch (linkedBytes d1 d2) (instrAt d1 d2) base c1Base
      (c2CombinedFetch (c2LinkedBytes1 d3) (c2InstrAt1 d3) c2Base c3Base) s = some i := by
  have hloc : (s.rip - c2Base).toNat < c2Bytes1.size ∨ (s.rip - c3Base).toNat < c3Bytes.size := by
    unfold c2CombinedFetch Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.combinedFetch fetchAt at hf
    dsimp only at hf
    cases hi2 : c2InstrAt1 d3 (s.rip - c2Base).toNat with
    | some ins => exact Or.inl (c2InstrAt1_lt hi2)
    | none =>
      rw [hi2] at hf
      dsimp only at hf
      cases hi3 : Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt (s.rip - c3Base).toNat with
      | none => rw [hi3] at hf; cases hf
      | some ins => exact Or.inr (c3InstrAt_lt hi3)
  have hncode : ¬((s.rip - base).toNat < (linkedBytes d1 d2).size) := by
    rw [linkedBytes_size]
    intro hc
    rcases hloc with h2 | h3
    · exact hdisj02 s.rip hc h2
    · exact hdisj03 s.rip hc h3
  have hnc1 : ¬((s.rip - c1Base).toNat < c1Bytes.size) := by
    intro h1
    rcases hloc with h2 | h3
    · exact hdisj12 s.rip h1 h2
    · exact hdisj13 s.rip h1 h3
  have hcallerNone : fetchAt (linkedBytes d1 d2) (instrAt d1 d2) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt d1 d2 (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (by rw [linkedBytes_size]; exact instrAt_lt hi) hncode
  have hc1None : fetchAt c1Bytes c1InstrAt c1Base s = none := by
    unfold fetchAt; dsimp only
    cases hi : c1InstrAt (s.rip - c1Base).toNat with
    | none => rfl
    | some ins => exact absurd (c1InstrAt_lt hi) hnc1
  simp [combinedFetch, hcallerNone, hc1None, hf]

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

private theorem step_sub_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i0 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp - 40#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_add_rsp (s : Cpu) (i : Instr) (hi : i = i47 ∨ i = i62) (hlive : s.ms = none) :
    let s' := X86.step i s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + 40#64))).setRip (s.rip + 4#64) := by
    rcases hi with rfl | rfl <;>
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

private theorem step_mov_store_rsp0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i4 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp) (s.regs.get .rdi) 8 ∧
    s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have h := step_mov_store_rsp s 0#64 .rdi 4 hlive
  simpa [i4] using h

private theorem step_mov_store_rsi0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i57 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsi) (s.regs.get .rax) 8 ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i57 s =
      (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_lea_rsi_rsp16 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i13 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = s.regs.get .rsp + 16#64 ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i13 s =
      (s.setReg .q .rsi (s.regs.get .rsp + 16#64)).setRip (s.rip + 5#64) := by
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

private theorem step_mov_load_rsp (s : Cpu) (dst : GPR) (disp : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsp, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get .rsp + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsp, disp := disp }), len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get .rsp + disp))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_load_rsp0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i33 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdi = s.mem.readSize .q (s.regs.get .rsp) ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_load_rsp s .rdi 0#64 4 hlive
  simpa [i33] using h

private theorem step_test_rax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i28 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.zf = (s.regs.get .rax == 0#64) ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i28 s =
      let res := Value.trunc .q (s.getReg .q .rax &&& s.getReg .q .rax)
      (s.undefBit.2.setFlags (Flags.logic .q res s.undefBit.1 s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  have hand : Value.trunc .q (s.getReg .q .rax &&& s.getReg .q .rax) = s.regs.get .rax := by
    rw [getReg_q, BitVec.and_self, trunc_q]
  rw [hand]
  simp [Cpu.setRip, Cpu.setFlags, Flags.logic, Flags.fromResult, Value.isZero]

private theorem step_jcc_ne (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 2#64 + 0x13#64) = true) :
    let s' := X86.step i31 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.zf then s.rip + 2#64 else s.rip + 2#64 + 0x13#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hzf : s.flags.zf = true
  · have heq : X86.step i31 s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Cc.eval, hzf]
    rw [heq]
    exact ⟨hlive, rfl, by simp [hzf], rfl, rfl⟩
  · have hzff : s.flags.zf = false := Bool.eq_false_iff.mpr hzf
    have heq : X86.step i31 s = s.setRip (s.rip + 2#64 + 0x13#64) := by
      simp [X86.step, hstop, Cc.eval, hzff, Cpu.setRipChecked, hcanon, Cpu.setRip]
    rw [heq]
    exact ⟨hlive, rfl, by simp [hzff], rfl, rfl⟩

private theorem step_xor_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i60 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = 0#64 ∧ (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i60 s =
      let res := Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d .rax res).setRip
        (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs]; change Value.trunc .d _ = 0#64; simp [Value.trunc]
  · intro g hg; rw [Cpu.setRip_regs]; simp [Cpu.setReg]; exact Regs.get_set_ne s.regs .rax g _ hg.symm

private theorem step_ret (s : Cpu) (i : Instr) (hi : i = i51 ∨ i = i66) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) ∧
    s'.flags.df = s.flags.df := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i s =
      ((s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip
        (s.mem.readSize .q (s.regs.get .rsp))) := by
    rcases hi with rfl | rfl <;>
    simp [X86.step, hstop, hcanon, Cpu.readMem, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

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

private theorem val_sub_40_8 (x : Val) : x - 40#64 - 8#64 = x - 48#64 := by bv_omega
private theorem val_sub_40_8_add0 (x : Val) : x - 40#64 - 8#64 = x - 48#64 + BitVec.ofNat 64 0 := by bv_omega
private theorem val_add_sub (a b : Val) : a + (b - a) = b := by bv_omega
private theorem val_add_18_5_sub (b c : Val) : b + BitVec.ofNat 64 18 + 5#64 + (c - (b + 23#64)) = c := by bv_omega
private theorem val_add_42_5_sub (b c : Val) : b + BitVec.ofNat 64 42 + 5#64 + (c - (b + 47#64)) = c := by bv_omega
private theorem val_rsp_sub_off (rsp : Val) (off : Nat) (_h : off < 2 ^ 64) :
    rsp - 48#64 + BitVec.ofNat 64 off - (rsp + 8 - BitVec.ofNat 64 56) = BitVec.ofNat 64 off := by bv_omega
private theorem val_sub_40_eq_48_add_8 (rsp : Val) : rsp - 40#64 = rsp - 48#64 + BitVec.ofNat 64 8 := by bv_omega
private theorem val_sub_40_add8_eq_48_add16 (rsp : Val) : rsp - 40#64 + 8#64 = rsp - 48#64 + BitVec.ofNat 64 16 := by bv_omega
private theorem val_sub_40_add16_eq_24 (rsp : Val) : rsp - 40#64 + 16#64 = rsp - 24#64 := by bv_omega
private theorem val_sub_24_toNat (rsp : Val) (hge : 48 ≤ rsp.toNat) : (rsp - 24#64).toNat = rsp.toNat - 24 := by bv_omega
private theorem val_ofNat_sub_24 (rsp : Val) (hge : 48 ≤ rsp.toNat) : BitVec.ofNat 64 (rsp.toNat - 24) = rsp - 24#64 := by bv_omega
private theorem val_sub_24_add (rsp : Val) (j : Nat) : rsp - 24#64 + BitVec.ofNat 64 j = rsp - 48#64 + BitVec.ofNat 64 (24 + j) := by bv_omega
private theorem val_sub_48_add8_sub8 (rsp : Val) : rsp - 48#64 + 8 - BitVec.ofNat 64 8 = rsp - 48#64 := by bv_omega
private theorem val_sub_diff_56 (p rsp : Val) : p - (rsp + 8 - BitVec.ofNat 64 56) = p - (rsp - 48#64) := by bv_omega
private theorem val_sub_48_fits (rsp : Val) (hge : 48 ≤ rsp.toNat) : (rsp - 48#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
private theorem val_sub_48_aligned (rsp : Val) (_hge : 48 ≤ rsp.toNat) (hal : rsp.toNat % 16 = 8) : (rsp - 48#64).toNat % 16 = 8 := by bv_omega
private theorem val_add_sub_cancel_left (a b : Val) : a + b - a = b := by bv_omega
private theorem val_sub_48_stackFits (rsp : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    8 ≤ (rsp - 48#64).toNat + 8 ∧ (rsp - 48#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
private theorem val_sub_48_add_off_toNat (rsp : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat ≤ 2 ^ 64 - 8) (off : Nat) (hoff : off < 56) :
    (rsp - 48#64 + BitVec.ofNat 64 off).toNat = rsp.toNat - 48 + off := by bv_omega
private theorem val_sub_40_fits (rsp : Val) (hge : 48 ≤ rsp.toNat) : (rsp - 40#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
private theorem val_sub_32_fits (rsp : Val) (hge : 48 ≤ rsp.toNat) : (rsp - 32#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
private theorem val_sub_40_add_j (rsp : Val) (j : Nat) : rsp - 40#64 + BitVec.ofNat 64 j = rsp - 48#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
private theorem val_sub_32_add_j (rsp : Val) (j : Nat) : rsp - 32#64 + BitVec.ofNat 64 j = rsp - 48#64 + BitVec.ofNat 64 (16 + j) := by bv_omega
private theorem val_add_j_sub_48 (rsp : Val) (j : Nat) : rsp + BitVec.ofNat 64 j = rsp - 48#64 + BitVec.ofNat 64 (48 + j) := by bv_omega
private theorem val_sub_48_add_8_eq_40 (rsp : Val) : rsp - 48#64 + 8 = rsp - 40#64 := by bv_omega
private theorem val_rsp_diff_56 (rsp : Val) (_hge : 48 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp + 8 - (rsp - 48#64)).toNat = 56 := by bv_omega
private theorem val_rsp_diff_48 (rsp : Val) (_hge : 48 ≤ rsp.toNat) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp + 8 - (rsp - 40#64)).toNat = 48 := by bv_omega
private theorem val_rsp_diff_8 (rsp : Val) (_hle : rsp.toNat ≤ 2 ^ 64 - 8) :
    (rsp + 8 - rsp).toNat = 8 := by bv_omega
private theorem val_sub_40_add_8_eq_32 (rsp : Val) : rsp - 40#64 + 8#64 = rsp - 32#64 := by bv_omega
private theorem val_sub_40_add_40 (rsp : Val) : rsp - 40#64 + 40#64 = rsp := by bv_omega
private theorem val_sub_48_add_0 (rsp : Val) : rsp - 48#64 + BitVec.ofNat 64 0 = addr (rsp - 48#64).toNat := by
  simp [addr]; bv_omega
private theorem val_c2_rel (c2 : Val) : c2 + 4#64 + BitVec.ofNat 64 2 + (-22#64) = c2 + 6#64 - 22#64 := by bv_omega
private theorem val_c2_disp3 (c2 c3 : Val) : c2 + 4#64 + BitVec.ofNat 64 5 + (c3 - (c2 + 9#64)) = c3 := by bv_omega
private theorem val_addr_sub_diff_lt (p rsp : Val) (hsub : (p - (rsp - 48#64)).toNat < 8) (hge : 48 ≤ rsp.toNat) :
    p.toNat < rsp.toNat - 40 := by bv_omega
private theorem val_toNat_sub_48 (rsp : Val) (hge : 48 ≤ rsp.toNat) : (rsp - 48#64).toNat = rsp.toNat - 48 := by bv_omega
private theorem val_sub_40_sub8_add_j (rsp : Val) (j : Nat) : rsp - 40#64 - 8#64 + BitVec.ofNat 64 j = rsp - 48#64 + BitVec.ofNat 64 j := by bv_omega
private theorem val_add_j_sub_sub_48 (rsp : Val) (j : Nat) :
    rsp + BitVec.ofNat 64 j - (rsp - 48#64) = BitVec.ofNat 64 (48 + j) := by bv_omega
private theorem readSize_q_writeN_self (mem : Mem) (p v : Val) (hfit : Fits p.toNat 8) :
    (mem.writeN p v 8).readSize .q p = v := by
  have haddr : addr p.toNat = p := BitVec.eq_of_toNat_eq (by simp [addr])
  apply BitVec.eq_of_toNat_eq
  rw [← haddr, readSize_q_u64At _ _ _ (fun _ => rfl) hfit]
  simp only [u64At]
  rw [readLE_write8 _ _ _ hfit]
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

private theorem mod_lt_of_size {bs : ByteArray} {n : Nat} (hn : bs.size = n) (hnlt : n < 2 ^ 64) (k : Fin bs.size) :
    k.val % 2 ^ 64 = k.val := Nat.mod_eq_of_lt (Nat.lt_trans (hn ▸ k.isLt) hnlt)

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

/-! ### Callee Trace Extraction (`PublicTrace`, `stackUse`, `calls`, `steps`) -/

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
  have he0_eq : e0 = i60 := rfl
  have he2_eq : e2 = ⟨.bin .cmp .b (.mem { base := some .rdi, disp := 48#64 }) (.imm 1#64), 4⟩ := rfl
  have he6_eq : e6 = ⟨.setcc .e (.reg .rax false), 3⟩ := rfl
  have he9_eq : e9 = i57 := rfl
  have he12_eq : e12 = i60 := rfl
  have he14_eq : e14 = i51 := rfl
  have hpc0 : s.rip = c1Base + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : fetchAt c1Bytes c1InstrAt c1Base s = some e0 :=
    fetchAt_of_loaded c1Bytes c1InstrAt c1Base s 0 e0 hload hpc0 rfl (by decide)
  rcases hrun with _ | ⟨_, hf0', hrun1⟩
  · simp [closes] at hcl
  · rw [hf0] at hf0'; cases hf0'
    let s1 := X86.step e0 s
    obtain ⟨hlive1, hmem1, hrip1, _, _, hother1⟩ := step_xor_eax s hlive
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
        have hrsi1 : s1.regs.get .rsi = addr outAddr := by
          change (X86.step e0 s).regs.get .rsi = _; rw [he0_eq, hother1 .rsi (by decide), hrsi]
        have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp := by
          change (X86.step e0 s).regs.get .rsp = _; rw [he0_eq]; exact hother1 .rsp (by decide)
        have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp := by
          change (X86.step e2 s1).regs.get .rsp = _; rw [hregs2, hrsp1]
        have hrsi3 : s3.regs.get .rsi = addr outAddr := by
          change (X86.step e6 s2).regs.get .rsi = _; rw [he6_eq, hother3 .rsi (by decide), hregs2, hrsi1]
        have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by
          change (X86.step e6 s2).regs.get .rsp = _; rw [he6_eq, hother3 .rsp (by decide), hregs2, hrsp1]
        rcases hrun3 with _ | ⟨_, hf3', hrun4⟩
        · simp [closes, he0_eq, he2_eq, he6_eq, isReturn, isCall] at hcl
        · rw [hf3] at hf3'; cases hf3'
          let s4 := X86.step e9 s3
          obtain ⟨hlive4, hmem4, hrip4, _, hregs4⟩ := step_mov_store_rsi0 s3 hlive3
          have hpc4 : s4.rip = c1Base + BitVec.ofNat 64 12 := by
            change (X86.step e9 s3).rip = _; rw [he9_eq]
            rw [hrip4, hpc3, BitVec.add_assoc, ← BitVec.ofNat_add]
          have hmem4' : s4.mem = s3.mem.writeN (addr outAddr) (s3.regs.get .rax) 8 := by
            change (X86.step e9 s3).mem = _; rw [he9_eq, ← hrsi3]; exact hmem4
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
            obtain ⟨hlive5, hmem5, hrip5, _, _, hother5⟩ := step_xor_eax s4 hlive4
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
              · obtain ⟨hlive6, _⟩ := step_ret s5 i51 (Or.inl rfl) hlive5 hcan5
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
                  · exact hrsp2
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
        obtain ⟨hlive3, hmem3, hrip3, _, _, hother3⟩ := step_xor_eax s2 hlive2
        have hpc3 : s3.rip = c3Base + BitVec.ofNat 64 2 := by
          change (X86.step c3_0 s2).rip = _; change (X86.step i60 s2).rip = _ at hrip3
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
          rcases hrun4 with _ | ⟨_, hf4', hrun5⟩
          · simp [closes, isReturn, isCall, j0, j1] at hcl
          · rw [hf4] at hf4'; cases hf4'
            let s5 := X86.step c3_5 s4
            obtain ⟨hlive5, hmem5, hrip5, hother5⟩ := step_setcc_e s4 hlive4
            have hpc5 : s5.rip = c3Base + BitVec.ofNat 64 8 := by
              change (X86.step c3_5 s4).rip = _; change (X86.step _ s4).rip = _ at hrip5
              rw [hrip5, hpc4, BitVec.add_assoc, ← BitVec.ofNat_add]
            have hload3_5 : bytesLoaded c3Bytes c3Base s5.mem := by
              change bytesLoaded c3Bytes c3Base (X86.step c3_5 s4).mem
              rw [show (X86.step c3_5 s4).mem = s4.mem from hmem5]; exact hload3_4
            have hf5 : c2CombinedFetch c2Bytes c2InstrAt c2Base c3Base s5 = some c3_8 := by
              rw [hc2AtC3 s5 8 (by omega) hpc5]
              exact fetchAt_of_loaded c3Bytes c3InstrAt c3Base s5 8 c3_8 hload3_5 hpc5 rfl (by decide)
            have hrdi3 : s3.regs.get .rdi = s.regs.get .rdi + 48#64 := by
              change (X86.step c3_0 s2).regs.get .rdi = _
              rw [hother3 .rdi (by decide), hrdi2]
            have hrsi3 : s3.regs.get .rsi = addr outAddr := by
              change (X86.step c3_0 s2).regs.get .rsi = _
              rw [hother3 .rsi (by decide), hrsi2]
            have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by
              change (X86.step c3_0 s2).regs.get .rsp = _
              rw [hother3 .rsp (by decide), hrsp2]
            have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp := by
              change (X86.step c3_2 s3).regs.get .rsp = _; rw [hregs4, hrsp3]
            have hrsi5 : s5.regs.get .rsi = addr outAddr := by
              change (X86.step c3_5 s4).regs.get .rsi = _
              rw [hother5 .rsi (by decide), hregs4, hrsi3]
            have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp := by
              change (X86.step c3_5 s4).regs.get .rsp = _
              rw [hother5 .rsp (by decide), hregs4, hrsp3]
            rcases hrun5 with _ | ⟨_, hf5', hrun6⟩
            · simp [closes, isReturn, isCall, j0, j1] at hcl
            · rw [hf5] at hf5'; cases hf5'
              let s6 := X86.step c3_8 s5
              obtain ⟨hlive6, hmem6, hrip6, _, hregs6⟩ := step_mov_store_rsi0 s5 hlive5
              have hpc6 : s6.rip = c3Base + BitVec.ofNat 64 11 := by
                change (X86.step c3_8 s5).rip = _; change (X86.step i57 s5).rip = _ at hrip6
                rw [hrip6, hpc5, BitVec.add_assoc, ← BitVec.ofNat_add]
              have hmem6' : s6.mem = s5.mem.writeN (addr outAddr) (s5.regs.get .rax) 8 := by
                change (X86.step c3_8 s5).mem = _; rw [← hrsi5]; exact hmem6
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
                obtain ⟨hlive7, hmem7, hrip7, _, _, hother7⟩ := step_xor_eax s6 hlive6
                have hpc7 : s7.rip = c3Base + BitVec.ofNat 64 13 := by
                  change (X86.step c3_11 s6).rip = _; change (X86.step i60 s6).rip = _ at hrip7
                  rw [hrip7, hpc6, BitVec.add_assoc, ← BitVec.ofNat_add]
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
                  · obtain ⟨hlive8, _⟩ := step_ret s7 i51 (Or.inl rfl) hlive7 hcan7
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

/-! ### Main Evaluation Theorem (`eval_fn`) -/

private theorem eval_fn (e : Contract.Env) (m : Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) (hentry : spec.entry m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      trace.length = (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 19 else 27) ∧
      HoldsU64 f.mem.read a.out (if hasExecutionBool m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Returned e f ∧
      dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          [e.cpu.regs.get .rdi + 48#64]
         else
          [e.cpu.regs.get .rdi + 48#64, e.cpu.regs.get .rdi + 48#64]).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      calls e (observe e.cpu (trace.map Prod.snd)) =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          ["lantern_has_eth1_withdrawal_credential"]
         else
          ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential"]) ∧
      stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 56 := by
  rcases hfix with ⟨hEO, hVal, hText, c1Base, c2Base, c3Base, hd1, hd2, hC1Name, hC2Name,
    hC1Auth, hC3Auth, hDisj01, hDisj03, hDisj13, hVar⟩
  have hb56 : e.bound = 56 := by rw [hbound]; rfl
  let disp1 := c1Base - (e.base + 23#64)
  let disp2 := c2Base - (e.base + 47#64)
  have hdisp1_eq : e.base + 23#64 + disp1 = c1Base := val_add_sub _ _
  have hdisp2_eq : e.base + 47#64 + disp2 = c2Base := val_add_sub _ _
  have hrsp_fits : 56 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
    simpa [hb56] using hadm.stackFits
  have hrsp0_ge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrsp0_le : (e.cpu.regs.get .rsp).toNat ≤ 2 ^ 64 - 8 := by omega
  have hstackIn : ∀ off (_hoff : off < 56),
      stack e (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 off) := by
    intro off hoff
    unfold stack stackLow
    rw [hb56]
    have heq : e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 off -
        (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 56) = BitVec.ofNat 64 off := val_rsp_sub_off _ _ (by omega)
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hoff
  have hC1Loaded0 : bytesLoaded c1Bytes c1Base e.cpu.mem := by
    rcases hVar with h0 | h1
    · have hl := hadm.loaded; rw [h0.2.2.2.2.2.2] at hl; exact hl.2.1
    · have hl := hadm.loaded; rw [h1.2.2.2.2.2.2] at hl; exact hl.2.1
  have hCallerLoaded0 : bytesLoaded (linkedBytes disp1 disp2) e.base e.cpu.mem := by
    rcases hVar with h0 | h1
    · have hl := hadm.loaded; rw [h0.2.2.2.2.2.2] at hl; exact hl.1
    · have hl := hadm.loaded; rw [h1.2.2.2.2.2.2] at hl; exact hl.1
  have hAgree1 : ∀ s ins, fetchAt c1Bytes c1InstrAt c1Base s = some ins → e.fetch s = some ins := by
    rcases hVar with h0 | h1
    · intro s ins hs; rw [h0.2.2.2.2.2.1]
      exact fetchAt_callee1_agree e.base c1Base disp1 disp2 _ (fun p hp => hDisj01 p (by change (p - e.base).toNat < e.textSize; rw [hText]; exact hp)) s ins hs
    · intro s ins hs; rw [h1.2.2.2.2.2.1]
      exact fetchAt_callee1_agree e.base c1Base disp1 disp2 _ (fun p hp => hDisj01 p (by change (p - e.base).toNat < e.textSize; rw [hText]; exact hp)) s ins hs
  have hCallerFetch : ∀ s off ins,
      bytesLoaded (linkedBytes disp1 disp2) e.base s.mem →
      s.rip = e.base + BitVec.ofNat 64 off →
      instrAt disp1 disp2 off = some ins →
      off + ins.len ≤ 67 →
      e.fetch s = some ins := by
    intro s off ins hload hrip hinstr hfit
    have hf := fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s off ins
      hload hrip hinstr (by rw [linkedBytes_size]; exact hfit)
    rcases hVar with h0 | h1
    · dsimp only [disp1, disp2] at hf; rw [h0.2.2.2.2.2.1]; simp [combinedFetch, hf]
    · dsimp only [disp1, disp2] at hf; rw [h1.2.2.2.2.2.1]; simp [combinedFetch, hf]
  have hstack_no_code : ∀ p, stack e p → ¬code e p := fun p hp => (hadm.stackApart p hp).1
  have hstack_no_c1 : ∀ p, stack e p → ¬((p - c1Base).toNat < c1Bytes.size) :=
    fun p hp hc => (hC1Auth p hc).2.2 (hadm.stackPerm p hp).2
  have hstack_no_c3 : ∀ p, stack e p → ¬((p - c3Base).toNat < c3Bytes.size) :=
    fun p hp hc => (hC3Auth p hc).2.2 (hadm.stackPerm p hp).2
  have hstack_no_read : ∀ p, stack e p → ¬spec.readable m a p := fun p hp => (hadm.stackApart p hp).2.1
  have hstack_no_write : ∀ p, stack e p → ¬spec.writable m a p := fun p hp => (hadm.stackApart p hp).2.2
  have hmem_stack_preserve_caller : ∀ (mem : Mem) (baseOff : Nat) (v : Val)
      (_hIn : ∀ j < 8, stack e (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (baseOff + j))),
      bytesLoaded (linkedBytes disp1 disp2) e.base mem →
      bytesLoaded (linkedBytes disp1 disp2) e.base
        (mem.writeN (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 baseOff) v 8) := by
    intro mem baseOff v hIn hl
    refine ⟨hl.1, fun k => ⟨(hl.2 k).1, ?_⟩⟩
    rw [writeN_read_outside _ _ _ _ _ (fun j hj heq => by
      have heq' : e.base + BitVec.ofNat 64 k.val = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (baseOff + j) := by
        rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hst : stack e (e.base + BitVec.ofNat 64 k.val) := by rw [heq']; exact hIn j hj
      exact hstack_no_code _ hst (by
        have hk : k.val < 67 := by rw [← linkedBytes_size disp1 disp2]; exact k.isLt
        change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), hText, bytes0_size]
        exact hk))]
    exact (hl.2 k).2
  have hmem_stack_preserve_c1 : ∀ (mem : Mem) (baseOff : Nat) (v : Val)
      (_hIn : ∀ j < 8, stack e (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (baseOff + j))),
      bytesLoaded c1Bytes c1Base mem →
      bytesLoaded c1Bytes c1Base
        (mem.writeN (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 baseOff) v 8) := by
    intro mem baseOff v hIn hl
    refine ⟨hl.1, fun k => ⟨(hl.2 k).1, ?_⟩⟩
    rw [writeN_read_outside _ _ _ _ _ (fun j hj heq => by
      have heq' : c1Base + BitVec.ofNat 64 k.val = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (baseOff + j) := by
        rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hst : stack e (c1Base + BitVec.ofNat 64 k.val) := by rw [heq']; exact hIn j hj
      exact hstack_no_c1 _ hst (by
        have hk : k.val < 15 := by simpa [c1Bytes_size] using k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
        exact k.isLt))]
    exact (hl.2 k).2
  have hRdi0 : e.cpu.regs.get .rdi = addr a.validator := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 0 (by simp [argsList])
  have hRsi0 : e.cpu.regs.get .rsi = addr a.out := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 1 (by simp [argsList])
  have hPc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hEO] using hadm.pc
  -- Step 0: i0 (sub $40, %rsp) at 0
  have hf0 : e.fetch e.cpu = some i0 :=
    hCallerFetch e.cpu 0 i0 hCallerLoaded0 hPc0 rfl (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrsp1, hother1⟩ := step_sub_rsp e.cpu hadm.live
  rw [← hs1_eq] at hlive1 hmem1 hrip1 hdf1 hrsp1 hother1
  have hPc1 : s1.rip = e.base + BitVec.ofNat 64 4 := by
    rw [hrip1, hPc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrsp1_eq : s1.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := hrsp1
  have hrdi1 : s1.regs.get .rdi = addr a.validator := by rw [hother1 .rdi (by decide), hRdi0]
  have hrsi1 : s1.regs.get .rsi = addr a.out := by rw [hother1 .rsi (by decide), hRsi0]
  have hCallerLoaded1 : bytesLoaded (linkedBytes disp1 disp2) e.base s1.mem := by
    rw [hmem1]; exact hCallerLoaded0
  -- Step 1: i4 (mov %rdi, (%rsp)) at 4
  have hf1 : e.fetch s1 = some i4 :=
    hCallerFetch s1 4 i4 hCallerLoaded1 hPc1 rfl (by decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i4 s1 := ⟨_, rfl⟩
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hregs2⟩ := step_mov_store_rsp0 s1 hlive1
  rw [← hs2_eq] at hlive2 hmem2 hrip2 hdf2 hregs2
  have hPc2 : s2.rip = e.base + BitVec.ofNat 64 8 := by
    rw [hrip2, hPc1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem2' : s2.mem = e.cpu.mem.writeN (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 8) (addr a.validator) 8 := by
    rw [hmem2, hmem1, hrsp1_eq, hrdi1, val_sub_40_eq_48_add_8]
  have hCallerLoaded2 : bytesLoaded (linkedBytes disp1 disp2) e.base s2.mem := by
    rw [hmem2']; exact hmem_stack_preserve_caller e.cpu.mem 8 _ (fun j hj => hstackIn (8 + j) (by omega)) hCallerLoaded0
  -- Step 2: i8 (mov %rsi, 8(%rsp)) at 8
  have hf2 : e.fetch s2 = some i8 :=
    hCallerFetch s2 8 i8 hCallerLoaded2 hPc2 rfl (by decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i8 s2 := ⟨_, rfl⟩
  obtain ⟨hlive3, hmem3, hrip3, hdf3, hregs3⟩ := step_mov_store_rsp s2 8#64 .rsi 5 hlive2
  rw [← hs3_eq] at hlive3 hmem3 hrip3 hdf3 hregs3
  have hPc3 : s3.rip = e.base + BitVec.ofNat 64 13 := by
    rw [hrip3, hPc2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem3' : s3.mem = s2.mem.writeN (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 16) (addr a.out) 8 := by
    rw [hmem3, hregs2, hrsp1_eq, hrsi1, val_sub_40_add8_eq_48_add16]
  have hCallerLoaded3 : bytesLoaded (linkedBytes disp1 disp2) e.base s3.mem := by
    rw [hmem3']; exact hmem_stack_preserve_caller s2.mem 16 _ (fun j hj => hstackIn (16 + j) (by omega)) hCallerLoaded2
  -- Step 3: i13 (lea 16(%rsp), %rsi) at 13
  have hf3 : e.fetch s3 = some i13 :=
    hCallerFetch s3 13 i13 hCallerLoaded3 hPc3 rfl (by decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i13 s3 := ⟨_, rfl⟩
  obtain ⟨hlive4, hmem4, hrip4, hdf4, hrsi4, hother4⟩ := step_lea_rsi_rsp16 s3 hlive3
  rw [← hs4_eq] at hlive4 hmem4 hrip4 hdf4 hrsi4 hother4
  have hPc4 : s4.rip = e.base + BitVec.ofNat 64 18 := by
    rw [hrip4, hPc3, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    rw [hother4 .rsp (by decide), hregs3, hregs2, hrsp1_eq]
  have hrdi4 : s4.regs.get .rdi = addr a.validator := by
    rw [hother4 .rdi (by decide), hregs3, hregs2, hrdi1]
  have hrsi4_eq : s4.regs.get .rsi = e.cpu.regs.get .rsp - 24#64 := by
    rw [hrsi4, hregs3, hregs2, hrsp1_eq, val_sub_40_add16_eq_24]
  have hCallerLoaded4 : bytesLoaded (linkedBytes disp1 disp2) e.base s4.mem := by
    rw [hmem4]; exact hCallerLoaded3
  -- Step 4: i18 disp1 (call disp1) at 18
  have hf4 : e.fetch s4 = some (i18 disp1) :=
    hCallerFetch s4 18 (i18 disp1) hCallerLoaded4 hPc4 rfl (by simp)
  have hcanonC1 : canonical (s4.rip + 5#64 + disp1) = true := by
    have ht : s4.rip + 5#64 + disp1 = c1Base := by
      rw [hPc4]; exact val_add_18_5_sub _ _
    have hc := bytesLoaded_canonical_at hC1Loaded0 0 (by rw [c1Bytes_size]; omega)
    rw [show c1Base + BitVec.ofNat 64 0 = c1Base from BitVec.add_zero c1Base] at hc
    rw [ht]; exact hc
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step (i18 disp1) s4 := ⟨_, rfl⟩
  obtain ⟨hlive5, hmem5, hrip5, hdf5, hrsp5, hother5⟩ := step_call_rel s4 disp1 hlive4 hcanonC1
  change s5 = X86.step (i18 disp1) s4 at hs5_eq
  rw [← hs5_eq] at hlive5 hmem5 hrip5 hdf5 hrsp5 hother5
  have hPc5 : s5.rip = c1Base := by
    rw [hrip5, hPc4]; exact val_add_18_5_sub _ _
  have hrsp5_eq : s5.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := by
    rw [hrsp5, hrsp4, val_sub_40_8]
  have hrdi5 : s5.regs.get .rdi = addr a.validator := by
    rw [hother5 .rdi (by decide), hrdi4]
  have hrsi5 : s5.regs.get .rsi = e.cpu.regs.get .rsp - 24#64 := by
    rw [hother5 .rsi (by decide), hrsi4_eq]
  have hmem5' : s5.mem = s4.mem.writeN (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 0) (e.base + 23#64) 8 := by
    rw [hmem5, hrsp4, hPc4]
    have ha1 : e.cpu.regs.get .rsp - 40#64 - 8#64 = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 0 := val_sub_40_8_add0 _
    have ha2 : e.base + BitVec.ofNat 64 18 + 5#64 = e.base + 23#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha1, ha2]
  have hC1Loaded5 : bytesLoaded c1Bytes c1Base s5.mem := by
    have hc1_2 : bytesLoaded c1Bytes c1Base s2.mem := by
      rw [hmem2']; exact hmem_stack_preserve_c1 e.cpu.mem 8 (addr a.validator) (fun j hj => hstackIn (8 + j) (by omega)) hC1Loaded0
    have hc1_3 : bytesLoaded c1Bytes c1Base s3.mem := by
      rw [hmem3']; exact hmem_stack_preserve_c1 s2.mem 16 (addr a.out) (fun j hj => hstackIn (16 + j) (by omega)) hc1_2
    rw [hmem5']; exact hmem_stack_preserve_c1 s4.mem 0 (e.base + 23#64) (fun j hj => by rw [Nat.zero_add]; exact hstackIn j (by omega)) (by rw [hmem4]; exact hc1_3)
  have hCallerLoaded5 : bytesLoaded (linkedBytes disp1 disp2) e.base s5.mem := by
    rw [hmem5']; exact hmem_stack_preserve_caller s4.mem 0 (e.base + 23#64) (fun j hj => by rw [Nat.zero_add]; exact hstackIn j (by omega)) hCallerLoaded4
  -- Temporary output address for callee 1: rsp0 - 24
  let tmpOut : Nat := (e.cpu.regs.get .rsp - 24#64).toNat
  have htmpOut_nat : tmpOut = (e.cpu.regs.get .rsp).toNat - 24 := by
    exact val_sub_24_toNat _ hrsp0_ge
  have htmpOut_addr : addr tmpOut = e.cpu.regs.get .rsp - 24#64 := by
    simp only [addr, htmpOut_nat]; exact val_ofNat_sub_24 _ hrsp0_ge
  have htmpOut_in : ∀ j < 8, stack e (addr tmpOut + BitVec.ofNat 64 j) := by
    intro j hj
    rw [htmpOut_addr]
    have ha : e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 j =
        e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (24 + j) := val_sub_24_add _ _
    rw [ha]; exact hstackIn (24 + j) (by omega)
  have htmpOut_fit : Fits tmpOut 8 := by unfold Fits; omega
  have htmpOut_mod8 : tmpOut % 8 = 0 := by
    rw [htmpOut_nat]
    have hal := hadm.aligned
    omega
  have htmpOut_sub : ∀ p, Within tmpOut 8 p → stack e p := by
    intro p hw
    have hpeq : addr tmpOut + BitVec.ofNat 64 (p.toNat - tmpOut) = p := by
      apply BitVec.eq_of_toNat_eq
      have hlt : tmpOut + (p.toNat - tmpOut) < 2 ^ 64 := by
        unfold Fits at htmpOut_fit; unfold Within at hw; omega
      rw [addr_add_nat tmpOut (p.toNat - tmpOut) hlt]
      simp only [addr, BitVec.toNat_ofNat]
      unfold Within at hw; omega
    rw [← hpeq]
    exact htmpOut_in (p.toNat - tmpOut) (by unfold Within at hw; omega)
  have htmpOut_disj_val : Apart tmpOut 8 a.validator 128 := by
    refine Classical.byContradiction fun hnot => ?_
    unfold Apart at hnot
    have hmax_lt : max tmpOut a.validator < 2 ^ 64 := by
      have hv := hentry.2.1; unfold Fits at hv; unfold Fits at htmpOut_fit; omega
    have hmax_nat : (addr (max tmpOut a.validator)).toNat = max tmpOut a.validator := by
      simp only [addr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hmax_lt
    have hp : Within tmpOut 8 (addr (max tmpOut a.validator)) := by
      unfold Within; rw [hmax_nat]; omega
    have hr : spec.readable m a (addr (max tmpOut a.validator)) := by
      change Within a.validator 128 (addr (max tmpOut a.validator))
      unfold Within; rw [hmax_nat]; omega
    exact hstack_no_read _ (htmpOut_sub _ hp) hr
  have hs5_mem_outside : ∀ p, ¬stack e p → s5.mem.read p = e.cpu.mem.read p := by
    intro p hnst
    have h54 : s5.mem.read p = s4.mem.read p := by
      rw [hmem5']
      exact writeN_read_outside _ _ _ _ 8 (fun j hj heq => hnst (by rw [heq, BitVec.add_zero]; exact hstackIn j (by omega)))
    have h43 : s4.mem.read p = s3.mem.read p := by rw [hmem4]
    have h32 : s3.mem.read p = s2.mem.read p := by
      rw [hmem3']
      exact writeN_read_outside _ _ _ _ 8 (fun j hj heq => hnst (by rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstackIn (16 + j) (by omega)))
    have h20 : s2.mem.read p = e.cpu.mem.read p := by
      rw [hmem2']
      exact writeN_read_outside _ _ _ _ 8 (fun j hj heq => hnst (by rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstackIn (8 + j) (by omega)))
    rw [h54, h43, h32, h20]
  have hs5_mem_m : ∀ p, ¬stack e p → s5.mem.read p = m p :=
    fun p hnst => (hs5_mem_outside p hnst).trans (hadm.memory p)
  have hs5_read_val48 : s5.mem.read (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
    apply hs5_mem_m
    intro hst
    exact hstack_no_read _ hst (by
      show Within a.validator 128 (addr (a.validator + 48))
      unfold Within
      have hv := hentry.2.1; unfold Fits at hv
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)
  -- Call callee 1: lantern_has_eth1_withdrawal_credential
  let c1Args : HasEth1WithdrawalCredential.Args := ⟨a.validator, tmpOut⟩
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
  have hc1Ent : HasEth1WithdrawalCredential.spec.entry s5.mem.read c1Args :=
    ⟨hentry.1, hentry.2.1, htmpOut_mod8, htmpOut_fit, htmpOut_disj_val⟩
  have hc1Stack_sub : ∀ p, stack eC1 p → stack e p := by
    intro p hp
    unfold stack stackLow at hp ⊢
    dsimp only [eC1] at hp
    rw [hrsp5_eq] at hp; rw [hb56] at ⊢
    have hlow : e.cpu.regs.get .rsp - 48#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 48#64 := val_sub_48_add8_sub8 _
    rw [hlow] at hp
    have heq : p - (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 56) = p - (e.cpu.regs.get .rsp - 48#64) := val_sub_diff_56 _ _
    rw [heq]; omega
  have hcanonC1Ret : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
    have hret_eq : s5.mem.readSize .q (s5.regs.get .rsp) = e.base + 23#64 := by
      rw [hrsp5_eq, hmem5', BitVec.add_zero]
      exact readSize_q_writeN_self _ _ _ (val_sub_48_fits _ hrsp0_ge)
    rw [hret_eq]
    have h23 : e.base + 23#64 = e.base + BitVec.ofNat 64 23 := rfl
    rw [h23]
    exact bytesLoaded_canonical_at hCallerLoaded4 23 (by rw [linkedBytes_size]; omega)
  have hc1Adm : Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.machine.admissible
      eC1 s5.mem.read c1Args := by
    refine ⟨⟨⟨none, .mainnet, some .capella, 0⟩, by decide, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := hC1Loaded5
        live := hlive5
        pc := by simpa [eC1] using hPc5
        memory := fun _ => rfl
        argCount := by simp [HasEth1WithdrawalCredential.argsList]
        argFit := by
          intro x hx
          simp only [c1Args, HasEth1WithdrawalCredential.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · have := hentry.2.1; unfold Fits at this; omega
          · unfold Fits at htmpOut_fit; omega
        argValues := by
          intro i hi
          match i with
          | 0 => simpa [eC1, c1Args, HasEth1WithdrawalCredential.argsList, sysvArgRegs] using hrdi5
          | 1 => simpa [eC1, c1Args, HasEth1WithdrawalCredential.argsList, sysvArgRegs, htmpOut_addr] using hrsi5
          | _ + 2 => change _ < 2 at hi; omega
        direction := by rw [hdf5, hdf4, hdf3, hdf2, hdf1]; exact hadm.direction
        aligned := by
          rw [hrsp5_eq]; exact val_sub_48_aligned _ hrsp0_ge hadm.aligned
        stackFits := by
          rw [hrsp5_eq]; exact val_sub_48_stackFits _ hrsp0_ge hrsp0_le
        returnCanonical := hcanonC1Ret
        stackApart := fun p hp => by
          have hp' := hc1Stack_sub p hp
          refine ⟨fun hc => hstack_no_c1 p hp' hc, hstack_no_read p hp', fun hw => ?_⟩
          change Within tmpOut 8 p at hw
          have hsub : (p - (e.cpu.regs.get .rsp - 48#64)).toNat < 8 := by
            unfold stack stackLow at hp; dsimp only [eC1] at hp; rw [hrsp5_eq] at hp
            have hlow : e.cpu.regs.get .rsp - 48#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 48#64 := val_sub_48_add8_sub8 _
            rwa [hlow] at hp
          unfold Within at hw
          have hlt : p.toNat < (e.cpu.regs.get .rsp).toNat - 40 := val_addr_sub_diff_lt _ _ hsub hrsp0_ge
          omega
        dataApart := fun p hp hc => hstack_no_c1 p (htmpOut_sub p hp) hc
        codePerm := fun p hc => ⟨(hC1Auth p hc).1, (hC1Auth p hc).2.1⟩
        stackPerm := fun p hp => hadm.stackPerm p (hc1Stack_sub p hp)
        readPerm := fun p hp => hadm.readPerm p hp
        writePerm := fun p hp => hadm.stackPerm p (htmpOut_sub p hp) }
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
    have htoNat : (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j).toNat =
        (e.cpu.regs.get .rsp).toNat - 48 + j := val_sub_48_add_off_toNat _ hrsp0_ge hrsp0_le j (by omega)
    rw [htoNat] at hw
    omega
  obtain ⟨hfc1_live, hlenC1, hreadsC1, hwritesC1, hnocallC1, hrspC1⟩ :=
    eth1_trace_info hC1Loaded5 hlive5 hPc5 (by rw [hrsi5, htmpOut_addr]) htmpOut_fit hdisjOut1
      hdisjStack1 hcanonC1Ret hrunC1 hclC1
  have hfc1_rip : fc1.rip = e.base + 23#64 := by
    have h1 := hRetC1.1
    have hr : s5.mem.readSize .q (s5.regs.get .rsp) = e.base + 23#64 := by
      rw [hrsp5_eq, hmem5', BitVec.add_zero]
      exact readSize_q_writeN_self _ _ _ (val_sub_48_fits _ hrsp0_ge)
    rw [h1, hr]
  have hfc1_rsp : fc1.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    have h1 := hRetC1.2.1
    change fc1.regs.get .rsp = s5.regs.get .rsp + 8 at h1
    rw [h1, hrsp5_eq]; exact val_sub_48_add_8_eq_40 _
  have hfc1_saved : ∀ g ∈ sysvCalleeSaved, fc1.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hg_ne_rsp : g ≠ .rsp := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hg_ne_rsi : g ≠ .rsi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h1 := hRetC1.2.2.1 g hg
    change fc1.regs.get g = s5.regs.get g at h1
    rw [h1, hother5 g hg_ne_rsp, hother4 g hg_ne_rsi, hregs3, hregs2, hother1 g hg_ne_rsp]
  have hfc1_df : fc1.flags.df = false := hRetC1.2.2.2
  have hfc1_mem_outside : ∀ p, ¬Within tmpOut 8 p → ¬stack eC1 p → fc1.mem.read p = s5.mem.read p :=
    fun p hnw hnst => hGC1.unchanged p hnw (fun h => h) hnst
  have hfc1_mem_noStack : ∀ p, ¬stack e p → fc1.mem.read p = m p :=
    fun p hnst => (hfc1_mem_outside p (fun hw => hnst (htmpOut_sub p hw))
      (fun hs => hnst (hc1Stack_sub p hs))).trans (hs5_mem_m p hnst)
  have hfc1_preserve_loaded : ∀ (bs : ByteArray) (b : Val),
      (∀ k : Fin bs.size, ¬stack e (b + BitVec.ofNat 64 k.val)) →
      bytesLoaded bs b e.cpu.mem → bytesLoaded bs b fc1.mem := by
    intro bs b hnst ⟨hfit, hb⟩
    refine ⟨hfit, fun k => ⟨(hb k).1, ?_⟩⟩
    rw [hfc1_mem_outside _ (fun hw => hnst k (htmpOut_sub _ hw)) (fun hs => hnst k (hc1Stack_sub _ hs)),
      hs5_mem_outside _ (hnst k)]
    exact (hb k).2
  have hCallerLoaded_fc1 : bytesLoaded (linkedBytes disp1 disp2) e.base fc1.mem :=
    hfc1_preserve_loaded (linkedBytes disp1 disp2) e.base (fun k hst =>
      hstack_no_code _ hst (by
        have hk : k.val < 67 := by rw [← linkedBytes_size disp1 disp2]; exact k.isLt
        change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), hText, bytes0_size]
        exact hk)) hCallerLoaded0
  have hfc1_not_stack1 : ∀ (off : Nat), 8 ≤ off → off < 56 →
      ¬stack eC1 (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 off) := by
    intro off hge hlt hst
    unfold stack stackLow at hst; dsimp only [eC1] at hst; rw [hrsp5_eq] at hst
    have hlow : e.cpu.regs.get .rsp - 48#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 48#64 := val_sub_48_add8_sub8 _
    rw [hlow] at hst
    have hdiff : e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 off - (e.cpu.regs.get .rsp - 48#64) =
        BitVec.ofNat 64 off := val_add_sub_cancel_left _ _
    rw [hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hst
    omega
  have hfc1_not_tmpOut_low : ∀ (off : Nat), off < 24 →
      ¬Within tmpOut 8 (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 off) := by
    intro off hoff hw
    unfold Within at hw
    have htoNat : (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 off).toNat =
        (e.cpu.regs.get .rsp).toNat - 48 + off := val_sub_48_add_off_toNat _ hrsp0_ge hrsp0_le off (by omega)
    rw [htoNat, htmpOut_nat] at hw
    omega
  have hfc1_not_tmpOut_high : ∀ (off : Nat), 32 ≤ off → off < 56 →
      ¬Within tmpOut 8 (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 off) := by
    intro off hge hlt hw
    unfold Within at hw
    have htoNat : (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 off).toNat =
        (e.cpu.regs.get .rsp).toNat - 48 + off := val_sub_48_add_off_toNat _ hrsp0_ge hrsp0_le off (by omega)
    rw [htoNat, htmpOut_nat] at hw
    omega
  have hfc1_read_slot8 : fc1.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.validator := by
    have hfitRsp40 : Fits (e.cpu.regs.get .rsp - 40#64).toNat 8 := val_sub_40_fits _ hrsp0_ge
    have haddrRsp40 : addr (e.cpu.regs.get .rsp - 40#64).toNat = e.cpu.regs.get .rsp - 40#64 :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    have hmem_eq : fc1.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) =
        (e.cpu.mem.writeN (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 8) (addr a.validator) 8).readSize .q
          (e.cpu.regs.get .rsp - 40#64) := by
      apply readSize_q_eq_of_bytes
      intro j hj
      have ha : e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j =
          e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 + j) := val_sub_40_add_j _ _
      rw [ha, hfc1_mem_outside _ (hfc1_not_tmpOut_low (8 + j) (by omega)) (hfc1_not_stack1 (8 + j) (by omega) (by omega))]
      rw [hmem5', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
        rw [BitVec.add_zero] at heq
        have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 48#64)).mp heq)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at h1; omega)]
      rw [hmem4, hmem3', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
        have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 48#64)).mp heq)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 16 + k < 2 ^ 64)] at h1; omega)]
      rw [hmem2']
    rw [hmem_eq]
    rw [← val_sub_40_eq_48_add_8]
    exact readSize_q_writeN_self _ _ _ hfitRsp40
  have hfc1_read_slot16 : fc1.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = addr a.out := by
    have hfitRsp32 : Fits (e.cpu.regs.get .rsp - 32#64).toNat 8 := val_sub_32_fits _ hrsp0_ge
    have haddrRsp32 : addr (e.cpu.regs.get .rsp - 32#64).toNat = e.cpu.regs.get .rsp - 32#64 :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    have hmem_eq : fc1.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) =
        (s2.mem.writeN (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 16) (addr a.out) 8).readSize .q
          (e.cpu.regs.get .rsp - 32#64) := by
      apply readSize_q_eq_of_bytes
      intro j hj
      have ha : e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j =
          e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (16 + j) := val_sub_32_add_j _ _
      rw [ha, hfc1_mem_outside _ (hfc1_not_tmpOut_low (16 + j) (by omega)) (hfc1_not_stack1 (16 + j) (by omega) (by omega))]
      rw [hmem5', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
        rw [BitVec.add_zero] at heq
        have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 48#64)).mp heq)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 + j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at h1; omega)]
      rw [hmem4, hmem3']
    rw [hmem_eq]
    rw [← val_sub_40_add8_eq_48_add16, val_sub_40_add_8_eq_32]
    exact readSize_q_writeN_self _ _ _ hfitRsp32
  have hfc1_read_ret : fc1.mem.readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    apply readSize_q_eq_of_bytes
    intro j hj
    have ha : e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
        e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (48 + j) := val_add_j_sub_48 _ _
    rw [ha, hfc1_mem_outside _ (hfc1_not_tmpOut_high (48 + j) (by omega) (by omega))
      (hfc1_not_stack1 (48 + j) (by omega) (by omega))]
    rw [hmem5', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      rw [BitVec.add_zero] at heq
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 48#64)).mp heq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at h1; omega)]
    rw [hmem4, hmem3', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 48#64)).mp heq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 + k < 2 ^ 64)] at h1; omega)]
    rw [hmem2', writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
      have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 48#64)).mp heq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 + k < 2 ^ 64)] at h1; omega)]
  -- Step 5: i23 (mov 16(%rsp), %rax) at 23
  have hf5 : e.fetch fc1 = some i23 :=
    hCallerFetch fc1 23 i23 hCallerLoaded_fc1 hfc1_rip rfl (by decide)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i23 fc1 := ⟨_, rfl⟩
  obtain ⟨hlive6, hmem6, hrip6, hdf6, hrax6, hother6⟩ := step_mov_load_rsp fc1 .rax 16#64 5 hfc1_live
  change s6 = X86.step i23 fc1 at hs6_eq
  rw [← hs6_eq] at hlive6 hmem6 hrip6 hdf6 hrax6 hother6
  have hPc6 : s6.rip = e.base + BitVec.ofNat 64 28 := by
    rw [hrip6, hfc1_rip, BitVec.add_assoc]; rfl
  have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    rw [hother6 .rsp (by decide), hfc1_rsp]
  have heth1_eq : HasEth1WithdrawalCredential.hasEth1Bool s5.mem.read c1Args =
      HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ := by
    simp only [HasEth1WithdrawalCredential.hasEth1Bool_eq, c1Args, hs5_read_val48]
  have hrax6_val : s6.regs.get .rax =
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1#64 else 0#64) := by
    have hHold : HoldsU64 fc1.mem.read tmpOut
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1 else 0) := by
      rw [← heth1_eq]; exact hGC1.result.2
    have haddr : fc1.regs.get .rsp + 16#64 = addr tmpOut := by
      rw [hfc1_rsp, htmpOut_addr]; exact val_sub_40_add16_eq_24 _
    rw [hrax6, haddr, readSize_q_eq_ofNat_u64At fc1.mem fc1.mem.read tmpOut (fun _ => rfl) htmpOut_fit,
      hHold.2]
    cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> rfl
  have hCallerLoaded6 : bytesLoaded (linkedBytes disp1 disp2) e.base s6.mem := by
    rw [hmem6]; exact hCallerLoaded_fc1
  -- Step 6: i28 (test %rax, %rax) at 28
  have hf6 : e.fetch s6 = some i28 :=
    hCallerFetch s6 28 i28 hCallerLoaded6 hPc6 rfl (by decide)
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i28 s6 := ⟨_, rfl⟩
  obtain ⟨hlive7, hmem7, hrip7, hdf7, hzf7, hregs7⟩ := step_test_rax s6 hlive6
  rw [← hs7_eq] at hlive7 hmem7 hrip7 hdf7 hzf7 hregs7
  have hPc7 : s7.rip = e.base + BitVec.ofNat 64 31 := by
    rw [hrip7, hPc6, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hCallerLoaded7 : bytesLoaded (linkedBytes disp1 disp2) e.base s7.mem := by
    rw [hmem7]; exact hCallerLoaded6
  -- Step 7: i31 (jne +0x13) at 31
  have hf7 : e.fetch s7 = some i31 :=
    hCallerFetch s7 31 i31 hCallerLoaded7 hPc7 rfl (by decide)
  have hcanon52 : canonical (s7.rip + 2#64 + 0x13#64) = true := by
    have ht : s7.rip + 2#64 + 0x13#64 = e.base + BitVec.ofNat 64 52 := by
      rw [hPc7, BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [ht]; exact bytesLoaded_canonical_at hCallerLoaded7 52 (by rw [linkedBytes_size]; omega)
  obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step i31 s7 := ⟨_, rfl⟩
  obtain ⟨hlive8, hmem8, hrip8, hdf8, hregs8⟩ := step_jcc_ne s7 hlive7 hcanon52
  rw [← hs8_eq] at hlive8 hmem8 hrip8 hdf8 hregs8
  have hmem8_fc1 : s8.mem = fc1.mem := hmem8.trans (hmem7.trans hmem6)
  have hrsp8 : s8.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    rw [hregs8, hregs7, hrsp6]
  have hdf8_eq : s8.flags.df = false := by
    rw [hdf8, hdf7, hdf6, hfc1_df]
  have hsaved8 : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hg_ne_rax : g ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hregs8, hregs7, hother6 g hg_ne_rax, hfc1_saved g hg]
  have hCallerLoaded8 : bytesLoaded (linkedBytes disp1 disp2) e.base s8.mem := by
    rw [hmem8_fc1]; exact hCallerLoaded_fc1
  -- Common prefix observation
  have hrunC1_lifted : Run e.fetch s5 trC1 fc1 := run_mono hAgree1 hrunC1
  have hfoldC1 : (trC1.map Prod.snd).foldl (fun st i => X86.step i st) s5 = fc1 :=
    run_foldl_eq hrunC1
  have hC1_dataR : dataBytes e false (observe s5 (trC1.map Prod.snd)) =
      [e.cpu.regs.get .rdi + 48#64].filter (fun p => !decide (stack e p) && !decide (code e p)) := by
    unfold dataBytes
    rw [hreadsC1]
    have hrdi5' : s5.regs.get .rdi = e.cpu.regs.get .rdi := by rw [hrdi5, hRdi0]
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
    unfold dataBytes
    rw [hwritesC1]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
      List.filter_eq_nil_iff, List.mem_map, List.mem_range]
    rintro p ⟨j, hj, rfl⟩
    rw [hrsi5, ← htmpOut_addr]
    simp [htmpOut_in j hj]
  have hC1_calls : calls e (observe s5 (trC1.map Prod.snd)) = [] :=
    calls_eq_nil_of_no_call e _ hnocallC1
  have hC1_obs_rsp : ∀ x ∈ observe s5 (trC1.map Prod.snd),
      (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 56 := by
    intro x hx
    rw [hrspC1 x hx, hrsp5_eq]
    have hle : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 48#64)).toNat = 56 := val_rsp_diff_56 _ hrsp0_ge hrsp0_le
    omega
  let obsPre := [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i13), (s4, i18 disp1)]
  have hPre_acc : accessList obsPre =
      [⟨true, s1.regs.get .rsp, 8⟩, ⟨true, s2.regs.get .rsp + 8#64, 8⟩,
       ⟨true, s4.regs.get .rsp - 8#64, 8⟩] := by
    change accessList [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i13), (s4, i18 disp1)] = _
    simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have hPre_dataR : dataBytes e false obsPre = [] := by
    unfold dataBytes; rw [hPre_acc]; rfl
  have hPre_dataW : dataBytes e true obsPre = [] := by
    have hflt : (accessList obsPre).filter (fun x => x.write == true) =
        [⟨true, s1.regs.get .rsp, 8⟩, ⟨true, s2.regs.get .rsp + 8#64, 8⟩,
         ⟨true, s4.regs.get .rsp - 8#64, 8⟩] := by rw [hPre_acc]; rfl
    unfold dataBytes; rw [hflt]
    apply filter_stack_addresses_nil
    intro d hd j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · dsimp only at hj; rw [hrsp1_eq, val_sub_40_add_j]; exact hstackIn (8 + j) (by omega)
    · dsimp only at hj; rw [hregs2, hrsp1_eq, val_sub_40_add_8_eq_32, val_sub_32_add_j]; exact hstackIn (16 + j) (by omega)
    · dsimp only at hj; rw [hrsp4, val_sub_40_sub8_add_j]; exact hstackIn j (by omega)
  have hPre_calls : calls e obsPre = ["lantern_has_eth1_withdrawal_credential"] := by
    simp only [obsPre, calls, List.filterMap_cons, List.filterMap_nil, callName]
    have ht : s4.rip + BitVec.ofNat 64 5 + disp1 = c1Base := by
      rw [hPc4]; exact val_add_18_5_sub _ _
    change [e.calleeName (s4.rip + BitVec.ofNat 64 5 + disp1)] = _
    rw [ht, hC1Name]
  have hPre_obs_rsp : ∀ x ∈ obsPre, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 56 := by
    intro x hx
    simp only [obsPre, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · dsimp only; have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := val_rsp_diff_8 _ hrsp0_le
      omega
    · dsimp only; rw [hrsp1_eq]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le
      omega
    · dsimp only; rw [hregs2, hrsp1_eq]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le
      omega
    · dsimp only; rw [hregs3, hregs2, hrsp1_eq]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le
      omega
    · dsimp only; rw [hrsp4]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le
      omega
  -- Split on hasEth1Bool m ⟨a.validator, a.out⟩
  by_cases heth1 : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true
  · -- Branch 1: eth1 = true (19 steps)
    have hzf7_false : s7.flags.zf = false := by rw [hzf7, hrax6_val, heth1]; simp
    have hPc8 : s8.rip = e.base + BitVec.ofNat 64 52 := by
      rw [hrip8, hzf7_false]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hPc7, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hrax8 : s8.regs.get .rax = 1#64 := by
      rw [hregs8, hregs7, hrax6_val, heth1]; rfl
    -- Step 8: i52 (mov 8(%rsp), %rsi) at 52
    have hf8 : e.fetch s8 = some i52 :=
      hCallerFetch s8 52 i52 hCallerLoaded8 hPc8 rfl (by decide)
    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step i52 s8 := ⟨_, rfl⟩
    obtain ⟨hlive9, hmem9, hrip9, hdf9, hrsi9, hother9⟩ := step_mov_load_rsp s8 .rsi 8#64 5 hlive8
    change s9 = X86.step i52 s8 at hs9_eq
    rw [← hs9_eq] at hlive9 hmem9 hrip9 hdf9 hrsi9 hother9
    have hPc9 : s9.rip = e.base + BitVec.ofNat 64 57 := by
      rw [hrip9, hPc8, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrsi9_eq : s9.regs.get .rsi = addr a.out := by
      rw [hrsi9, hmem8_fc1, hrsp8]
      have ha : e.cpu.regs.get .rsp - 40#64 + 8#64 = e.cpu.regs.get .rsp - 32#64 := val_sub_40_add_8_eq_32 _
      rw [ha, hfc1_read_slot16]
    have hrax9 : s9.regs.get .rax = 1#64 := by rw [hother9 .rax (by decide), hrax8]
    have hrsp9 : s9.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by rw [hother9 .rsp (by decide), hrsp8]
    have hCallerLoaded9 : bytesLoaded (linkedBytes disp1 disp2) e.base s9.mem := by
      rw [hmem9]; exact hCallerLoaded8
    -- Step 9: i57 (mov %rax, (%rsi)) at 57
    have hf9 : e.fetch s9 = some i57 :=
      hCallerFetch s9 57 i57 hCallerLoaded9 hPc9 rfl (by decide)
    obtain ⟨s10, hs10_eq⟩ : ∃ s10 : Cpu, s10 = X86.step i57 s9 := ⟨_, rfl⟩
    obtain ⟨hlive10, hmem10, hrip10, hdf10, hregs10⟩ := step_mov_store_rsi0 s9 hlive9
    rw [← hs10_eq] at hlive10 hmem10 hrip10 hdf10 hregs10
    have hPc10 : s10.rip = e.base + BitVec.ofNat 64 60 := by
      rw [hrip10, hPc9, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmem10' : s10.mem = fc1.mem.writeN (addr a.out) 1#64 8 := by
      rw [hmem10, hrsi9_eq, hrax9, hmem9, hmem8_fc1]
    have hCallerLoaded10 : bytesLoaded (linkedBytes disp1 disp2) e.base s10.mem := by
      rw [hmem10']
      refine ⟨hCallerLoaded_fc1.1, fun k => ⟨(hCallerLoaded_fc1.2 k).1, ?_⟩⟩
      rw [writeN_read_outside_within _ _ 8 a.out hentry.2.2.2.1 _ (fun hw =>
        hadm.dataApart _ hw (by
          change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            mod_lt_of_size (linkedBytes_size disp1 disp2) (by decide) k, hText]
          simpa [bytes0_size, linkedBytes_size] using k.isLt))]
      exact (hCallerLoaded_fc1.2 k).2
    -- Step 10: i60 (xor %eax, %eax) at 60
    have hf10 : e.fetch s10 = some i60 :=
      hCallerFetch s10 60 i60 hCallerLoaded10 hPc10 rfl (by decide)
    obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Cpu, s11 = X86.step i60 s10 := ⟨_, rfl⟩
    obtain ⟨hlive11, hmem11, hrip11, hdf11, hrax11, hother11⟩ := step_xor_eax s10 hlive10
    rw [← hs11_eq] at hlive11 hmem11 hrip11 hdf11 hrax11 hother11
    have hPc11 : s11.rip = e.base + BitVec.ofNat 64 62 := by
      rw [hrip11, hPc10, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrsp11 : s11.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hother11 .rsp (by decide), hregs10, hrsp9]
    have hCallerLoaded11 : bytesLoaded (linkedBytes disp1 disp2) e.base s11.mem := by
      rw [hmem11]; exact hCallerLoaded10
    -- Step 11: i62 (add $40, %rsp) at 62
    have hf11 : e.fetch s11 = some i62 :=
      hCallerFetch s11 62 i62 hCallerLoaded11 hPc11 rfl (by decide)
    obtain ⟨s12, hs12_eq⟩ : ∃ s12 : Cpu, s12 = X86.step i62 s11 := ⟨_, rfl⟩
    obtain ⟨hlive12, hmem12, hrip12, hdf12, hrsp12, hother12⟩ := step_add_rsp s11 i62 (Or.inr rfl) hlive11
    rw [← hs12_eq] at hlive12 hmem12 hrip12 hdf12 hrsp12 hother12
    have hPc12 : s12.rip = e.base + BitVec.ofNat 64 66 := by
      rw [hrip12, hPc11, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrsp12_eq : s12.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hrsp12, hrsp11]; exact val_sub_40_add_40 _
    have hrax12 : s12.regs.get .rax = 0#64 := by
      rw [hother12 .rax (by decide), hrax11]
    have hmem12' : s12.mem = fc1.mem.writeN (addr a.out) 1#64 8 := by
      rw [hmem12, hmem11, hmem10']
    have hCallerLoaded12 : bytesLoaded (linkedBytes disp1 disp2) e.base s12.mem := by
      rw [hmem12]; exact hCallerLoaded11
    -- Step 12: i66 (ret) at 66
    have hf12 : e.fetch s12 = some i66 :=
      hCallerFetch s12 66 i66 hCallerLoaded12 hPc12 rfl (by decide)
    have hret12_eq : s12.mem.readSize .q (s12.regs.get .rsp) =
        e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hmem12', hrsp12_eq, ← hfc1_read_ret]
      apply readN_writeN_outside_eq _ _ _ hentry.2.2.2.1 _
      intro j hj hw
      have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        have ha : e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
            e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (48 + j) := val_add_j_sub_48 _ _
        rw [ha]; exact hstackIn (48 + j) (by omega)
      exact hstack_no_write _ hstk hw
    have hcanon12 : canonical (s12.mem.readSize .q (s12.regs.get .rsp)) = true := by
      rw [hret12_eq]; exact hadm.returnCanonical
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i66 s12 := ⟨_, rfl⟩
    obtain ⟨hliveF, hmemF, hripF, hrspF, hotherF, hdfF⟩ := step_ret s12 i66 (Or.inr rfl) hlive12 hcanon12
    rw [← hf_eq] at hliveF hmemF hripF hrspF hotherF hdfF
    -- Assemble Run & trace
    let trTail : List (Val × Instr) :=
      [(fc1.rip, i23), (s6.rip, i28), (s7.rip, i31), (s8.rip, i52),
       (s9.rip, i57), (s10.rip, i60), (s11.rip, i62), (s12.rip, i66)]
    let trace : List (Val × Instr) :=
      (e.cpu.rip, i0) :: (s1.rip, i4) :: (s2.rip, i8) :: (s3.rip, i13) ::
        (s4.rip, i18 disp1) :: (trC1 ++ trTail)
    have hrunTail : Run e.fetch fc1 trTail f :=
      .step hfc1_live hf5 (hs6_eq ▸ .step hlive6 hf6 (hs7_eq ▸ .step hlive7 hf7
        (hs8_eq ▸ .step hlive8 hf8 (hs9_eq ▸ .step hlive9 hf9 (hs10_eq ▸ .step hlive10 hf10
          (hs11_eq ▸ .step hlive11 hf11 (hs12_eq ▸ .step hlive12 hf12 (hf_eq ▸ .nil f))))))))
    have hrunC1_app : Run e.fetch s5 (trC1 ++ trTail) f := Run.append hrunC1_lifted hrunTail
    have hrun : Run e.fetch e.cpu trace f :=
      .step hadm.live hf0 (hs1_eq ▸ .step hlive1 hf1 (hs2_eq ▸ .step hlive2 hf2
        (hs3_eq ▸ .step hlive3 hf3 (hs4_eq ▸ .step hlive4 hf4 (hs5_eq ▸ hrunC1_app)))))
    have hclTail : closes 0 trTail = true := rfl
    have hcl : closes 0 trace = true := by
      dsimp only [trace]
      rw [closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl]
      exact closes_call_append rfl rfl hclC1 hclTail
    have hlen : trace.length = (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 19 else 27) := by
      simp [trace, trTail, hlenC1, heth1]
    have hexec_true : hasExecutionBool m a = true := by
      rw [hasExecutionBool_eq_or, heth1, Bool.true_or]
    have hHold : HoldsU64 f.mem.read a.out (if hasExecutionBool m a then 1 else 0) := by
      rw [hexec_true]
      refine ⟨by decide, ?_⟩
      rw [hmemF, hmem12']
      simp [u64At, readLE_write8 _ _ _ hentry.2.2.2.1]
    have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p := by
      intro p hnw hnst
      rw [hmemF, hmem12', writeN_read_outside_within _ _ 8 a.out hentry.2.2.2.1 p hnw]
      exact hfc1_mem_noStack p hnst
    have hOk : (f.regs.get .rax).toNat = Status.OK := by
      rw [hotherF .rax (by decide), hrax12]; rfl
    have hRet : Returned e f := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hripF, hret12_eq]
      · rw [hrspF, hrsp12_eq]; rfl
      · intro g hg
        have hne : ∀ (r : GPR), r ∈ sysvCalleeSaved → r ≠ .rsp ∧ r ≠ .rax ∧ r ≠ .rsi := by
          intro r hr
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have ⟨h1, h2, h3⟩ := hne g hg
        rw [hotherF g h1, hother12 g h1, hother11 g h2, hregs10, hother9 g h3, hsaved8 g hg]
      · rw [hdfF, hdf12, hdf11, hdf10, hdf9, hdf8_eq]
    let obsTail : List (Cpu × Instr) := [((fc1 : Cpu), i23), (s6, i28), (s7, i31), (s8, i52), (s9, i57), (s10, i60), (s11, i62), (s12, i66)]
    have hobs : observe e.cpu (trace.map Prod.snd) =
        obsPre ++ observe s5 (trC1.map Prod.snd) ++ obsTail := by
      have hpre_obs : observe e.cpu [i0, i4, i8, i13, i18 disp1] = obsPre := by
        dsimp only [obsPre]; simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
      have hpre_fold : [i0, i4, i8, i13, i18 disp1].foldl (fun s ins => X86.step ins s) e.cpu = s5 := by
        dsimp only [List.foldl_cons, List.foldl_nil]
        rw [← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq]
      have htail_obs : observe (fc1 : Cpu) [i23, i28, i31, i52, i57, i60, i62, i66] = obsTail := by
        dsimp only [obsTail]; simp only [observe, hs6_eq, hs7_eq, hs8_eq, hs9_eq, hs10_eq, hs11_eq, hs12_eq]
      dsimp only [trace, trTail]
      simp only [List.map_cons, List.map_append, List.map_nil]
      change observe e.cpu ([i0, i4, i8, i13, i18 disp1] ++ (trC1.map Prod.snd ++ [i23, i28, i31, i52, i57, i60, i62, i66])) = _
      rw [observe_append, observe_append, hpre_obs, hpre_fold, hfoldC1, htail_obs, List.append_assoc]
    have hTail_acc : accessList obsTail =
        [⟨false, fc1.regs.get .rsp + 16#64, 8⟩, ⟨false, s8.regs.get .rsp + 8#64, 8⟩,
         ⟨true, s9.regs.get .rsi, 8⟩, ⟨false, s12.regs.get .rsp, 8⟩] := by
      change accessList [((fc1 : Cpu), i23), (s6, i28), (s7, i31), (s8, i52), (s9, i57), (s10, i60), (s11, i62), (s12, i66)] = _
      simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
    have hTail_dataR : dataBytes e false obsTail = [] := by
      have hflt : (accessList obsTail).filter (fun x => x.write == false) =
          [⟨false, fc1.regs.get .rsp + 16#64, 8⟩, ⟨false, s8.regs.get .rsp + 8#64, 8⟩,
           ⟨false, s12.regs.get .rsp, 8⟩] := by rw [hTail_acc]; rfl
      unfold dataBytes; rw [hflt]
      apply filter_stack_addresses_nil
      intro d hd j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · dsimp only at hj; rw [hfc1_rsp, val_sub_40_add16_eq_24, val_sub_24_add]; exact hstackIn (24 + j) (by omega)
      · dsimp only at hj; rw [hrsp8, val_sub_40_add_8_eq_32, val_sub_32_add_j]; exact hstackIn (16 + j) (by omega)
      · dsimp only at hj; rw [hrsp12_eq, val_add_j_sub_48]; exact hstackIn (48 + j) (by omega)
    have hreads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          [e.cpu.regs.get .rdi + 48#64]
         else
          [e.cpu.regs.get .rdi + 48#64, e.cpu.regs.get .rdi + 48#64]).filter
          (fun p => !decide (stack e p) && !decide (code e p)) := by
      rw [hobs, dataBytes_append, dataBytes_append, hPre_dataR, hC1_dataR, hTail_dataR]
      simp [heth1]
    have hTail_dataW : dataBytes e true obsTail =
        ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) := by
      unfold dataBytes; rw [hTail_acc]
      simp [DataAccess.addresses, hrsi9_eq, hRsi0]
    have hwrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) := by
      rw [hobs, dataBytes_append, dataBytes_append, hPre_dataW, hC1_dataW, hTail_dataW]
      simp
    have hcalls : calls e (observe e.cpu (trace.map Prod.snd)) =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          ["lantern_has_eth1_withdrawal_credential"]
         else
          ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential"]) := by
      rw [hobs, calls_append, calls_append, hC1_calls]
      have hTail_nc : calls e obsTail = [] := calls_eq_nil_of_no_call e obsTail fun x hx => by
        simp only [obsTail, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hPre_calls, hTail_nc, heth1]
      simp
    have hstack : stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 56 := by
      rw [hobs]
      apply stackUse_le_of_all
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (hxPre | hxC1) | hxTail
      · exact hPre_obs_rsp x hxPre
      · exact hC1_obs_rsp x hxC1
      · simp only [obsTail, List.mem_cons, List.not_mem_nil, or_false] at hxTail
        rcases hxTail with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hfc1_rsp]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le
          omega
        · rw [hrsp6]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le
          omega
        · rw [hregs7, hrsp6]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le
          omega
        · rw [hrsp8]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le
          omega
        · rw [hrsp9]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le
          omega
        · rw [hregs10, hrsp9]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le
          omega
        · rw [hrsp11]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le
          omega
        · rw [hrsp12_eq]; have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := val_rsp_diff_8 _ hrsp0_le
          omega
    exact ⟨f, trace, hrun, hcl, hlen, hHold, hUnch, hOk, hRet, hreads, hwrites, hcalls, hstack⟩
  · -- Branch 2: eth1 = false (27 steps)
    have heth1_false : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = false :=
      Bool.eq_false_iff.mpr heth1
    have hzf7_true : s7.flags.zf = true := by rw [hzf7, hrax6_val, heth1_false]; simp
    have hPc8 : s8.rip = e.base + BitVec.ofNat 64 33 := by
      rw [hrip8, hzf7_true]; simp only [↓reduceIte]
      rw [hPc7, BitVec.add_assoc, ← BitVec.ofNat_add]
    -- Step 8: i33 (mov (%rsp), %rdi) at 33
    have hf8 : e.fetch s8 = some i33 :=
      hCallerFetch s8 33 i33 hCallerLoaded8 hPc8 rfl (by decide)
    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step i33 s8 := ⟨_, rfl⟩
    obtain ⟨hlive9, hmem9, hrip9, hdf9, hrdi9, hother9⟩ := step_mov_load_rsp0 s8 hlive8
    change s9 = X86.step i33 s8 at hs9_eq
    rw [← hs9_eq] at hlive9 hmem9 hrip9 hdf9 hrdi9 hother9
    have hPc9 : s9.rip = e.base + BitVec.ofNat 64 37 := by
      rw [hrip9, hPc8, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrdi9_eq : s9.regs.get .rdi = addr a.validator := by
      rw [hrdi9, hmem8_fc1, hrsp8, hfc1_read_slot8]
    have hrsp9 : s9.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hother9 .rsp (by decide), hrsp8]
    have hCallerLoaded9 : bytesLoaded (linkedBytes disp1 disp2) e.base s9.mem := by
      rw [hmem9]; exact hCallerLoaded8
    -- Step 9: i37 (mov 8(%rsp), %rsi) at 37
    have hf9 : e.fetch s9 = some i37 :=
      hCallerFetch s9 37 i37 hCallerLoaded9 hPc9 rfl (by decide)
    obtain ⟨s10, hs10_eq⟩ : ∃ s10 : Cpu, s10 = X86.step i37 s9 := ⟨_, rfl⟩
    obtain ⟨hlive10, hmem10, hrip10, hdf10, hrsi10, hother10⟩ := step_mov_load_rsp s9 .rsi 8#64 5 hlive9
    change s10 = X86.step i37 s9 at hs10_eq
    rw [← hs10_eq] at hlive10 hmem10 hrip10 hdf10 hrsi10 hother10
    have hPc10 : s10.rip = e.base + BitVec.ofNat 64 42 := by
      rw [hrip10, hPc9, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrsi10_eq : s10.regs.get .rsi = addr a.out := by
      rw [hrsi10, hmem9, hmem8_fc1, hrsp9]
      have ha : e.cpu.regs.get .rsp - 40#64 + 8#64 = e.cpu.regs.get .rsp - 32#64 := val_sub_40_add_8_eq_32 _
      rw [ha, hfc1_read_slot16]
    have hrdi10 : s10.regs.get .rdi = addr a.validator := by
      rw [hother10 .rdi (by decide), hrdi9_eq]
    have hrsp10 : s10.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hother10 .rsp (by decide), hrsp9]
    have hCallerLoaded10 : bytesLoaded (linkedBytes disp1 disp2) e.base s10.mem := by
      rw [hmem10]; exact hCallerLoaded9
    -- Step 10: i42 disp2 (call disp2) at 42
    have hf10 : e.fetch s10 = some (i42 disp2) :=
      hCallerFetch s10 42 (i42 disp2) hCallerLoaded10 hPc10 rfl (by simp)
    have hC2Loaded0_canon : canonical c2Base = true := by
      rcases hVar with h0 | h1
      · have hl := hadm.loaded; rw [h0.2.2.2.2.2.2] at hl
        have hc := bytesLoaded_canonical_at hl.2.2.1 0 (by rw [c2Bytes0_size]; omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hc; exact hc
      · have hl := hadm.loaded; rw [h1.2.2.2.2.2.2] at hl
        have hc := bytesLoaded_canonical_at hl.2.2.1 0 (by rw [c2LinkedBytes1_size]; omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hc; exact hc
    have hcanonC2 : canonical (s10.rip + 5#64 + disp2) = true := by
      have ht : s10.rip + 5#64 + disp2 = c2Base := by
        rw [hPc10]; exact val_add_42_5_sub _ _
      rw [ht]; exact hC2Loaded0_canon
    obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Cpu, s11 = X86.step (i42 disp2) s10 := ⟨_, rfl⟩
    obtain ⟨hlive11, hmem11, hrip11, hdf11, hrsp11, hother11⟩ := step_call_rel s10 disp2 hlive10 hcanonC2
    change s11 = X86.step (i42 disp2) s10 at hs11_eq
    rw [← hs11_eq] at hlive11 hmem11 hrip11 hdf11 hrsp11 hother11
    have hPc11 : s11.rip = c2Base := by
      rw [hrip11, hPc10]; exact val_add_42_5_sub _ _
    have hrsp11_eq : s11.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := by
      rw [hrsp11, hrsp10]; exact val_sub_40_8 _
    have hrdi11 : s11.regs.get .rdi = addr a.validator := by
      rw [hother11 .rdi (by decide), hrdi10]
    have hrsi11 : s11.regs.get .rsi = addr a.out := by
      rw [hother11 .rsi (by decide), hrsi10_eq]
    have hmem11' : s11.mem = fc1.mem.writeN (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 0) (e.base + 47#64) 8 := by
      rw [hmem11, hrsp10, hPc10, hmem10, hmem9, hmem8_fc1]
      have ha1 : e.cpu.regs.get .rsp - 40#64 - 8#64 = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 0 := val_sub_40_8_add0 _
      have ha2 : e.base + BitVec.ofNat 64 42 + 5#64 = e.base + 47#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha1, ha2]
    have hs11_mem_noStack : ∀ p, ¬stack e p → s11.mem.read p = m p := by
      intro p hnst
      rw [hmem11', writeN_read_outside _ _ _ _ 8 (fun j hj heq => hnst (by rw [heq, BitVec.add_zero]; exact hstackIn j (by omega)))]
      exact hfc1_mem_noStack p hnst
    have hs11_mem_preserve : ∀ (bs : ByteArray) (b : Val),
        (∀ k : Fin bs.size, ¬stack e (b + BitVec.ofNat 64 k.val)) →
        bytesLoaded bs b e.cpu.mem → bytesLoaded bs b s11.mem := by
      intro bs b hnst hb
      have hfc := hfc1_preserve_loaded bs b hnst hb
      refine ⟨hfc.1, fun k => ⟨(hfc.2 k).1, ?_⟩⟩
      rw [hmem11', writeN_read_outside _ _ _ _ 8 (fun j hj heq => hnst k (by rw [heq, BitVec.add_zero]; exact hstackIn j (by omega)))]
      exact (hfc.2 k).2
    have hs11_read_ret : s11.mem.readSize .q (e.cpu.regs.get .rsp) =
        e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [← hfc1_read_ret, hmem11']
      apply readSize_q_eq_of_bytes
      intro j hj
      rw [writeN_read_outside _ _ _ _ 8 (fun k hk heq => by
        have h1 : e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
            e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (48 + j) := val_add_j_sub_48 _ _
        have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
        rw [h1, h0, BitVec.add_zero] at heq
        have h2 := congrArg BitVec.toNat ((BitVec.add_right_inj (e.cpu.regs.get .rsp - 48#64)).mp heq)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at h2
        omega)]
    have hcanonC2Ret : canonical (s11.mem.readSize .q (s11.regs.get .rsp)) = true := by
      have hret_eq : s11.mem.readSize .q (s11.regs.get .rsp) = e.base + 47#64 := by
        rw [hrsp11_eq, hmem11', BitVec.add_zero]
        exact readSize_q_writeN_self _ _ _ (val_sub_48_fits _ hrsp0_ge)
      rw [hret_eq]
      have h47 : e.base + 47#64 = e.base + BitVec.ofNat 64 47 := rfl
      rw [h47]
      exact bytesLoaded_canonical_at hCallerLoaded0 47 (by rw [linkedBytes_size]; omega)
    -- Setup callee 2: lantern_has_compounding_withdrawal_credential
    let c2Args : HasCompoundingWithdrawalCredential.Args := ⟨a.validator, a.out⟩
    rcases hVar with ⟨hc3_rel, hC2Auth0, hDisj02, hDisj12, hDisj23, hFetch0, hLoad0⟩ |
      ⟨hd3, hC2Auth1, hDisj02, hDisj12, hDisj23, hFetch1, hLoad1⟩
    · -- Subcase 2a: 6-byte bytes0 for compounding
      have hLoaded0 := hadm.loaded; rw [hLoad0] at hLoaded0
      have hstack_no_c2 : ∀ p, stack e p → ¬((p - c2Base).toNat < c2Bytes0.size) :=
        fun p hp hc => (hC2Auth0 p hc).2.2 (hadm.stackPerm p hp).2
      have hC2Loaded11 : bytesLoaded c2Bytes0 c2Base s11.mem :=
        hs11_mem_preserve c2Bytes0 c2Base (fun k hst => hstack_no_c2 _ hst (by
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            mod_lt_of_size c2Bytes0_size (by decide) k]; exact k.isLt)) hLoaded0.2.2.1
      have hC3Loaded11 : bytesLoaded c3Bytes c3Base s11.mem :=
        hs11_mem_preserve c3Bytes c3Base (fun k hst => hstack_no_c3 _ hst (by
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            mod_lt_of_size c3Bytes_size (by decide) k]; exact k.isLt)) hLoaded0.2.2.2
      let eC2 : Contract.Env :=
        { base := c2Base
          textSize := c2Bytes0.size
          fetch := c2CombinedFetch c2Bytes0 c2InstrAt0 c2Base c3Base
          loaded := fun mem => bytesLoaded c2Bytes0 c2Base mem ∧ bytesLoaded c3Bytes c3Base mem
          valid := True
          calleeName := e.calleeName
          cpu := s11
          authority := e.authority
          bound := 8
          entryOffset := 0 }
      have hc2Ent : HasCompoundingWithdrawalCredential.spec.entry s11.mem.read c2Args := hentry
      have hc2Stack_sub : ∀ p, stack eC2 p → stack e p := by
        intro p hp
        unfold stack stackLow at hp ⊢
        dsimp only [eC2] at hp
        rw [hrsp11_eq] at hp; rw [hb56] at ⊢
        have hlow : e.cpu.regs.get .rsp - 48#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 48#64 := val_sub_48_add8_sub8 _
        rw [hlow] at hp
        have heq : p - (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 56) = p - (e.cpu.regs.get .rsp - 48#64) := val_sub_diff_56 _ _
        rw [heq]; omega
      have hc2Adm : Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.machine.admissible
          eC2 s11.mem.read c2Args := by
        refine ⟨⟨rfl, rfl, c3Base, hC3Auth, hDisj23, Or.inl ⟨rfl, hc3_rel, rfl, rfl⟩⟩, ?_, rfl⟩
        refine
          { valid := trivial
            loaded := ⟨hC2Loaded11, hC3Loaded11⟩
            live := hlive11
            pc := by simpa [eC2] using hPc11
            memory := fun _ => rfl
            argCount := by simp [HasCompoundingWithdrawalCredential.argsList]
            argFit := by
              intro x hx
              simp only [c2Args, HasCompoundingWithdrawalCredential.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · have := hentry.2.1; unfold Fits at this; omega
              · have := hentry.2.2.2.1; unfold Fits at this; omega
            argValues := by
              intro i hi
              match i with
              | 0 => simpa [eC2, c2Args, HasCompoundingWithdrawalCredential.argsList, sysvArgRegs] using hrdi11
              | 1 => simpa [eC2, c2Args, HasCompoundingWithdrawalCredential.argsList, sysvArgRegs] using hrsi11
              | _ + 2 => change _ < 2 at hi; omega
            direction := by rw [hdf11, hdf10, hdf9, hdf8_eq]
            aligned := by
              rw [hrsp11_eq]; exact val_sub_48_aligned _ hrsp0_ge hadm.aligned
            stackFits := by
              rw [hrsp11_eq]; exact val_sub_48_stackFits _ hrsp0_ge hrsp0_le
            returnCanonical := hcanonC2Ret
            stackApart := fun p hp => by
              have hp' := hc2Stack_sub p hp
              exact ⟨hstack_no_c2 p hp', hstack_no_read p hp', hstack_no_write p hp'⟩
            dataApart := fun p hp hc => (hC2Auth0 p hc).2.2 (hadm.writePerm p hp).2
            codePerm := fun p hc => ⟨(hC2Auth0 p hc).1, (hC2Auth0 p hc).2.1⟩
            stackPerm := fun p hp => hadm.stackPerm p (hc2Stack_sub p hp)
            readPerm := fun p hp => hadm.readPerm p hp
            writePerm := fun p hp => hadm.writePerm p hp }
      obtain ⟨⟨fc2, runC2, trC2, hrunC2, hclC2, rfl⟩, hForallC2⟩ :=
        Lantern.X86_64.lantern_has_compounding_withdrawal_credential.equal eC2 s11.mem.read c2Args hc2Ent hc2Adm
      obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 (project eC2 fc2 trC2) ⟨trC2, hrunC2, hclC2, rfl⟩
      have hdisjOut3 : ∀ k < 14, ¬Within a.out 8 (c3Base + BitVec.ofNat 64 k) := by
        intro k hk hw
        exact (hC3Auth (c3Base + BitVec.ofNat 64 k) (by
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]; exact hk)).2.2 (hadm.writePerm _ hw).2
      have hdisjStack2 : ∀ j < 8, ¬Within a.out 8 (s11.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj hw
        rw [hrsp11_eq] at hw
        have hst : stack e (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) := hstackIn j (by omega)
        exact hstack_no_write _ hst hw
      obtain ⟨hfc2_live, hlenC2, hreadsC2, hwritesC2, hnocallC2, hrspC2⟩ :=
        compounding_trace_info rfl rfl rfl (fun _ _ hi => c2InstrAt0_lt hi)
          (by rw [hc3_rel]; exact val_c2_rel _) hDisj23 hC2Loaded11 hC3Loaded11 hlive11 hPc11
          hrsi11 hentry.2.2.2.1 hdisjOut3 hdisjStack2 hcanonC2Ret hrunC2 hclC2
      have hAgree2 : ∀ s ins, c2CombinedFetch c2Bytes0 c2InstrAt0 c2Base c3Base s = some ins →
          e.fetch s = some ins := by
        intro s ins hs; rw [hFetch0]
        exact fetchAt_callee2_agree0 e.base c1Base c2Base c3Base disp1 disp2 (fun p hp => hDisj02 p (by change (p - e.base).toNat < e.textSize; rw [hText]; exact hp)) (fun p hp => hDisj03 p (by change (p - e.base).toNat < e.textSize; rw [hText]; exact hp)) hDisj12 hDisj13 s ins hs
      have hfc2_rip : fc2.rip = e.base + 47#64 := by
        have h1 := hRetC2.1
        have hr : s11.mem.readSize .q (s11.regs.get .rsp) = e.base + 47#64 := by
          rw [hrsp11_eq, hmem11', BitVec.add_zero]
          exact readSize_q_writeN_self _ _ _ (val_sub_48_fits _ hrsp0_ge)
        rw [h1, hr]
      have hfc2_rsp : fc2.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
        have h1 := hRetC2.2.1
        change fc2.regs.get .rsp = s11.regs.get .rsp + 8 at h1
        rw [h1, hrsp11_eq]; exact val_sub_48_add_8_eq_40 _
      have hfc2_saved : ∀ g ∈ sysvCalleeSaved, fc2.regs.get g = e.cpu.regs.get g := by
        intro g hg
        have hg_ne_rsp : g ≠ .rsp := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hg_ne_rdi : g ≠ .rdi := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hg_ne_rsi : g ≠ .rsi := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h1 := hRetC2.2.2.1 g hg
        change fc2.regs.get g = s11.regs.get g at h1
        rw [h1, hother11 g hg_ne_rsp, hother10 g hg_ne_rsi, hother9 g hg_ne_rdi, hsaved8 g hg]
      have hfc2_df : fc2.flags.df = false := hRetC2.2.2.2
      have hfc2_mem_outside : ∀ p, ¬spec.writable m a p → ¬stack eC2 p → fc2.mem.read p = s11.mem.read p :=
        fun p hnw hnst => hGC2.unchanged p hnw (fun h => h) hnst
      have hCallerLoaded_fc2 : bytesLoaded (linkedBytes disp1 disp2) e.base fc2.mem := by
        have h11 := hs11_mem_preserve (linkedBytes disp1 disp2) e.base (fun k hst =>
          hstack_no_code _ hst (by
            change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
            rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
              mod_lt_of_size (linkedBytes_size disp1 disp2) (by decide) k, hText]
            simpa [bytes0_size, linkedBytes_size] using k.isLt)) hCallerLoaded0
        refine ⟨h11.1, fun k => ⟨(h11.2 k).1, ?_⟩⟩
        have hcode : code e (e.base + BitVec.ofNat 64 k.val) := by
          change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            mod_lt_of_size (linkedBytes_size disp1 disp2) (by decide) k, hText]
          simpa [bytes0_size, linkedBytes_size] using k.isLt
        rw [hfc2_mem_outside _ (fun hw => hadm.dataApart _ hw hcode)
          (fun hst => hstack_no_code _ (hc2Stack_sub _ hst) hcode)]
        exact (h11.2 k).2
      have hfc2_read_ret : fc2.mem.readSize .q (e.cpu.regs.get .rsp) =
          e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [← hs11_read_ret]
        apply readSize_q_eq_of_bytes
        intro j hj
        have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          have ha : e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
              e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (48 + j) := val_add_j_sub_48 _ _
          rw [ha]; exact hstackIn (48 + j) (by omega)
        have hnst2 : ¬stack eC2 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          intro hst2
          unfold stack stackLow at hst2; dsimp only [eC2] at hst2; rw [hrsp11_eq] at hst2
          have hlow : e.cpu.regs.get .rsp - 48#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 48#64 := val_sub_48_add8_sub8 _
          rw [hlow] at hst2
          have hdiff : e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 48#64) =
              BitVec.ofNat 64 (48 + j) := val_add_j_sub_sub_48 _ _
          rw [hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hst2
          omega
        exact hfc2_mem_outside _ (hstack_no_write _ hst) hnst2
      -- Step 11: i47 (add $40, %rsp) at 47
      have hFetch47 : e.fetch fc2 = some i47 :=
        hCallerFetch fc2 47 i47 hCallerLoaded_fc2 hfc2_rip rfl (by decide)
      obtain ⟨s12, hs12_eq⟩ : ∃ s12 : Cpu, s12 = X86.step i47 fc2 := ⟨_, rfl⟩
      obtain ⟨hlive12, hmem12, hrip12, hdf12, hrsp12, hother12⟩ := step_add_rsp fc2 i47 (Or.inl rfl) hfc2_live
      rw [← hs12_eq] at hlive12 hmem12 hrip12 hdf12 hrsp12 hother12
      have hPc12 : s12.rip = e.base + BitVec.ofNat 64 51 := by
        rw [hrip12, hfc2_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hrsp12_eq : s12.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hrsp12, hfc2_rsp]; exact val_sub_40_add_40 _
      have hCallerLoaded12 : bytesLoaded (linkedBytes disp1 disp2) e.base s12.mem := by
        rw [hmem12]; exact hCallerLoaded_fc2
      -- Step 12: i51 (ret) at 51
      have hFetch51 : e.fetch s12 = some i51 :=
        hCallerFetch s12 51 i51 hCallerLoaded12 hPc12 rfl (by decide)
      have hret12_eq : s12.mem.readSize .q (s12.regs.get .rsp) =
          e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hmem12, hrsp12_eq, hfc2_read_ret]
      have hcanon12 : canonical (s12.mem.readSize .q (s12.regs.get .rsp)) = true := by
        rw [hret12_eq]; exact hadm.returnCanonical
      obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i51 s12 := ⟨_, rfl⟩
      obtain ⟨hliveF, hmemF, hripF, hrspF, hotherF, hdfF⟩ := step_ret s12 i51 (Or.inl rfl) hlive12 hcanon12
      rw [← hf_eq] at hliveF hmemF hripF hrspF hotherF hdfF
      -- Assemble Run & trace
      let obsMid : List (Cpu × Instr) := [((fc1 : Cpu), i23), (s6, i28), (s7, i31), (s8, i33), (s9, i37), (s10, i42 disp2)]
      let trMid : List (Val × Instr) :=
        [(fc1.rip, i23), (s6.rip, i28), (s7.rip, i31), (s8.rip, i33), (s9.rip, i37), (s10.rip, i42 disp2)]
      let trEnd : List (Val × Instr) := [(fc2.rip, i47), (s12.rip, i51)]
      let trace : List (Val × Instr) :=
        (e.cpu.rip, i0) :: (s1.rip, i4) :: (s2.rip, i8) :: (s3.rip, i13) :: (s4.rip, i18 disp1) ::
          (trC1 ++ ((fc1.rip, i23) :: (s6.rip, i28) :: (s7.rip, i31) :: (s8.rip, i33) ::
            (s9.rip, i37) :: (s10.rip, i42 disp2) :: (trC2 ++ trEnd)))
      have hrunC2_lifted : Run e.fetch s11 trC2 fc2 := run_mono hAgree2 hrunC2
      have hfoldC2 : (trC2.map Prod.snd).foldl (fun st i => X86.step i st) s11 = fc2 :=
        run_foldl_eq hrunC2
      have hrunEnd : Run e.fetch fc2 trEnd f :=
        .step hfc2_live hFetch47 (hs12_eq ▸ .step hlive12 hFetch51 (hf_eq ▸ .nil f))
      have hrunC2_app : Run e.fetch s11 (trC2 ++ trEnd) f := Run.append hrunC2_lifted hrunEnd
      have hrunMid : Run e.fetch fc1 ((fc1.rip, i23) :: (s6.rip, i28) :: (s7.rip, i31) ::
          (s8.rip, i33) :: (s9.rip, i37) :: (s10.rip, i42 disp2) :: (trC2 ++ trEnd)) f :=
        .step hfc1_live hf5 (hs6_eq ▸ .step hlive6 hf6 (hs7_eq ▸ .step hlive7 hf7
          (hs8_eq ▸ .step hlive8 hf8 (hs9_eq ▸ .step hlive9 hf9 (hs10_eq ▸ .step hlive10 hf10
            (hs11_eq ▸ hrunC2_app))))))
      have hrun : Run e.fetch e.cpu trace f :=
        .step hadm.live hf0 (hs1_eq ▸ .step hlive1 hf1 (hs2_eq ▸ .step hlive2 hf2
          (hs3_eq ▸ .step hlive3 hf3 (hs4_eq ▸ .step hlive4 hf4 (hs5_eq ▸ Run.append hrunC1_lifted hrunMid)))))
      have hclMid : closes 0 ((fc1.rip, i23) :: (s6.rip, i28) :: (s7.rip, i31) ::
          (s8.rip, i33) :: (s9.rip, i37) :: (s10.rip, i42 disp2) :: (trC2 ++ trEnd)) = true := by
        rw [closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl]
        exact closes_call_append rfl rfl hclC2 (by rfl)
      have hcl : closes 0 trace = true := by
        dsimp only [trace]
        rw [closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl]
        exact closes_call_append rfl rfl hclC1 hclMid
      have hlen : trace.length = (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 19 else 27) := by
        simp [trace, trEnd, hlenC1, hlenC2, heth1_false]
      have hs11_read_val48 : s11.mem.read (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
        apply hs11_mem_noStack
        intro hst
        exact hstack_no_read _ hst (by
          show Within a.validator 128 (addr (a.validator + 48))
          unfold Within
          have hv := hentry.2.1; unfold Fits at hv
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega)
      have hcomp_eq : HasCompoundingWithdrawalCredential.hasCompoundingBool s11.mem.read c2Args =
          hasExecutionBool m a := by
        rw [hasExecutionBool_eq_or, heth1_false, Bool.false_or,
          HasCompoundingWithdrawalCredential.hasCompoundingBool_eq,
          HasCompoundingWithdrawalCredential.hasCompoundingBool_eq]
        simp [c2Args, hs11_read_val48]
      have hHold : HoldsU64 f.mem.read a.out (if hasExecutionBool m a then 1 else 0) := by
        rw [← hcomp_eq, hmemF, hmem12]
        exact hGC2.result.2
      have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p := by
        intro p hnw hnst
        rw [hmemF, hmem12, hfc2_mem_outside p hnw (fun hs => hnst (hc2Stack_sub p hs))]
        exact hs11_mem_noStack p hnst
      have hOk : (f.regs.get .rax).toNat = Status.OK := by
        rw [hotherF .rax (by decide), hother12 .rax (by decide)]
        simpa [project] using hGC2.result.1
      have hRet : Returned e f := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hripF, hret12_eq]
        · rw [hrspF, hrsp12_eq]; rfl
        · intro g hg
          have hne : g ≠ .rsp := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hotherF g hne, hother12 g hne, hfc2_saved g hg]
        · rw [hdfF, hdf12, hfc2_df]
      let obsEnd : List (Cpu × Instr) := [((fc2 : Cpu), i47), (s12, i51)]
      have hobs : observe e.cpu (trace.map Prod.snd) =
          obsPre ++ observe s5 (trC1.map Prod.snd) ++ obsMid ++ observe s11 (trC2.map Prod.snd) ++ obsEnd := by
        have hpre_obs : observe e.cpu [i0, i4, i8, i13, i18 disp1] = obsPre := by
          dsimp only [obsPre]; simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
        have hpre_fold : [i0, i4, i8, i13, i18 disp1].foldl (fun s ins => X86.step ins s) e.cpu = s5 := by
          dsimp only [List.foldl_cons, List.foldl_nil]
          rw [← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq]
        have hmid_obs : observe (fc1 : Cpu) [i23, i28, i31, i33, i37, i42 disp2] = obsMid := by
          dsimp only [obsMid]; simp only [observe, hs6_eq, hs7_eq, hs8_eq, hs9_eq, hs10_eq]
        let fc1_cpu : Cpu := fc1
        have hmid_fold : [i23, i28, i31, i33, i37, i42 disp2].foldl (fun s ins => X86.step ins s) fc1_cpu = s11 := by
          change ([ (fc1.rip, i23), (s6.rip, i28), (s7.rip, i31), (s8.rip, i33), (s9.rip, i37), (s10.rip, i42 disp2) ].map Prod.snd).foldl (fun s ins => X86.step ins s) fc1_cpu = s11
          exact run_foldl_eq (.step hfc1_live hf5 (hs6_eq ▸ .step hlive6 hf6 (hs7_eq ▸ .step hlive7 hf7
            (hs8_eq ▸ .step hlive8 hf8 (hs9_eq ▸ .step hlive9 hf9 (hs10_eq ▸ .step hlive10 hf10 (hs11_eq ▸ .nil s11)))))))
        have hend_obs : observe (fc2 : Cpu) [i47, i51] = obsEnd := by
          dsimp only [obsEnd]; simp only [observe, hs12_eq]
        dsimp only [trace, trEnd]
        simp only [List.map_cons, List.map_append, List.map_nil]
        change observe e.cpu ([i0, i4, i8, i13, i18 disp1] ++ (trC1.map Prod.snd ++ ([i23, i28, i31, i33, i37, i42 disp2] ++ (trC2.map Prod.snd ++ [i47, i51])))) = _
        rw [observe_append, observe_append, observe_append, observe_append, hpre_obs, hpre_fold, hfoldC1, hmid_obs, hmid_fold, hfoldC2, hend_obs]
        simp only [List.append_assoc]
      have hMid_acc : accessList obsMid =
          [⟨false, fc1.regs.get .rsp + 16#64, 8⟩, ⟨false, s8.regs.get .rsp, 8⟩,
           ⟨false, s9.regs.get .rsp + 8#64, 8⟩, ⟨true, s10.regs.get .rsp - 8#64, 8⟩] := by
        change accessList [((fc1 : Cpu), i23), (s6, i28), (s7, i31), (s8, i33), (s9, i37), (s10, i42 disp2)] = _
        simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
      have hMid_dataR : dataBytes e false obsMid = [] := by
        have hflt : (accessList obsMid).filter (fun x => x.write == false) =
            [⟨false, fc1.regs.get .rsp + 16#64, 8⟩, ⟨false, s8.regs.get .rsp, 8⟩,
             ⟨false, s9.regs.get .rsp + 8#64, 8⟩] := by rw [hMid_acc]; rfl
        unfold dataBytes; rw [hflt]
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · dsimp only at hj; rw [hfc1_rsp, val_sub_40_add16_eq_24, val_sub_24_add]; exact hstackIn (24 + j) (by omega)
        · dsimp only at hj; rw [hrsp8, val_sub_40_add_j]; exact hstackIn (8 + j) (by omega)
        · dsimp only at hj; rw [hrsp9, val_sub_40_add_8_eq_32, val_sub_32_add_j]; exact hstackIn (16 + j) (by omega)
      have hEnd_acc : accessList obsEnd = [⟨false, s12.regs.get .rsp, 8⟩] := by
        change accessList [((fc2 : Cpu), i47), (s12, i51)] = _
        simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
      have hEnd_dataR : dataBytes e false obsEnd = [] := by
        have hflt : (accessList obsEnd).filter (fun x => x.write == false) =
            [⟨false, s12.regs.get .rsp, 8⟩] := by rw [hEnd_acc]; rfl
        unfold dataBytes; rw [hflt]
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_singleton] at hd
        subst hd; dsimp only at hj
        rw [hrsp12_eq, val_add_j_sub_48]; exact hstackIn (48 + j) (by omega)
      have hC2_dataR : dataBytes e false (observe s11 (trC2.map Prod.snd)) =
          [e.cpu.regs.get .rdi + 48#64].filter (fun p => !decide (stack e p) && !decide (code e p)) := by
        unfold dataBytes
        rw [hreadsC2]
        have hrdi11' : s11.regs.get .rdi = e.cpu.regs.get .rdi := by rw [hrdi11, hRdi0]
        have hrsp11_in : ∀ j < 8, stack e (s11.regs.get .rsp + BitVec.ofNat 64 j) := by
          intro j hj; rw [hrsp11_eq]; exact hstackIn j (by omega)
        have hret_empty : (((⟨false, s11.regs.get .rsp, 8⟩ : DataAccess).addresses).filter
            fun p => !decide (stack e p) && !decide (code e p)) = [] := by
          simpa using filter_stack_addresses_nil e [⟨false, s11.regs.get .rsp, 8⟩] (fun d hd j hj => by
            simp only [List.mem_singleton] at hd; subst hd; exact hrsp11_in j hj)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
          hret_empty, List.append_nil]
        simp [DataAccess.addresses, hrdi11']
      have hreads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
          (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
            [e.cpu.regs.get .rdi + 48#64]
           else
            [e.cpu.regs.get .rdi + 48#64, e.cpu.regs.get .rdi + 48#64]).filter
            (fun p => !decide (stack e p) && !decide (code e p)) := by
        rw [hobs, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hPre_dataR, hC1_dataR, hMid_dataR, hC2_dataR, hEnd_dataR, heth1_false]
        simp [← List.filter_append]
      have hMid_dataW : dataBytes e true obsMid = [] := by
        have hflt : (accessList obsMid).filter (fun x => x.write == true) =
            [⟨true, s10.regs.get .rsp - 8#64, 8⟩] := by rw [hMid_acc]; rfl
        unfold dataBytes; rw [hflt]
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_singleton] at hd
        subst hd; dsimp only at hj
        rw [hrsp10, val_sub_40_sub8_add_j]; exact hstackIn j (by omega)
      have hEnd_dataW : dataBytes e true obsEnd = [] := by
        unfold dataBytes; rw [hEnd_acc]; rfl
      have hC2_dataW : dataBytes e true (observe s11 (trC2.map Prod.snd)) =
          ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
            (fun p => !decide (stack e p) && !decide (code e p)) := by
        unfold dataBytes
        rw [hwritesC2]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
          hrsi11, hRsi0]
      have hwrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
          ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
            (fun p => !decide (stack e p) && !decide (code e p)) := by
        rw [hobs, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hPre_dataW, hC1_dataW, hMid_dataW, hC2_dataW, hEnd_dataW]
        simp
      have hcalls : calls e (observe e.cpu (trace.map Prod.snd)) =
          (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
            ["lantern_has_eth1_withdrawal_credential"]
           else
            ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential"]) := by
        rw [hobs, calls_append, calls_append, calls_append, calls_append, hC1_calls]
        have hMid_calls : calls e obsMid = ["lantern_has_compounding_withdrawal_credential"] := by
          simp only [obsMid, calls, List.filterMap_cons, List.filterMap_nil, callName]
          have ht : s10.rip + BitVec.ofNat 64 5 + disp2 = c2Base := by
            rw [hPc10]; exact val_add_42_5_sub _ _
          change [e.calleeName (s10.rip + BitVec.ofNat 64 5 + disp2)] = _
          rw [ht, hC2Name]
        have hC2_calls : calls e (observe s11 (trC2.map Prod.snd)) = [] :=
          calls_eq_nil_of_no_call e _ hnocallC2
        have hEnd_calls : calls e obsEnd = [] := calls_eq_nil_of_no_call e obsEnd fun x hx => by
          simp only [obsEnd, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> rfl
        rw [hPre_calls, hMid_calls, hC2_calls, hEnd_calls, heth1_false]
        rfl
      have hstack : stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 56 := by
        rw [hobs]
        apply stackUse_le_of_all
        intro x hx
        simp only [List.mem_append] at hx
        rcases hx with (((hxPre | hxC1) | hxMid) | hxC2) | hxEnd
        · exact hPre_obs_rsp x hxPre
        · exact hC1_obs_rsp x hxC1
        · simp only [obsMid, List.mem_cons, List.not_mem_nil, or_false] at hxMid
          rcases hxMid with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hfc1_rsp]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
          · rw [hrsp6]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
          · rw [hregs7, hrsp6]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
          · rw [hrsp8]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
          · rw [hrsp9]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
          · rw [hrsp10]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
        · rw [hrspC2 x hxC2, hrsp11_eq]
          have h56 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 48#64)).toNat = 56 := val_rsp_diff_56 _ hrsp0_ge hrsp0_le; omega
        · simp only [obsEnd, List.mem_cons, List.not_mem_nil, or_false] at hxEnd
          rcases hxEnd with rfl | rfl
          · rw [hfc2_rsp]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
          · rw [hrsp12_eq]; have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := val_rsp_diff_8 _ hrsp0_le; omega
      exact ⟨f, trace, hrun, hcl, hlen, hHold, hUnch, hOk, hRet, hreads, hwrites, hcalls, hstack⟩
    · -- Subcase 2b: 9-byte bytes1 for compounding
      have hLoaded1 := hadm.loaded; rw [hLoad1] at hLoaded1
      have hstack_no_c2 : ∀ p, stack e p → ¬((p - c2Base).toNat < c2Bytes1.size) :=
        fun p hp hc => (hC2Auth1 p hc).2.2 (hadm.stackPerm p hp).2
      let disp3 := c3Base - (c2Base + 9#64)
      have hC2Loaded11 : bytesLoaded (c2LinkedBytes1 disp3) c2Base s11.mem :=
        hs11_mem_preserve (c2LinkedBytes1 disp3) c2Base (fun k hst => hstack_no_c2 _ hst (by
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            mod_lt_of_size (c2LinkedBytes1_size disp3) (by decide) k]
          simpa [c2Bytes1_size, c2LinkedBytes1_size] using k.isLt)) hLoaded1.2.2.1
      have hC3Loaded11 : bytesLoaded c3Bytes c3Base s11.mem :=
        hs11_mem_preserve c3Bytes c3Base (fun k hst => hstack_no_c3 _ hst (by
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            mod_lt_of_size c3Bytes_size (by decide) k]; exact k.isLt)) hLoaded1.2.2.2
      let eC2 : Contract.Env :=
        { base := c2Base
          textSize := c2Bytes1.size
          fetch := c2CombinedFetch (c2LinkedBytes1 disp3) (c2InstrAt1 disp3) c2Base c3Base
          loaded := fun mem => bytesLoaded (c2LinkedBytes1 disp3) c2Base mem ∧ bytesLoaded c3Bytes c3Base mem
          valid := True
          calleeName := e.calleeName
          cpu := s11
          authority := e.authority
          bound := 8
          entryOffset := 0 }
      have hc2Ent : HasCompoundingWithdrawalCredential.spec.entry s11.mem.read c2Args := hentry
      have hc2Stack_sub : ∀ p, stack eC2 p → stack e p := by
        intro p hp
        unfold stack stackLow at hp ⊢
        dsimp only [eC2] at hp
        rw [hrsp11_eq] at hp; rw [hb56] at ⊢
        have hlow : e.cpu.regs.get .rsp - 48#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 48#64 := val_sub_48_add8_sub8 _
        rw [hlow] at hp
        have heq : p - (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 56) = p - (e.cpu.regs.get .rsp - 48#64) := val_sub_diff_56 _ _
        rw [heq]; omega
      have hc2Adm : Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.machine.admissible
          eC2 s11.mem.read c2Args := by
        refine ⟨⟨rfl, rfl, c3Base, hC3Auth, hDisj23, Or.inr ⟨rfl, hd3, rfl, rfl⟩⟩, ?_, rfl⟩
        refine
          { valid := trivial
            loaded := ⟨hC2Loaded11, hC3Loaded11⟩
            live := hlive11
            pc := by simpa [eC2] using hPc11
            memory := fun _ => rfl
            argCount := by simp [HasCompoundingWithdrawalCredential.argsList]
            argFit := by
              intro x hx
              simp only [c2Args, HasCompoundingWithdrawalCredential.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · have := hentry.2.1; unfold Fits at this; omega
              · have := hentry.2.2.2.1; unfold Fits at this; omega
            argValues := by
              intro i hi
              match i with
              | 0 => simpa [eC2, c2Args, HasCompoundingWithdrawalCredential.argsList, sysvArgRegs] using hrdi11
              | 1 => simpa [eC2, c2Args, HasCompoundingWithdrawalCredential.argsList, sysvArgRegs] using hrsi11
              | _ + 2 => change _ < 2 at hi; omega
            direction := by rw [hdf11, hdf10, hdf9, hdf8_eq]
            aligned := by
              rw [hrsp11_eq]; exact val_sub_48_aligned _ hrsp0_ge hadm.aligned
            stackFits := by
              rw [hrsp11_eq]; exact val_sub_48_stackFits _ hrsp0_ge hrsp0_le
            returnCanonical := hcanonC2Ret
            stackApart := fun p hp => by
              have hp' := hc2Stack_sub p hp
              exact ⟨hstack_no_c2 p hp', hstack_no_read p hp', hstack_no_write p hp'⟩
            dataApart := fun p hp hc => (hC2Auth1 p hc).2.2 (hadm.writePerm p hp).2
            codePerm := fun p hc => ⟨(hC2Auth1 p hc).1, (hC2Auth1 p hc).2.1⟩
            stackPerm := fun p hp => hadm.stackPerm p (hc2Stack_sub p hp)
            readPerm := fun p hp => hadm.readPerm p hp
            writePerm := fun p hp => hadm.writePerm p hp }
      obtain ⟨⟨fc2, runC2, trC2, hrunC2, hclC2, rfl⟩, hForallC2⟩ :=
        Lantern.X86_64.lantern_has_compounding_withdrawal_credential.equal eC2 s11.mem.read c2Args hc2Ent hc2Adm
      obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 (project eC2 fc2 trC2) ⟨trC2, hrunC2, hclC2, rfl⟩
      have hdisjOut3 : ∀ k < 14, ¬Within a.out 8 (c3Base + BitVec.ofNat 64 k) := by
        intro k hk hw
        exact (hC3Auth (c3Base + BitVec.ofNat 64 k) (by
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]; exact hk)).2.2 (hadm.writePerm _ hw).2
      have hdisjStack2 : ∀ j < 8, ¬Within a.out 8 (s11.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj hw
        rw [hrsp11_eq] at hw
        have hst : stack e (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) := hstackIn j (by omega)
        exact hstack_no_write _ hst hw
      obtain ⟨hfc2_live, hlenC2, hreadsC2, hwritesC2, hnocallC2, hrspC2⟩ :=
        compounding_trace_info (c2LinkedBytes1_size disp3) rfl rfl (fun _ _ hi => by rw [c2LinkedBytes1_size, ← c2Bytes1_size]; exact c2InstrAt1_lt hi)
          (val_c2_disp3 _ _) (fun p hp => hDisj23 p (by rw [c2Bytes1_size, ← c2LinkedBytes1_size disp3]; exact hp)) hC2Loaded11 hC3Loaded11 hlive11 hPc11
          hrsi11 hentry.2.2.2.1 hdisjOut3 hdisjStack2 hcanonC2Ret hrunC2 hclC2
      have hAgree2 : ∀ s ins, c2CombinedFetch (c2LinkedBytes1 disp3) (c2InstrAt1 disp3) c2Base c3Base s = some ins →
          e.fetch s = some ins := by
        intro s ins hs; rw [hFetch1]
        exact fetchAt_callee2_agree1 e.base c1Base c2Base c3Base disp1 disp2 disp3 (fun p hp => hDisj02 p (by change (p - e.base).toNat < e.textSize; rw [hText]; exact hp)) (fun p hp => hDisj03 p (by change (p - e.base).toNat < e.textSize; rw [hText]; exact hp)) hDisj12 hDisj13 s ins hs
      have hfc2_rip : fc2.rip = e.base + 47#64 := by
        have h1 := hRetC2.1
        have hr : s11.mem.readSize .q (s11.regs.get .rsp) = e.base + 47#64 := by
          rw [hrsp11_eq, hmem11', BitVec.add_zero]
          exact readSize_q_writeN_self _ _ _ (val_sub_48_fits _ hrsp0_ge)
        rw [h1, hr]
      have hfc2_rsp : fc2.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
        have h1 := hRetC2.2.1
        change fc2.regs.get .rsp = s11.regs.get .rsp + 8 at h1
        rw [h1, hrsp11_eq]; exact val_sub_48_add_8_eq_40 _
      have hfc2_saved : ∀ g ∈ sysvCalleeSaved, fc2.regs.get g = e.cpu.regs.get g := by
        intro g hg
        have hg_ne_rsp : g ≠ .rsp := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hg_ne_rdi : g ≠ .rdi := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hg_ne_rsi : g ≠ .rsi := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h1 := hRetC2.2.2.1 g hg
        change fc2.regs.get g = s11.regs.get g at h1
        rw [h1, hother11 g hg_ne_rsp, hother10 g hg_ne_rsi, hother9 g hg_ne_rdi, hsaved8 g hg]
      have hfc2_df : fc2.flags.df = false := hRetC2.2.2.2
      have hfc2_mem_outside : ∀ p, ¬spec.writable m a p → ¬stack eC2 p → fc2.mem.read p = s11.mem.read p :=
        fun p hnw hnst => hGC2.unchanged p hnw (fun h => h) hnst
      have hCallerLoaded_fc2 : bytesLoaded (linkedBytes disp1 disp2) e.base fc2.mem := by
        have h11 := hs11_mem_preserve (linkedBytes disp1 disp2) e.base (fun k hst =>
          hstack_no_code _ hst (by
            change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
            rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
              mod_lt_of_size (linkedBytes_size disp1 disp2) (by decide) k, hText]
            simpa [bytes0_size, linkedBytes_size] using k.isLt)) hCallerLoaded0
        refine ⟨h11.1, fun k => ⟨(h11.2 k).1, ?_⟩⟩
        have hcode : code e (e.base + BitVec.ofNat 64 k.val) := by
          change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            mod_lt_of_size (linkedBytes_size disp1 disp2) (by decide) k, hText]
          simpa [bytes0_size, linkedBytes_size] using k.isLt
        rw [hfc2_mem_outside _ (fun hw => hadm.dataApart _ hw hcode)
          (fun hst => hstack_no_code _ (hc2Stack_sub _ hst) hcode)]
        exact (h11.2 k).2
      have hfc2_read_ret : fc2.mem.readSize .q (e.cpu.regs.get .rsp) =
          e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [← hs11_read_ret]
        apply readSize_q_eq_of_bytes
        intro j hj
        have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          have ha : e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
              e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (48 + j) := val_add_j_sub_48 _ _
          rw [ha]; exact hstackIn (48 + j) (by omega)
        have hnst2 : ¬stack eC2 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          intro hst2
          unfold stack stackLow at hst2; dsimp only [eC2] at hst2; rw [hrsp11_eq] at hst2
          have hlow : e.cpu.regs.get .rsp - 48#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 48#64 := val_sub_48_add8_sub8 _
          rw [hlow] at hst2
          have hdiff : e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 48#64) =
              BitVec.ofNat 64 (48 + j) := val_add_j_sub_sub_48 _ _
          rw [hdiff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hst2
          omega
        exact hfc2_mem_outside _ (hstack_no_write _ hst) hnst2
      -- Step 11: i47 (add $40, %rsp) at 47
      have hFetch47 : e.fetch fc2 = some i47 :=
        hCallerFetch fc2 47 i47 hCallerLoaded_fc2 hfc2_rip rfl (by decide)
      obtain ⟨s12, hs12_eq⟩ : ∃ s12 : Cpu, s12 = X86.step i47 fc2 := ⟨_, rfl⟩
      obtain ⟨hlive12, hmem12, hrip12, hdf12, hrsp12, hother12⟩ := step_add_rsp fc2 i47 (Or.inl rfl) hfc2_live
      rw [← hs12_eq] at hlive12 hmem12 hrip12 hdf12 hrsp12 hother12
      have hPc12 : s12.rip = e.base + BitVec.ofNat 64 51 := by
        rw [hrip12, hfc2_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hrsp12_eq : s12.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hrsp12, hfc2_rsp]; exact val_sub_40_add_40 _
      have hCallerLoaded12 : bytesLoaded (linkedBytes disp1 disp2) e.base s12.mem := by
        rw [hmem12]; exact hCallerLoaded_fc2
      -- Step 12: i51 (ret) at 51
      have hFetch51 : e.fetch s12 = some i51 :=
        hCallerFetch s12 51 i51 hCallerLoaded12 hPc12 rfl (by decide)
      have hret12_eq : s12.mem.readSize .q (s12.regs.get .rsp) =
          e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hmem12, hrsp12_eq, hfc2_read_ret]
      have hcanon12 : canonical (s12.mem.readSize .q (s12.regs.get .rsp)) = true := by
        rw [hret12_eq]; exact hadm.returnCanonical
      obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i51 s12 := ⟨_, rfl⟩
      obtain ⟨hliveF, hmemF, hripF, hrspF, hotherF, hdfF⟩ := step_ret s12 i51 (Or.inl rfl) hlive12 hcanon12
      rw [← hf_eq] at hliveF hmemF hripF hrspF hotherF hdfF
      -- Assemble Run & trace
      let obsMid : List (Cpu × Instr) := [((fc1 : Cpu), i23), (s6, i28), (s7, i31), (s8, i33), (s9, i37), (s10, i42 disp2)]
      let trEnd : List (Val × Instr) := [(fc2.rip, i47), (s12.rip, i51)]
      let trace : List (Val × Instr) :=
        (e.cpu.rip, i0) :: (s1.rip, i4) :: (s2.rip, i8) :: (s3.rip, i13) :: (s4.rip, i18 disp1) ::
          (trC1 ++ ((fc1.rip, i23) :: (s6.rip, i28) :: (s7.rip, i31) :: (s8.rip, i33) ::
            (s9.rip, i37) :: (s10.rip, i42 disp2) :: (trC2 ++ trEnd)))
      have hrunC2_lifted : Run e.fetch s11 trC2 fc2 := run_mono hAgree2 hrunC2
      have hfoldC2 : (trC2.map Prod.snd).foldl (fun st i => X86.step i st) s11 = fc2 :=
        run_foldl_eq hrunC2
      have hrunEnd : Run e.fetch fc2 trEnd f :=
        .step hfc2_live hFetch47 (hs12_eq ▸ .step hlive12 hFetch51 (hf_eq ▸ .nil f))
      have hrunC2_app : Run e.fetch s11 (trC2 ++ trEnd) f := Run.append hrunC2_lifted hrunEnd
      have hrunMid : Run e.fetch fc1 ((fc1.rip, i23) :: (s6.rip, i28) :: (s7.rip, i31) ::
          (s8.rip, i33) :: (s9.rip, i37) :: (s10.rip, i42 disp2) :: (trC2 ++ trEnd)) f :=
        .step hfc1_live hf5 (hs6_eq ▸ .step hlive6 hf6 (hs7_eq ▸ .step hlive7 hf7
          (hs8_eq ▸ .step hlive8 hf8 (hs9_eq ▸ .step hlive9 hf9 (hs10_eq ▸ .step hlive10 hf10
            (hs11_eq ▸ hrunC2_app))))))
      have hrun : Run e.fetch e.cpu trace f :=
        .step hadm.live hf0 (hs1_eq ▸ .step hlive1 hf1 (hs2_eq ▸ .step hlive2 hf2
          (hs3_eq ▸ .step hlive3 hf3 (hs4_eq ▸ .step hlive4 hf4 (hs5_eq ▸ Run.append hrunC1_lifted hrunMid)))))
      have hclMid : closes 0 ((fc1.rip, i23) :: (s6.rip, i28) :: (s7.rip, i31) ::
          (s8.rip, i33) :: (s9.rip, i37) :: (s10.rip, i42 disp2) :: (trC2 ++ trEnd)) = true := by
        rw [closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl]
        exact closes_call_append rfl rfl hclC2 (by rfl)
      have hcl : closes 0 trace = true := by
        dsimp only [trace]
        rw [closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl]
        exact closes_call_append rfl rfl hclC1 hclMid
      have hlen : trace.length = (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 19 else 27) := by
        simp [trace, trEnd, hlenC1, hlenC2, heth1_false]
      have hs11_read_val48 : s11.mem.read (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
        apply hs11_mem_noStack
        intro hst
        exact hstack_no_read _ hst (by
          show Within a.validator 128 (addr (a.validator + 48))
          unfold Within
          have hv := hentry.2.1; unfold Fits at hv
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega)
      have hcomp_eq : HasCompoundingWithdrawalCredential.hasCompoundingBool s11.mem.read c2Args =
          hasExecutionBool m a := by
        rw [hasExecutionBool_eq_or, heth1_false, Bool.false_or,
          HasCompoundingWithdrawalCredential.hasCompoundingBool_eq,
          HasCompoundingWithdrawalCredential.hasCompoundingBool_eq]
        simp [c2Args, hs11_read_val48]
      have hHold : HoldsU64 f.mem.read a.out (if hasExecutionBool m a then 1 else 0) := by
        rw [← hcomp_eq, hmemF, hmem12]
        exact hGC2.result.2
      have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p := by
        intro p hnw hnst
        rw [hmemF, hmem12, hfc2_mem_outside p hnw (fun hs => hnst (hc2Stack_sub p hs))]
        exact hs11_mem_noStack p hnst
      have hOk : (f.regs.get .rax).toNat = Status.OK := by
        rw [hotherF .rax (by decide), hother12 .rax (by decide)]
        simpa [project] using hGC2.result.1
      have hRet : Returned e f := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hripF, hret12_eq]
        · rw [hrspF, hrsp12_eq]; rfl
        · intro g hg
          have hne : g ≠ .rsp := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hotherF g hne, hother12 g hne, hfc2_saved g hg]
        · rw [hdfF, hdf12, hfc2_df]
      let obsEnd : List (Cpu × Instr) := [((fc2 : Cpu), i47), (s12, i51)]
      have hobs : observe e.cpu (trace.map Prod.snd) =
          obsPre ++ observe s5 (trC1.map Prod.snd) ++ obsMid ++ observe s11 (trC2.map Prod.snd) ++ obsEnd := by
        have hpre_obs : observe e.cpu [i0, i4, i8, i13, i18 disp1] = obsPre := by
          dsimp only [obsPre]; simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
        have hpre_fold : [i0, i4, i8, i13, i18 disp1].foldl (fun s ins => X86.step ins s) e.cpu = s5 := by
          dsimp only [List.foldl_cons, List.foldl_nil]
          rw [← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq]
        have hmid_obs : observe (fc1 : Cpu) [i23, i28, i31, i33, i37, i42 disp2] = obsMid := by
          dsimp only [obsMid]; simp only [observe, hs6_eq, hs7_eq, hs8_eq, hs9_eq, hs10_eq]
        let fc1_cpu : Cpu := fc1
        have hmid_fold : [i23, i28, i31, i33, i37, i42 disp2].foldl (fun s ins => X86.step ins s) fc1_cpu = s11 := by
          change ([ (fc1.rip, i23), (s6.rip, i28), (s7.rip, i31), (s8.rip, i33), (s9.rip, i37), (s10.rip, i42 disp2) ].map Prod.snd).foldl (fun s ins => X86.step ins s) fc1_cpu = s11
          exact run_foldl_eq (.step hfc1_live hf5 (hs6_eq ▸ .step hlive6 hf6 (hs7_eq ▸ .step hlive7 hf7
            (hs8_eq ▸ .step hlive8 hf8 (hs9_eq ▸ .step hlive9 hf9 (hs10_eq ▸ .step hlive10 hf10 (hs11_eq ▸ .nil s11)))))))
        have hend_obs : observe (fc2 : Cpu) [i47, i51] = obsEnd := by
          dsimp only [obsEnd]; simp only [observe, hs12_eq]
        dsimp only [trace, trEnd]
        simp only [List.map_cons, List.map_append, List.map_nil]
        change observe e.cpu ([i0, i4, i8, i13, i18 disp1] ++ (trC1.map Prod.snd ++ ([i23, i28, i31, i33, i37, i42 disp2] ++ (trC2.map Prod.snd ++ [i47, i51])))) = _
        rw [observe_append, observe_append, observe_append, observe_append, hpre_obs, hpre_fold, hfoldC1, hmid_obs, hmid_fold, hfoldC2, hend_obs]
        simp only [List.append_assoc]
      have hMid_acc : accessList obsMid =
          [⟨false, fc1.regs.get .rsp + 16#64, 8⟩, ⟨false, s8.regs.get .rsp, 8⟩,
           ⟨false, s9.regs.get .rsp + 8#64, 8⟩, ⟨true, s10.regs.get .rsp - 8#64, 8⟩] := by
        change accessList [((fc1 : Cpu), i23), (s6, i28), (s7, i31), (s8, i33), (s9, i37), (s10, i42 disp2)] = _
        simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
      have hMid_dataR : dataBytes e false obsMid = [] := by
        have hflt : (accessList obsMid).filter (fun x => x.write == false) =
            [⟨false, fc1.regs.get .rsp + 16#64, 8⟩, ⟨false, s8.regs.get .rsp, 8⟩,
             ⟨false, s9.regs.get .rsp + 8#64, 8⟩] := by rw [hMid_acc]; rfl
        unfold dataBytes; rw [hflt]
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · dsimp only at hj; rw [hfc1_rsp, val_sub_40_add16_eq_24, val_sub_24_add]; exact hstackIn (24 + j) (by omega)
        · dsimp only at hj; rw [hrsp8, val_sub_40_add_j]; exact hstackIn (8 + j) (by omega)
        · dsimp only at hj; rw [hrsp9, val_sub_40_add_8_eq_32, val_sub_32_add_j]; exact hstackIn (16 + j) (by omega)
      have hEnd_acc : accessList obsEnd = [⟨false, s12.regs.get .rsp, 8⟩] := by
        change accessList [((fc2 : Cpu), i47), (s12, i51)] = _
        simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset]
      have hEnd_dataR : dataBytes e false obsEnd = [] := by
        have hflt : (accessList obsEnd).filter (fun x => x.write == false) =
            [⟨false, s12.regs.get .rsp, 8⟩] := by rw [hEnd_acc]; rfl
        unfold dataBytes; rw [hflt]
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_singleton] at hd
        subst hd; dsimp only at hj
        rw [hrsp12_eq, val_add_j_sub_48]; exact hstackIn (48 + j) (by omega)
      have hC2_dataR : dataBytes e false (observe s11 (trC2.map Prod.snd)) =
          [e.cpu.regs.get .rdi + 48#64].filter (fun p => !decide (stack e p) && !decide (code e p)) := by
        unfold dataBytes
        rw [hreadsC2]
        have hrdi11' : s11.regs.get .rdi = e.cpu.regs.get .rdi := by rw [hrdi11, hRdi0]
        have hrsp11_in : ∀ j < 8, stack e (s11.regs.get .rsp + BitVec.ofNat 64 j) := by
          intro j hj; rw [hrsp11_eq]; exact hstackIn j (by omega)
        have hret_empty : (((⟨false, s11.regs.get .rsp, 8⟩ : DataAccess).addresses).filter
            fun p => !decide (stack e p) && !decide (code e p)) = [] := by
          simpa using filter_stack_addresses_nil e [⟨false, s11.regs.get .rsp, 8⟩] (fun d hd j hj => by
            simp only [List.mem_singleton] at hd; subst hd; exact hrsp11_in j hj)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
          hret_empty, List.append_nil]
        simp [DataAccess.addresses, hrdi11']
      have hreads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
          (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
            [e.cpu.regs.get .rdi + 48#64]
           else
            [e.cpu.regs.get .rdi + 48#64, e.cpu.regs.get .rdi + 48#64]).filter
            (fun p => !decide (stack e p) && !decide (code e p)) := by
        rw [hobs, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hPre_dataR, hC1_dataR, hMid_dataR, hC2_dataR, hEnd_dataR, heth1_false]
        simp [← List.filter_append]
      have hMid_dataW : dataBytes e true obsMid = [] := by
        have hflt : (accessList obsMid).filter (fun x => x.write == true) =
            [⟨true, s10.regs.get .rsp - 8#64, 8⟩] := by rw [hMid_acc]; rfl
        unfold dataBytes; rw [hflt]
        apply filter_stack_addresses_nil
        intro d hd j hj
        simp only [List.mem_singleton] at hd
        subst hd; dsimp only at hj
        rw [hrsp10, val_sub_40_sub8_add_j]; exact hstackIn j (by omega)
      have hEnd_dataW : dataBytes e true obsEnd = [] := by
        unfold dataBytes; rw [hEnd_acc]; rfl
      have hC2_dataW : dataBytes e true (observe s11 (trC2.map Prod.snd)) =
          ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
            (fun p => !decide (stack e p) && !decide (code e p)) := by
        unfold dataBytes
        rw [hwritesC2]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
          hrsi11, hRsi0]
      have hwrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
          ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
            (fun p => !decide (stack e p) && !decide (code e p)) := by
        rw [hobs, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hPre_dataW, hC1_dataW, hMid_dataW, hC2_dataW, hEnd_dataW]
        simp
      have hcalls : calls e (observe e.cpu (trace.map Prod.snd)) =
          (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
            ["lantern_has_eth1_withdrawal_credential"]
           else
            ["lantern_has_eth1_withdrawal_credential", "lantern_has_compounding_withdrawal_credential"]) := by
        rw [hobs, calls_append, calls_append, calls_append, calls_append, hC1_calls]
        have hMid_calls : calls e obsMid = ["lantern_has_compounding_withdrawal_credential"] := by
          simp only [obsMid, calls, List.filterMap_cons, List.filterMap_nil, callName]
          have ht : s10.rip + BitVec.ofNat 64 5 + disp2 = c2Base := by
            rw [hPc10]; exact val_add_42_5_sub _ _
          change [e.calleeName (s10.rip + BitVec.ofNat 64 5 + disp2)] = _
          rw [ht, hC2Name]
        have hC2_calls : calls e (observe s11 (trC2.map Prod.snd)) = [] :=
          calls_eq_nil_of_no_call e _ hnocallC2
        have hEnd_calls : calls e obsEnd = [] := calls_eq_nil_of_no_call e obsEnd fun x hx => by
          simp only [obsEnd, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> rfl
        rw [hPre_calls, hMid_calls, hC2_calls, hEnd_calls, heth1_false]
        rfl
      have hstack : stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 56 := by
        rw [hobs]
        apply stackUse_le_of_all
        intro x hx
        simp only [List.mem_append] at hx
        rcases hx with (((hxPre | hxC1) | hxMid) | hxC2) | hxEnd
        · exact hPre_obs_rsp x hxPre
        · exact hC1_obs_rsp x hxC1
        · simp only [obsMid, List.mem_cons, List.not_mem_nil, or_false] at hxMid
          rcases hxMid with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hfc1_rsp]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
          · rw [hrsp6]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
          · rw [hregs7, hrsp6]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
          · rw [hrsp8]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
          · rw [hrsp9]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
          · rw [hrsp10]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
        · rw [hrspC2 x hxC2, hrsp11_eq]
          have h56 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 48#64)).toNat = 56 := val_rsp_diff_56 _ hrsp0_ge hrsp0_le; omega
        · simp only [obsEnd, List.mem_cons, List.not_mem_nil, or_false] at hxEnd
          rcases hxEnd with rfl | rfl
          · rw [hfc2_rsp]; have h48 : (e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64)).toNat = 48 := val_rsp_diff_48 _ hrsp0_ge hrsp0_le; omega
          · rw [hrsp12_eq]; have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := val_rsp_diff_8 _ hrsp0_le; omega
      exact ⟨f, trace, hrun, hcl, hlen, hHold, hUnch, hOk, hRet, hreads, hwrites, hcalls, hstack⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hentry hadm
  rcases hadm with ⟨hfix, hadm_base, hbound⟩
  obtain ⟨f, trace, hrun, hcloses, hlen, hOut, hUnch, hOk, hret, hreads, hwrites, hcalls, hstack⟩ :=
    eval_fn e m a hfix hadm_base hbound hentry
  refine ⟨⟨f, project e f trace, trace, hrun, hcloses, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨trace', hrun', hcloses', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun' hcloses' hrun hcloses
  refine ⟨?_, hret⟩
  refine
    { result := ⟨hOk, hOut⟩
      writes := ?_
      reads := ?_
      unchanged := fun p hnw _ hnst => hUnch p hnw hnst
      rollback := fun h => absurd hOk h
      noFailedEffects := fun _ => rfl
      calls := ?_
      stack := by simpa [project, hbound, spec] using hstack
      steps := by
        simp only [project, stepBound]
        rw [hlen]
        cases hb : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> simp
      effects := rfl }
  · intro p hp
    simp only [project, hwrites, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
    have hrsi : e.cpu.regs.get .rsi = addr a.out := by
      have h := hadm_base.argValues 1 (by simp [argsList])
      simpa [argsList, sysvArgRegs] using h
    rw [hrsi]
    left
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 k)
    exact within_of_add hentry.2.2.2.1 hk
  · intro p hp
    simp only [project, hreads, List.mem_filter] at hp
    rcases hp with ⟨hp_mem, _⟩
    have hp_eq : p = e.cpu.regs.get .rdi + 48#64 := by
      cases hb : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;>
        simp [hb] at hp_mem
      · rcases hp_mem with rfl | rfl <;> rfl
      · exact hp_mem
    subst hp_eq
    have hrdi : e.cpu.regs.get .rdi = addr a.validator := by
      have h := hadm_base.argValues 0 (by simp [argsList])
      simpa [argsList, sysvArgRegs] using h
    rw [hrdi]
    left
    show Within a.validator 128 (addr a.validator + 48#64)
    simpa [addr_add_nat a.validator 48 (by have hv := hentry.2.1; unfold Fits at hv; omega)] using
      within_of_add hentry.2.1 (by omega : 48 < 128)
  · intro c hc
    simp only [project, hcalls] at hc
    cases hb : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> simp [hb] at hc
    · rcases hc with rfl | rfl <;> simp [spec]
    · subst hc; simp [spec]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub hmemPub hex1 hex2
  change Lantern.Proofs.X86_64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨hfix1, hadm1_base, hbound1⟩
  rcases hadm2 with ⟨hfix2, hadm2_base, hbound2⟩
  obtain ⟨f1', tr1, hrun1, hcl1, hlen1, _, _, _, _, hreads1, hwrites1, hcalls1, _⟩ :=
    eval_fn e₁ m₁ a hfix1 hadm1_base hbound1 he1
  obtain ⟨f2', tr2, hrun2, hcl2, hlen2, _, _, _, _, hreads2, hwrites2, hcalls2, _⟩ :=
    eval_fn e₂ m₂ a hfix2 hadm2_base hbound2 he2
  rcases hex1 with ⟨tr1', hrun1', hcl1', rfl⟩
  rcases hex2 with ⟨tr2', hrun2', hcl2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hrun2 hcl2
  rcases hpub with ⟨hbase, htext, _, hbd, _, hrsp, _, hargs⟩
  have hrdi : e₁.cpu.regs.get .rdi = e₂.cpu.regs.get .rdi := hargs .rdi (by simp [sysvArgRegs])
  have hrsi : e₁.cpu.regs.get .rsi = e₂.cpu.regs.get .rsi := hargs .rsi (by simp [sysvArgRegs])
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
    · show Within a.validator 128 (addr (a.validator + 48))
      unfold Within
      have hv := he1.2.1; unfold Fits at hv
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro h; cases h
  have heth_eq : HasEth1WithdrawalCredential.hasEth1Bool m₁ ⟨a.validator, a.out⟩ =
      HasEth1WithdrawalCredential.hasEth1Bool m₂ ⟨a.validator, a.out⟩ := by
    simp only [HasEth1WithdrawalCredential.hasEth1Bool_eq, hm48]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, hreads1, hreads2, hrdi, heth_eq]
    exact hfilt_eq _
  · simp only [project, hwrites1, hwrites2, hrsi]
    exact hfilt_eq _
  · simp only [project, hcalls1, hcalls2, heth_eq]
  · simp only [project, hlen1, hlen2, heth_eq]

section Witness

private def wBase : Val := 0x0000000000400000#64
private def wC1Base : Val := 0x0000000000401000#64
private def wC2Base : Val := 0x0000000000402000#64
private def wC3Base : Val := wC2Base + 6#64 - 22#64
private def wDisp1 : Val := wC1Base - (wBase + 23#64)
private def wDisp2 : Val := wC2Base - (wBase + 47#64)
private def wArgs : Args := ⟨0x0000000000500000, 0x0000000000501000⟩
private def wRsp : Val := 0x00000000006000f8#64
private def wRet : Val := 0x0000000000403000#64
private def wMem : Mem :=
  let codeBytes : List (Val × BitVec 8) :=
    (mkCodeMem wBase (linkedBytes wDisp1 wDisp2)).bytes ++
    (mkCodeMem wC1Base c1Bytes).bytes ++
    (mkCodeMem wC2Base c2Bytes0).bytes ++
    (mkCodeMem wC3Base c3Bytes).bytes
  ({ bytes := codeBytes } : Mem).writeN wRsp wRet 8

private def wM : Memory := wMem.read

private def wCpu : Cpu :=
  { regs := { rdi := addr wArgs.validator, rsi := addr wArgs.out, rsp := wRsp }
    rip := wBase
    mem := wMem }

private def wEnv : Contract.Env where
  base := wBase
  textSize := bytes0.size
  fetch := combinedFetch (linkedBytes wDisp1 wDisp2) (instrAt wDisp1 wDisp2) wBase wC1Base
    (c2CombinedFetch c2Bytes0 c2InstrAt0 wC2Base wC3Base)
  loaded := fun mem =>
    bytesLoaded (linkedBytes wDisp1 wDisp2) wBase mem ∧
    bytesLoaded c1Bytes wC1Base mem ∧
    bytesLoaded c2Bytes0 wC2Base mem ∧
    bytesLoaded c3Bytes wC3Base mem
  valid := True
  calleeName := fun p =>
    if p == wC1Base then "lantern_has_eth1_withdrawal_credential"
    else if p == wC2Base then "lantern_has_compounding_withdrawal_credential"
    else ""
  cpu := wCpu
  authority :=
    { readable := fun _ => True
      writable := fun p => Within wArgs.out 8 p ∨
        (p - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56
      executable := fun p =>
        (p - wBase).toNat < bytes0.size ∨
        (p - wC1Base).toNat < c1Bytes.size ∨
        (p - wC2Base).toNat < c2Bytes0.size ∨
        (p - wC3Base).toNat < c3Bytes.size }
  bound := 56
  entryOffset := 0

private theorem wLoaded :
    bytesLoaded (linkedBytes wDisp1 wDisp2) wBase wMem ∧
    bytesLoaded c1Bytes wC1Base wMem ∧
    bytesLoaded c2Bytes0 wC2Base wMem ∧
    bytesLoaded c3Bytes wC3Base wMem := by
  refine ⟨⟨by decide, fun k => ⟨?_, ?_⟩⟩, ⟨by decide, fun k => ⟨?_, ?_⟩⟩,
    ⟨by decide, fun k => ⟨?_, ?_⟩⟩, ⟨by decide, fun k => ⟨?_, ?_⟩⟩⟩
  · have hDec : ∀ j : Fin (linkedBytes wDisp1 wDisp2).size, canonical (wBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin (linkedBytes wDisp1 wDisp2).size,
        wMem.read (wBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 ((linkedBytes wDisp1 wDisp2)[j.val]).toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin c1Bytes.size, canonical (wC1Base + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin c1Bytes.size,
        wMem.read (wC1Base + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (c1Bytes[j.val]).toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin c2Bytes0.size, canonical (wC2Base + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin c2Bytes0.size,
        wMem.read (wC2Base + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (c2Bytes0[j.val]).toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin c3Bytes.size, canonical (wC3Base + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin c3Bytes.size,
        wMem.read (wC3Base + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (c3Bytes[j.val]).toNat := by decide
    exact hDec k

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wM, wArgs, ?_, ?_, ?_, rfl⟩
  · show entry wM wArgs
    unfold entry Fits Apart wArgs
    decide
  · refine ⟨rfl, rfl, rfl, wC1Base, wC2Base, wC3Base, by decide, by decide, by decide, by decide,
      ?_, ?_, ?_, ?_, ?_, Or.inl ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩⟩
    · intro p hp
      refine ⟨trivial, Or.inr (Or.inl hp), ?_⟩
      rw [c1Bytes_size] at hp
      change ¬(Within wArgs.out 8 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56)
      unfold Within wArgs wC1Base wRsp at *; dsimp only at *
      intro hbad; rcases hbad with hw | hst <;> bv_omega
    · intro p hp
      refine ⟨trivial, Or.inr (Or.inr (Or.inr hp)), ?_⟩
      rw [c3Bytes_size] at hp
      change ¬(Within wArgs.out 8 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56)
      unfold Within wArgs wC3Base wC2Base wRsp at *; dsimp only at *
      intro hbad; rcases hbad with hw | hst <;> bv_omega
    · intro p hc
      unfold code wEnv wBase at hc; dsimp only at hc; rw [bytes0_size] at hc
      rw [c1Bytes_size]; unfold wC1Base at *; bv_omega
    · intro p hc
      unfold code wEnv wBase at hc; dsimp only at hc; rw [bytes0_size] at hc
      rw [c3Bytes_size]; unfold wC3Base wC2Base at *; bv_omega
    · intro p hp
      rw [c1Bytes_size] at hp; rw [c3Bytes_size]
      unfold wC1Base wC3Base wC2Base at *; bv_omega
    · intro p hp
      refine ⟨trivial, Or.inr (Or.inr (Or.inl hp)), ?_⟩
      rw [c2Bytes0_size] at hp
      change ¬(Within wArgs.out 8 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56)
      unfold Within wArgs wC2Base wRsp at *; dsimp only at *
      intro hbad; rcases hbad with hw | hst <;> bv_omega
    · intro p hc
      unfold code wEnv wBase at hc; dsimp only at hc; rw [bytes0_size] at hc
      rw [c2Bytes0_size]; unfold wC2Base at *; bv_omega
    · intro p hp
      rw [c1Bytes_size] at hp; rw [c2Bytes0_size]
      unfold wC1Base wC2Base at *; bv_omega
    · intro p hp
      rw [c2Bytes0_size] at hp; rw [c3Bytes_size]
      unfold wC3Base wC2Base at *; bv_omega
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
      change (p - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56 at hstk
      unfold wRsp at hstk
      refine ⟨?_, ?_, ?_⟩
      · intro hcode; unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega
      · change ¬Within wArgs.validator 128 p; unfold Within wArgs; dsimp only; bv_omega
      · change ¬Within wArgs.out 8 p; unfold Within wArgs; dsimp only; bv_omega
    · intro p hw hcode
      change Within wArgs.out 8 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega

end Witness

end Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential

namespace Lantern.X86_64.lantern_has_execution_withdrawal_credential

abbrev machine : Lantern.Contract.Machine Lantern.Reference.HasExecutionWithdrawalCredential.Args :=
  Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.HasExecutionWithdrawalCredential.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.stepBound

abbrev equal :
    Lantern.Reference.HasExecutionWithdrawalCredential.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.equal

abbrev publicTrace :
    Lantern.Reference.HasExecutionWithdrawalCredential.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.HasExecutionWithdrawalCredential.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_has_execution_withdrawal_credential.nonVacuity

end Lantern.X86_64.lantern_has_execution_withdrawal_credential
