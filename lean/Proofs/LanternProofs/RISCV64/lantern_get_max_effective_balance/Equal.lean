import LanternReference.IsCompoundingWithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternReference.GetMaxEffectiveBalance
import LanternModels.RISCV64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_has_compounding_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_get_max_effective_balanceImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_has_compounding_withdrawal_credential.Equal

/-!
# Equality Proof: `lantern_get_max_effective_balance` on RISC-V (LP64D)

Genuine Sail-based formal verification for `lantern_get_max_effective_balance`
across `electra..gloas` (`bytes0`, 52 bytes, `R_RISCV_CALL_PLT` to
`lantern_has_compounding_withdrawal_credential` at `+0x8`,
`R_RISCV_RVC_JUMP` to `.local+0x28` at `+0x1c`).
Zero `sorry`, zero axioms, zero `bv_decide`, zero `native_decide`.
-/

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_max_effective_balance

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_max_effective_balance
open Lantern.Reference
open Lantern.Reference.GetMaxEffectiveBalance
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

private abbrev C2Bytes :=
  Lantern.Models.RISCV64.lantern_has_compounding_withdrawal_credential.bytes0
private abbrev C3Bytes :=
  Lantern.Models.RISCV64.lantern_is_compounding_withdrawal_credential.bytes0

def argsList (a : Args) : List Nat := [a.validator, a.out]

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ then 31 else 34

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| 0x00000097#32

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| 0x000080e7#32

def linkedByte (hi20 : BitVec 20) (lo12 : BitVec 12) (i : Nat) : BitVec 8 :=
  if 8 ≤ i ∧ i < 12 then (auipcWord hi20).extractLsb' (8 * (i - 8)) 8
  else if 12 ≤ i ∧ i < 16 then (jalrWord lo12).extractLsb' (8 * (i - 12)) 8
  else if i = 28 then 0x11#8
  else if i = 29 then 0xe6#8
  else bytes0[i]!.toBitVec

private abbrev inst0 : instruction := .Make_instruction_C (.C_ADDI (0x20#6, .Regidx 2#5))
private abbrev inst1 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 1#5))
private abbrev inst2 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5))
private abbrev inst3 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 2#8))
private abbrev inst_auipc (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
private abbrev inst_jalr (lo : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
private abbrev inst6 : instruction := .Make_instruction_C (.C_LDSP (1#6, .Regidx 12#5))
private abbrev inst_lui : instruction := .Make_instruction_U (.UTYPE (0x001dd#20, .Regidx 13#5, .LUI))
private abbrev inst_addi : instruction := .Make_instruction_I (.ITYPE (0xd65#12, .Regidx 13#5, .Regidx 13#5, .ADDI))
private abbrev inst_slli_20 : instruction := .Make_instruction_C (.C_SLLI (20#6, .Regidx 13#5))
private abbrev inst_bnez : instruction := .Make_instruction_C (.C_BNEZ (6#8, .Cregidx 4#3))
private abbrev inst_slli_14 : instruction := .Make_instruction_C (.C_SLLI (14#6, .Regidx 13#5))
private abbrev inst_ldsp_a1 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5))
private abbrev inst_sd : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3))
private abbrev inst_li : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev inst_ldsp_ra : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 1#5))
private abbrev inst_addi16sp : instruction := .Make_instruction_C (.C_ADDI16SP 2#6)
private abbrev inst_jr : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

abbrev store64Mem := Lantern.Proofs.RISCV64.SailData.Mem.store64Mem

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 1#5)) => [⟨true, s.reg 2#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5)) => [⟨true, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 12#5)) => [⟨false, s.reg 2#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5)) => [⟨false, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3)) => [⟨true, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 1#5)) => [⟨false, s.reg 2#5 + 16#64, 8⟩]
  | i => Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt s i

def targetAt (s : CPU) : instruction → Option Addr :=
  Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt s

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI (0x20#6, .Regidx 2#5)) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0x20#6 : BitVec 6).signExtend 64)
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 1#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 16#64) (s.reg 1#5) }
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5) (s.reg 11#5) }
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 2#8)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 8#64)
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 2#5 + 8#64))
  | .Make_instruction_U (.UTYPE (0x001dd#20, .Regidx 13#5, .LUI)) =>
      cpuPut (cpuAdvance s 4) 13#5 (((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (0xd65#12, .Regidx 13#5, .Regidx 13#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 13#5 (s.reg 13#5 + (0xd65#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_SLLI (20#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 <<< 20)
  | .Make_instruction_C (.C_BNEZ (6#8, .Cregidx 4#3)) =>
      { s with pc := if s.reg 12#5 ≠ 0#64 then s.pc + 12#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_SLLI (14#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 <<< 14)
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 2#5))
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 13#5) }
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 1#5)) =>
      cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 16#64))
  | .Make_instruction_C (.C_ADDI16SP 2#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (((2#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))
  | i => Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s i

private theorem cpuStep_auipc (s : CPU) (hi : BitVec 20) :
    cpuStep s (.Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))) =
      cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) := by
  simp only [cpuStep, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep]
  split <;> simp_all

def isCall : instruction → Bool := Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall
def isRet : instruction → Bool := Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet

inductive SailDWalk (canRead : Addr → Nat → Bool) :
    Nat → SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | done {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      isRet i = true →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      SailDWalk canRead 0 m s m' s' [mkEvent s i]
  | ret {d : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isRet i = true →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailDWalk canRead d m1 s1 m' s' evs →
      SailDWalk canRead (d + 1) m s m' s' (mkEvent s i :: evs)
  | call {d : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isCall i = true →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailDWalk canRead (d + 1) m1 s1 m' s' evs →
      SailDWalk canRead d m s m' s' (mkEvent s i :: evs)
  | step {d : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isCall i = false →
      isRet i = false →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailDWalk canRead d m1 s1 m' s' evs →
      SailDWalk canRead d m s m' s' (mkEvent s i :: evs)

private theorem SailDWalk.unique {canRead : Addr → Nat → Bool} {d : Nat}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailDWalk canRead d m s m₁' s₁' evs₁)
    (w₂ : SailDWalk canRead d m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | done hRet₁ hRun₁ hCpu₁ _ =>
    cases w₂ with
    | done _ hRun₂ hCpu₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂; exact ⟨rfl, rfl, rfl⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isRet, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₁
      split at hRet₁ <;> cases hRet₁
      simp [isCall, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₂
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | ret hRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | ret _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, he⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) he⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isRet, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₁
      split at hRet₁ <;> cases hRet₁
      simp [isCall, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₂
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isCall, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₁
      split at hCall₁ <;> cases hCall₁
      simp [isRet, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isCall, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₁
      split at hCall₁ <;> cases hCall₁
      simp [isRet, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₂
    | call _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, he⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) he⟩
    | step hCall₂ _ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hCall₁] at hCall₂; cases hCall₂
  | step hCall₁ hRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hCall₁] at hCall₂; cases hCall₂
    | step _ _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, he⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) he⟩

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  ∃ c2Base c3Base : Addr,
    ∃ hi hi3 : BitVec 20, ∃ lo lo3 : BitVec 12,
      relocations0 = [
        ⟨0x8, "lantern_has_compounding_withdrawal_credential", "R_RISCV_CALL_PLT"⟩,
        ⟨0x1c, ".local+0x28", "R_RISCV_RVC_JUMP"⟩
      ] ∧
      e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential" ∧
      e.calleeName c3Base = "lantern_is_compounding_withdrawal_credential" ∧
      (e.base + 8#64 + (hi.signExtend 64 <<< 12)) + lo.signExtend 64 = c2Base ∧
      (c2Base + 8#64 + (hi3.signExtend 64 <<< 12)) + lo3.signExtend 64 = c3Base ∧
      e.placed = (RAMWindow e.base 52 ∧ e.base.toNat % 4 = 0 ∧
        ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i) ∧
      RAMWindow c2Base 24 ∧ c2Base.toNat % 4 = 0 ∧
      e.canRead (c2Base + 22#64) 1 = true ∧ e.canRead (c2Base + 23#64) 1 = true ∧
      (∀ p, Within c2Base.toNat 22 p →
        e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
      (∀ p, Within c2Base.toNat 24 p → ¬Within c3Base.toNat 16 p) ∧
      (∀ i < C2Bytes.size,
        e.cpu.mem (c2Base + BitVec.ofNat 64 i) =
          Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i) ∧
      RAMWindow c3Base 16 ∧ c3Base.toNat % 4 = 0 ∧
      (∀ p, Within c3Base.toNat 16 p →
        e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
      (∀ i < C3Bytes.size,
        e.cpu.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Word Arithmetic & Symbolic Decode Proofs -/

private theorem or_add_of_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hmul : a * 2 ^ k = a <<< k := (Nat.shiftLeft_eq a k).symm
  rw [hmul, Nat.shiftLeft_add_eq_or_of_lt hb, Nat.testBit_or]

private theorem auipcWord_toNat (hi20 : BitVec 20) :
    (auipcWord hi20).toNat = hi20.toNat * 4096 + 0x97 := by
  have h1 : (auipcWord hi20).toNat = (hi20.setWidth 32 <<< 12).toNat ||| 0x97 := rfl
  have h2 : (hi20.setWidth 32 <<< 12).toNat = hi20.toNat * 4096 := by
    have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  simpa using or_add_of_lt (a := hi20.toNat) (b := 0x97) (k := 12) (by omega)

private theorem jalrWord_toNat (lo12 : BitVec 12) :
    (jalrWord lo12).toNat = lo12.toNat * 1048576 + 0x80e7 := by
  have hdisj : (jalrWord lo12).toNat = (lo12.signExtend 32 <<< 20).toNat ||| 0x80e7 := rfl
  have hsh : (lo12.signExtend 32 <<< 20).toNat = lo12.toNat * 1048576 := by
    have hlt : lo12.toNat < 4096 := lo12.isLt
    rw [BitVec.toNat_shiftLeft]
    have hse0 : BitVec.setWidth 12 (lo12.signExtend 32) = lo12 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h32 : i < 32 := by omega
      simp [hi, h32, BitVec.getElem_signExtend]
    have hse : (lo12.signExtend 32).toNat % 4096 = lo12.toNat := by
      simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat hse0
    have hpow : (2 ^ 32 : Nat) = 4096 * 2 ^ 20 := by decide
    have hmod : (lo12.signExtend 32).toNat * 2 ^ 20 % 2 ^ 32 = lo12.toNat * 2 ^ 20 := by
      calc (lo12.signExtend 32).toNat * 2 ^ 20 % 2 ^ 32
          = ((lo12.signExtend 32).toNat * 2 ^ 20) % (4096 * 2 ^ 20) := by rw [hpow]
        _ = ((lo12.signExtend 32).toNat % 4096) * 2 ^ 20 := by rw [Nat.mul_mod_mul_right]
        _ = lo12.toNat * 2 ^ 20 := by rw [hse]
    simpa [Nat.shiftLeft_eq] using hmod
  rw [hdisj, hsh]
  simpa using or_add_of_lt (a := lo12.toNat) (b := 0x80e7) (k := 20) (by omega)

private theorem auipc_extract_lt12 (hi20 : BitVec 20) (hi lo : Nat) (hlo : lo ≤ hi) (h : hi < 12) :
    Sail.BitVec.extractLsb (auipcWord hi20) hi lo =
      BitVec.ofNat (hi - lo + 1) (0x97 >>> lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat]
  have h1 : (hi20.toNat * 4096 + 0x97) >>> lo =
      hi20.toNat * 2 ^ (12 - lo) + (0x97 >>> lo) := by
    rw [Nat.shiftRight_eq_div_pow, show (4096 : Nat) = 2 ^ (12 - lo) * 2 ^ lo by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]]
    rw [← Nat.mul_assoc, Nat.add_comm (hi20.toNat * 2 ^ (12 - lo) * 2 ^ lo),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.shiftRight_eq_div_pow, Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 2 ^ (12 - lo) := Nat.pow_dvd_pow 2 (by omega)
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show hi20.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (hi20.toNat * q) by
    rw [Nat.mul_left_comm]]
  rw [Nat.mul_add_mod_self_left]

private theorem auipc_extract_31_12 (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 31 12 = hi20 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
  have : (hi20.toNat * 4096 + 0x97) / 2 ^ 12 = hi20.toNat := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem jalr_extract_lt20 (lo12 : BitVec 12) (hi lo : Nat) (hlo : lo ≤ hi) (h : hi < 20) :
    Sail.BitVec.extractLsb (jalrWord lo12) hi lo =
      BitVec.ofNat (hi - lo + 1) (0x80e7 >>> lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, jalrWord_toNat]
  have h1 : (lo12.toNat * 1048576 + 0x80e7) >>> lo =
      lo12.toNat * 2 ^ (20 - lo) + (0x80e7 >>> lo) := by
    rw [Nat.shiftRight_eq_div_pow, show (1048576 : Nat) = 2 ^ (20 - lo) * 2 ^ lo by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]]
    rw [← Nat.mul_assoc, Nat.add_comm (lo12.toNat * 2 ^ (20 - lo) * 2 ^ lo),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.shiftRight_eq_div_pow, Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 2 ^ (20 - lo) := Nat.pow_dvd_pow 2 (by omega)
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show lo12.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (lo12.toNat * q) by
    rw [Nat.mul_left_comm]]
  rw [Nat.mul_add_mod_self_left]

private theorem jalr_extract_31_20 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 31 20 = lo12 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, jalrWord_toNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : lo12.toNat < 2 ^ 12 := lo12.isLt
  have : (lo12.toNat * 1048576 + 0x80e7) / 2 ^ 20 = lo12.toNat := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem auipc_ne_11_0 (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 11 0 == 0x017#12) = false := by
  rw [auipc_extract_lt12 hi20 11 0 (by omega) (by omega)]; rfl

private theorem auipc_ne_24595 (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 14 0 == 24595#15) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat] at h
  have h1 : 24595 % 2 ^ (14 - 0 + 1) % 4096 = 19 := by decide
  have h2 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ (14 - 0 + 1) % 4096 = 0x97 := by
    have : 2 ^ (14 - 0 + 1) = 4096 * 8 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 8)]; omega
  rw [h1, h2] at h; omega

private theorem auipc_ne_32 (hi20 : BitVec 20) :
    (auipcWord hi20 == 0x0100000F#32) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  have h0 : (0x0100000F#32 : BitVec 32).toNat % 4096 = 0xF := rfl
  rw [auipcWord_toNat, h0] at h; omega

private theorem auipc_ne_ntl (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 19 0 == 0x00033#20) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat] at h
  have h0 : 0x00033 % 2 ^ (19 - 0 + 1) % 4096 = 0x33 := by decide
  have h1 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ (19 - 0 + 1) % 4096 = 0x97 := by
    have : 2 ^ (19 - 0 + 1) = 4096 * 256 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 256)]; omega
  rw [h0, h1] at h; omega

private theorem auipc_reg1 (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 11 7 = 1#5 := by
  rw [auipc_extract_lt12 hi20 11 7 (by omega) (by omega)]; rfl

private theorem auipc_op (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 6 0 = 0b0010111#7 := by
  rw [auipc_extract_lt12 hi20 6 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_pause (lo12 : BitVec 12) :
    (jalrWord lo12 == 0x0100000F#32) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 1048576) (beq_iff_eq.mp heq)
  have h0 : (0x0100000F#32 : BitVec 32).toNat % 1048576 = 0xF := rfl
  rw [jalrWord_toNat, h0] at h; omega

private theorem jalr_ne_lpad (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 11 0 == 0x017#12) = false := by
  rw [jalr_extract_lt20 lo12 11 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_24595 (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 14 0 == 24595#15) = false := by
  rw [jalr_extract_lt20 lo12 14 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_ntl (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 19 0 == 0x00033#20) = false := by
  rw [jalr_extract_lt20 lo12 19 0 (by omega) (by omega)]; rfl

private theorem jalr_extract_19_15 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 19 15 = 1#5 := by
  rw [jalr_extract_lt20 lo12 19 15 (by omega) (by omega)]; rfl

private theorem jalr_extract_14_12 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 14 12 = 0#3 := by
  rw [jalr_extract_lt20 lo12 14 12 (by omega) (by omega)]; rfl

private theorem jalr_extract_11_7 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 11 7 = 1#5 := by
  rw [jalr_extract_lt20 lo12 11 7 (by omega) (by omega)]; rfl

private theorem jalr_extract_6_0 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 6 0 = 0b1100111#7 := by
  rw [jalr_extract_lt20 lo12 6 0 (by omega) (by omega)]; rfl

private theorem run_dec_reg (word : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_auipc (s : SailMachine) (b : ScalarBoard s) (hi20 : BitVec 20) :
    (ext_decode (auipcWord hi20)).run s = .ok (inst_auipc hi20) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    show ∀ st, (encdec_uop_backwards 23#7).run st = .ok .AUIPC st from fun _ => rfl,
    auipc_ne_24595, auipc_ne_ntl, auipc_ne_32, auipc_ne_11_0,
    auipc_reg1, auipc_op, auipc_extract_31_12,
    Bool.and_false, ite_false, ite_true]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_jalr (s : SailMachine) (b : ScalarBoard s) (lo12 : BitVec 12) :
    (ext_decode (jalrWord lo12)).run s = .ok (inst_jalr lo12) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_ntl, jalr_ne_pause, jalr_ne_lpad,
    jalr_extract_19_15, jalr_extract_14_12, jalr_extract_11_7,
    jalr_extract_6_0, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]

private theorem getLsbD_bvAppend {n m : Nat} (x : BitVec n) (y : BitVec m) (k : Nat) :
    (x.append y).getLsbD k = if k < m then y.getLsbD k else x.getLsbD (k - m) :=
  BitVec.getLsbD_append

private theorem word32_bytes_roundtrip (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
  have h : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) := by omega
  rcases h with h | h | h | h
  · simp [show k < 8 by omega]
  · simp [show ¬(k < 8) by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show k - 8 - 8 < 8 by omega, show 16 + (k - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show ¬(k - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 < 8 by omega,
      show 24 + (k - 8 - 8 - 8) = k by omega]

private theorem word64_bytes_roundtrip (w : BitVec 64) :
    (((((((w.extractLsb' 56 8).append (w.extractLsb' 48 8)).append
      (w.extractLsb' 40 8)).append (w.extractLsb' 32 8)).append
      (w.extractLsb' 24 8)).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
  have h : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases h with h | h | h | h | h | h | h | h
  · simp [show k < 8 by omega]
  · simp [show ¬(k < 8) by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show k - 8 - 8 < 8 by omega, show 16 + (k - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show ¬(k - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 < 8 by omega,
      show 24 + (k - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega,
      show k - 8 - 8 - 8 - 8 < 8 by omega, show 32 + (k - 8 - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega,
      show ¬(k - 8 - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show 40 + (k - 8 - 8 - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega,
      show ¬(k - 8 - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show k - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 48 + (k - 8 - 8 - 8 - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega,
      show ¬(k - 8 - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(k - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show 56 + (k - 8 - 8 - 8 - 8 - 8 - 8 - 8) = k by omega]

private theorem cpu_with_pc_reg (s : CPU) (p : Addr) (r : Reg) :
    ({ s with pc := p } : CPU).reg r = s.reg r := rfl

private theorem cpu_with_pc_mem (s : CPU) (p : Addr) :
    ({ s with pc := p } : CPU).mem = s.mem := rfl

private theorem cpuAdvance_mem (s : CPU) (n : Nat) :
    (cpuAdvance s n).mem = s.mem := rfl

private theorem cpuAdvance_reg (s : CPU) (n : Nat) (r : Reg) :
    (cpuAdvance s n).reg r = s.reg r := rfl

private theorem cpu_with_mem_reg (s : CPU) (m' : Lantern.Reference.Memory) (r : Reg) :
    ({ s with mem := m' } : CPU).reg r = s.reg r := rfl

private theorem cpuPut_reg_ne (s : CPU) {d r : Reg} {v : Addr} (h0 : r ≠ 0#5) (hne : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem addr_sub32_add16 (x : Addr) : x - 32#64 + 16#64 = x - 16#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem addr_sub32_add8 (x : Addr) : x - 32#64 + 8#64 = x - 24#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem addr_sub32_add32 (x : Addr) : x - 32#64 + 32#64 = x := by
  rw [BitVec.sub_add_cancel]

private theorem addr_sub_sub32 (x : Addr) : x - (x - 32#64) = 32#64 := by
  rw (occs := [1]) [← BitVec.sub_add_cancel x 32#64]
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem addr_sub_sub48 (x : Addr) : x - (x - 48#64) = 48#64 := by
  rw (occs := [1]) [← BitVec.sub_add_cancel x 48#64]
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem mod4_of_aligned4 (pc : Addr) (h : is_aligned_vaddr (.Virtaddr pc) 4 = true) :
    pc.toNat % 4 = 0 := by
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
  have h0 : (↑pc.toNat : Int).tmod (↑(4 : Nat) : Int) = (↑(pc.toNat % 4) : Int) :=
    (Int.ofNat_tmod pc.toNat 4).symm
  change (↑pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h
  rw [h0] at h
  exact Int.ofNat.inj h

private theorem access0_of_mod2_local {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hpc0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  exact congrArg BitVec.ofBool hpc0

private theorem sail_update_even (target : Addr) (h : target.toNat % 2 = 0) :
    Sail.BitVec.update target 0 0#1 = target := by
  have h0 : target[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have : (18446744073709551614#64)[i] = true := by revert hi hne; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', this]

private theorem isRVC_of_low3 (b1 b0 : BitVec 8) (h : b0.toNat % 4 = 3) :
    isRVC (b1.append b0) = false := by
  have hextr : Sail.BitVec.extractLsb (b1.append b0) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.extractLsb' 0 2 (b1 ++ b0)).toNat = 3
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
      BitVec.toNat_append, Nat.shiftLeft_eq]
    have hlt : b0.toNat < 2 ^ 8 := b0.isLt
    rw [or_add_of_lt hlt]
    omega
  unfold isRVC
  rw [hextr]
  rfl

private theorem auipc_low_mod4 (hi20 : BitVec 20) :
    ((auipcWord hi20).extractLsb' 0 8).toNat % 4 = 3 := by
  simp [BitVec.extractLsb', BitVec.toNat_ofNat, auipcWord_toNat]
  omega

private theorem jalr_low_mod4 (lo12 : BitVec 12) :
    ((jalrWord lo12).extractLsb' 0 8).toNat % 4 = 3 := by
  simp [BitVec.extractLsb', BitVec.toNat_ofNat, jalrWord_toNat]
  omega
private theorem addr_within_sub {base n off k : Nat} (hfit : Fits base n)
    (hoff : off + k ≤ n) {j : Nat} (hj : j < k) :
    Within base n (addr (base + off) + BitVec.ofNat 64 j) := by
  have h1 : (addr (base + off) + BitVec.ofNat 64 j).toNat = base + off + j := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb1 : base + off < 2 ^ 64 := by unfold Fits at hfit; omega
    have hb2 : j < 2 ^ 64 := by unfold Fits at hfit; omega
    have hb3 : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
    rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2, Nat.mod_eq_of_lt hb3]
  unfold Within; rw [h1]; omega

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} {k : Nat}
    (h : ∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a k = true := by
  induction k generalizing a with
  | zero => rfl
  | succ k' ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨?_, ih ?_⟩
    · simpa using h 0 (Nat.zero_lt_succ k')
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1 + j = j + 1 by omega]
      exact h (j + 1) (Nat.succ_lt_succ hj)

private theorem ramWindow_of_canRead8 (canRead : Addr → Nat → Bool)
    (hCR : ∀ a, canRead a 1 = true → RAMWindow a 1)
    {base : Nat} (hfit : Fits base 8)
    (hperm : ∀ j < 8, canRead (addr base + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr base) 8 := by
  have h0 := hCR _ (hperm 0 (by omega))
  have h7 := hCR _ (hperm 7 (by omega))
  simp only [BitVec.add_zero] at h0
  have hb8 : base + 8 ≤ 2 ^ 64 := hfit
  have h7nat : (addr base + BitVec.ofNat 64 7).toNat = base + 7 := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base + 7 < 2 ^ 64)]
  have hbnat : (addr base).toNat = base := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)]
  unfold RAMWindow at h0 h7 ⊢
  rw [h7nat] at h7
  exact ⟨h0.1, by rw [hbnat]; omega⟩


private theorem read16_raw (s : CPU) (base : Addr) (bytes : ByteArray) (off : Nat)
    (hsize : off + 1 < bytes.size)
    (hCode : ∀ i < bytes.size, s.mem (base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((bytes[off + 1]!.toBitVec).append bytes[off]!.toBitVec) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) hsize
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

private theorem read32_raw (s : CPU) (base : Addr) (bytes : ByteArray) (off : Nat)
    (hsize : off + 3 < bytes.size)
    (hCode : ∀ i < bytes.size, s.mem (base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((bytes[off + 3]!.toBitVec).append bytes[off + 2]!.toBitVec).append
        bytes[off + 1]!.toBitVec).append bytes[off]!.toBitVec) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) (by omega)
  have h2 := hCode (off + 2) (by omega)
  have h3 := hCode (off + 3) hsize
  rw [readValue_four]
  dsimp only [read32Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 2#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 3#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]

private theorem store64Mem_outside (m : Lantern.Reference.Memory) (base : Addr) (v : BitVec 64)
    (hfit : base.toNat + 8 ≤ 2 ^ 64) (p : Address) (hnot : ¬Within base.toNat 8 p) :
    store64Mem m base v p = m p := by
  have heq : ∀ j < 8, p ≠ base + BitVec.ofNat 64 j := by
    intro j hj heqp
    apply hnot
    unfold Within
    have h1 : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + j < 2 ^ 64)]
    rw [heqp, h1]; omega
  have h0 := heq 0 (by omega); have h1 := heq 1 (by omega)
  have h2 := heq 2 (by omega); have h3 := heq 3 (by omega)
  have h4 := heq 4 (by omega); have h5 := heq 5 (by omega)
  have h6 := heq 6 (by omega); have h7 := heq 7 (by omega)
  simp only [BitVec.add_zero] at h0
  simp [store64Mem, Mem.store64Mem, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem store64Mem_byte (m : Lantern.Reference.Memory) (base : Addr) (v : BitVec 64)
    (hfit : base.toNat + 8 ≤ 2 ^ 64) (j : Nat) (hj : j < 8) :
    store64Mem m base v (base + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hnat : ∀ k < 8, (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
    intro k hk
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + k < 2 ^ 64)]
  have hne : ∀ k < 8, k ≠ j → base + BitVec.ofNat 64 j ≠ base + BitVec.ofNat 64 k := fun k hk hne heq => by
    have h1 := congrArg BitVec.toNat heq
    rw [hnat j hj, hnat k hk] at h1
    omega
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [store64Mem, Mem.store64Mem] <;> omega

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s bytes).pc
          mem := fun p =>
            if p = a + 7#64 then v.extractLsb' 56 8
            else if p = a + 6#64 then v.extractLsb' 48 8
            else if p = a + 5#64 then v.extractLsb' 40 8
            else if p = a + 4#64 then v.extractLsb' 32 8
            else if p = a + 3#64 then v.extractLsb' 24 8
            else if p = a + 2#64 then v.extractLsb' 16 8
            else if p = a + 1#64 then v.extractLsb' 8 8
            else if p = a then v.extractLsb' 0 8
            else s.mem p } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexpand hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem run_JALR_any (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (board : ScalarBoard m) (imm : BitVec 12) (x d : Reg) (link : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  let target := s.reg x + imm.signExtend 64
  have hMask : Sail.BitVec.update target 0 0#1 = target := sail_update_even target hx2
  have hJump := run_jump_to m target board.bare (access0_of_mod2_local hx2)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by
    simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, hMask, hJump, run_writeGpr, target]

private theorem retire_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (imm : BitVec 12) (x d : Reg)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    let link := (cpuAdvance s bytes).pc
    let target := s.reg x + imm.signExtend 64
    ∃ m', (retireScalar bytes (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuPut s d link with pc := target } := by
  intro link target
  let next := setNextPC m link
  have hboardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have hregsNext := agree.regs.next link
  have hlink : next.regs.get? .nextPC = some link := lookup_setNextPC m link
  have hexec := run_JALR_any next s hregsNext hboardNext imm x d link hlink hx2
  let written := writeGpr (setNextPC next target) d link
  have hnextT : written.regs.get? .nextPC = some target := by
    rw [lookup_writeGpr_nextPC (setNextPC next target) d link]
    exact lookup_setNextPC next target
  have hboardW : ScalarBoard written :=
    (hboardNext.of_system (SystemRegistersAgree.setNextPC next target)).of_system
      (SystemRegistersAgree.writeGpr _ d link)
  have hregsNT : RegistersAgree (setNextPC next target) s :=
    hregsNext.next target
  have hregsW : RegistersAgree written (cpuPut s d link) :=
    Helpers.RegistersAgree.writeGpr hregsNT d link
  have hregsFinal : RegistersAgree (setPC written target) { cpuPut s d link with pc := target } :=
    ⟨(hregsW.setPC target).pc, (hregsW.setPC target).gprs⟩
  refine ⟨setPC written target, ?_, ?_, ⟨hregsFinal, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [next, link] at hexec ⊢
    simp only [hexec]
    change (do tick_pc (); pure true).run written = .ok true (setPC written target)
    rw [run_bind, run_tick_pc written target hnextT]
    rfl
  · exact hboardW.of_system (SystemRegistersAgree.setPC written target)
  · rw [cpu_with_pc_mem, cpuPut_mem]
    have hmem : (setPC written target).mem = m.mem := by
      dsimp only [written, next]
      simp only [setPC, setNextPC, writeGpr]
      split <;> rfl
    exact agree.ram.of_mem_eq hmem

/-! ## Opaque Caller Step Lemmas (`step_0 .. step_7`) -/

private theorem signExtend_auipc_shift (hi20 : BitVec 20) :
    (hi20 +++ 0#12).signExtend 64 = hi20.signExtend 64 <<< 12 := by
  have hmsb : (hi20 +++ 0#12).msb = hi20.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    change (hi20.append 0#12).getLsbD 31 = hi20.getLsbD 19
    rw [getLsbD_bvAppend]
    simp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (BitVec.signExtend 64 (hi20.append 0#12)).getLsbD k =
    (BitVec.signExtend 64 hi20 <<< 12).getLsbD k
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, getLsbD_bvAppend]
  by_cases h12 : k < 12
  · have hlt32 : k < 32 := by omega
    simp [hk, h12, hlt32]
  · by_cases h32 : k < 32
    · have hsub : k - 12 < 20 := by omega
      have hk64 : k - 12 < 64 := by omega
      simp [hk, h12, h32, hsub, hk64]
    · have hge20 : ¬(k - 12 < 20) := by omega
      have hk64 : k - 12 < 64 := by omega
      have hnot32 : ¬(k < 20 + 12) := by omega
      simp [hk, h12, hnot32, hge20, hk64, hmsb]


private theorem read16_linked (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 1 < 52)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((linkedByte hi lo (off + 1)).append (linkedByte hi lo off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

private theorem read32_linked (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 3 < 52)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((linkedByte hi lo (off + 3)).append (linkedByte hi lo (off + 2))).append
        (linkedByte hi lo (off + 1))).append (linkedByte hi lo off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) (by omega)
  have h2 := hCode (off + 2) (by omega)
  have h3 := hCode (off + 3) hoff
  rw [readValue_four]
  dsimp only [read32Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 2#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 3#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]

private theorem read64Mem_of_bytes {m : Lantern.Reference.Memory} {a v : BitVec 64}
    (h : ∀ j < 8, m (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8) :
    read64Mem m a = v := by
  have h0 : m a = v.extractLsb' 0 8 := by simpa using h 0 (by omega)
  have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega)
  have h7 := h 7 (by omega)
  dsimp only [read64Mem]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact word64_bytes_roundtrip v

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem dec_inst0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1101#16).run s = .ok inst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_inst1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe806#16).run s = .ok inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_inst2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe02e#16).run s = .ok inst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst2
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_inst3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x002c#16).run s = .ok inst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards encdec_creg_backwards inst3
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_inst6 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6622#16).run s = .ok inst6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lui (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x001dd6b7#32).run s = .ok inst_lui s := by
  unfold ext_decode encdec_backwards inst_lui
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0xd6568693#32).run s = .ok inst_addi s := by
  unfold ext_decode encdec_backwards inst_addi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_slli_20 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x06d2#16).run s = .ok inst_slli_20 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_slli_20
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_bnez (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe611#16).run s = .ok inst_bnez s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_bnez
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_slli_14 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x06ba#16).run s = .ok inst_slli_14 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_slli_14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ldsp_a1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6582#16).run s = .ok inst_ldsp_a1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ldsp_a1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sd (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe194#16).run s = .ok inst_sd s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_sd
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ldsp_ra (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x60c2#16).run s = .ok inst_ldsp_ra s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ldsp_ra
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_addi16sp (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6105#16).run s = .ok inst_addi16sp s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_addi16sp
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private abbrev c2Inst0 : instruction := .Make_instruction_C (.C_ADDI (0x30#6, .Regidx 2#5))
private abbrev c2Inst1 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5))
private abbrev c2Inst2 : instruction := .Make_instruction_I (.ITYPE (0x030#12, .Regidx 10#5, .Regidx 10#5, .ADDI))
private abbrev c2Inst3 (hi20 : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC))
private abbrev c2Inst4 (lo12 : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5))
private abbrev c2Inst5 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5))
private abbrev c2Inst6 : instruction := .Make_instruction_C (.C_ADDI (0x10#6, .Regidx 2#5))
private abbrev c2Inst7 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev c3Inst0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, true, 1))
private abbrev c3Inst1 : instruction := .Make_instruction_C (.C_ADDI (0x3e#6, .Regidx 12#5))
private abbrev c3Inst2 : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 12#5, .SLTIU))
private abbrev c3Inst3 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev inst_li_a0 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev inst_jr_ra : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private theorem dec_li_a0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok inst_li_a0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_li_a0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]
private theorem dec_jr_ra (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok inst_jr_ra s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_jr_ra
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok s b.bare]
private abbrev c3Inst4 : instruction := inst_li_a0
private abbrev c3Inst5 : instruction := inst_jr_ra

private theorem c2Read16_linked (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (off : Nat) (hoff : off + 1 < 22)
    (hMem : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 (off + 1)).append
        (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 off)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

private theorem c2Read32_linked (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (off : Nat) (hoff : off + 3 < 22)
    (hMem : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 (off + 3)).append
          (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 (off + 2))).append
        (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 (off + 1))).append
        (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 off)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) (by omega)
  have h2 := hMem (off + 2) (by omega)
  have h3 := hMem (off + 3) hoff
  rw [readValue_four]
  dsimp only [read32Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 2#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 3#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]

private theorem c2Dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1141#16).run s = .ok c2Inst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem c2Dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe006#16).run s = .ok c2Inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c2Dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x03050513#32).run s = .ok c2Inst2 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl


private theorem c2Dec5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6082#16).run s = .ok c2Inst5 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem c2Dec6 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0141#16).run s = .ok c2Inst6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c3Dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00054603#32).run s = .ok c3Inst0 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_dec_reg,
    bool_bit_backwards, width_enc_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem c3Dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1679#16).run s = .ok c3Inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_dec_reg,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c3Dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00163613#32).run s = .ok c3Inst2 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_dec_reg,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  congr

private theorem c3Dec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe190#16).run s = .ok c3Inst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem c3Dec4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok c3Inst4 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_dec_reg, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]


private theorem c2Step_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some c2Inst0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s c2Inst0) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc, BitVec.add_zero]; omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 0) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 0) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 22 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_zero]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + j < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x1141#16 := by
    rw [hPc, c2Read16_linked s base hi20 lo12 0 (by decide) hCode]; simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  have hrvc : isRVC (0x1141#16 : BitVec 16) = true := by decide
  let exp0 : instruction :=
    .Make_instruction_I (.ITYPE ((0x30#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported c2Inst0).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp0) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp0]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((0x30#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
  dsimp only at hexec
  rw [show ((0x30#6 : BitVec 6).signExtend 12).signExtend 64 = (0x30#6 : BitVec 6).signExtend 64 from by decide] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 c2Inst0 exp0 2#5
      (s.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x1141#16 hw16 hrvc c2Inst0 (c2Dec0 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem c2Step_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 2)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some c2Inst1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s c2Inst1) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 2 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 2) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 2 < 2 ^ 64)] at hm4
    omega
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (2 + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 2 < 2 ^ 64)] at hm4
    omega
  have hw16 : readValue s.mem s.pc 2 = 0xe006#16 := by
    rw [hPc, c2Read16_linked s base hi20 lo12 2 (by decide) hCode]; simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  have hrvc : isRVC (0xe006#16 : BitVec 16) = true := by decide
  let exp1 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 1#5, .Regidx 2#5, 8))
  have hexpand : (executeSupported c2Inst1).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp1) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp1]; rfl
  have ha0 : s.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 2#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 c2Inst1 1#5 2#5 0#12
      (by rwa [ha0]) (by rwa [ha0]) hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0xe006#16 hw16 hrvc c2Inst1 (c2Dec1 m hBoard) hret
  have hagree'' : StateAgrees canRead m' (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s c2Inst1) := by
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp
    rw [hagree'.ram p hp]
    dsimp only [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.store64Mem]
    rw [ha0]
    rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem c2Step_2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m', stepScalar.run m = .ok (some c2Inst2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s c2Inst2) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 4 < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by
    simpa only [← hPc] using hPlaced.offset (k := 4) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (4 + j) < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = 0x03050513#32 := by
    rw [hPc, c2Read32_linked s base hi20 lo12 4 (by decide) hCode]; simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, c2Read16_linked s base hi20 lo12 4 (by decide) hCode]; simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _)
    0x030#12 10#5 10#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 c2Inst2 10#5 (s.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 4 + 2 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (4 + 2 + j) < 2 ^ 64)]
      omega)
    0x03050513#32 hw32 hnrvc c2Inst2 (c2Dec2 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem c2Step_3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 8) :
    ∃ m', stepScalar.run m = .ok (some (c2Inst3 hi20)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s (c2Inst3 hi20)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 8 < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by
    simpa only [← hPc] using hPlaced.offset (k := 8) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (8 + j) < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.auipcWord hi20 := by
    rw [hPc, c2Read32_linked s base hi20 lo12 8 (by decide) hCode]
    simpa [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte] using word32_bytes_roundtrip (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.auipcWord hi20)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, c2Read16_linked s base hi20 lo12 8 (by decide) hCode]
    simp only [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]
    exact isRVC_of_low3 _ _ (auipc_low_mod4 hi20)
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#5 hi20
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 (c2Inst3 hi20) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 8 + 2 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (8 + 2 + j) < 2 ^ 64)]
      omega)
    (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.auipcWord hi20) hw32 hnrvc (c2Inst3 hi20) (dec_auipc m hBoard hi20) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem c2Step_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 12)
    (hTargetMod : (s.reg 1#5 + lo12.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (c2Inst4 lo12)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s (c2Inst4 lo12)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 12 < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by
    simpa only [← hPc] using hPlaced.offset (k := 12) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (12 + j) < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.jalrWord lo12 := by
    rw [hPc, c2Read32_linked s base hi20 lo12 12 (by decide) hCode]
    simp only [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]
    exact word32_bytes_roundtrip (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.jalrWord lo12)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, c2Read16_linked s base hi20 lo12 12 (by decide) hCode]
    simp only [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]
    exact isRVC_of_low3 _ _ (jalr_low_mod4 lo12)
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jalr m s hAgree hBoard 4 lo12 1#5 1#5 hTargetMod
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 12 + 2 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (12 + 2 + j) < 2 ^ 64)]
      omega)
    (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.jalrWord lo12) hw32 hnrvc (c2Inst4 lo12) (dec_jalr m hBoard lo12) hret
  have hMask : Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1 =
      s.reg 1#5 + lo12.signExtend 64 := sail_update_even _ hTargetMod
  have hagree'' : StateAgrees canRead m' (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s (c2Inst4 lo12)) := by
    simpa [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep, hMask] using hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem c2Step_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 16)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some c2Inst5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s c2Inst5) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 16 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 16) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 16) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (16 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x6082#16 := by
    rw [hPc, c2Read16_linked s base hi20 lo12 16 (by decide) hCode]; simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  have hrvc : isRVC (0x6082#16 : BitVec 16) = true := by decide
  let exp5 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 2#5, .Regidx 1#5, false, 8))
  have hexpand : (executeSupported c2Inst5).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp5) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp5]; rfl
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
  have ha0 : s.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 2#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 2).pc) s
    2#5 1#5 0#12 hboardNext (hAgree.regs.next _) hramNext (by rwa [ha0]) (by rwa [ha0]) (by rwa [ha0])
  rw [ha0] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 c2Inst5 exp5 1#5 (read64Mem s.mem (s.reg 2#5)) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x6082#16 hw16 hrvc c2Inst5 (c2Dec5 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem c2Step_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 18) :
    ∃ m', stepScalar.run m = .ok (some c2Inst6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s c2Inst6) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 18 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 18 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 18) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 18 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 18 < 2 ^ 64)] at hm4
    omega
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 18 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (18 + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 18 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 18 < 2 ^ 64)] at hm4
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x0141#16 := by
    rw [hPc, c2Read16_linked s base hi20 lo12 18 (by decide) hCode]; simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  have hrvc : isRVC (0x0141#16 : BitVec 16) = true := by decide
  let exp6 : instruction :=
    .Make_instruction_I (.ITYPE ((0x10#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported c2Inst6).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp6) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp6]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((0x10#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
  dsimp only at hexec
  rw [show ((0x10#6 : BitVec 6).signExtend 12).signExtend 64 = (0x10#6 : BitVec 6).signExtend 64 from by decide] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 c2Inst6 exp6 2#5
      (s.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0x0141#16 hw16 hrvc c2Inst6 (c2Dec6 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem c2Step_7 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hPad22 : canRead (base + 22#64) 1 = true) (hPad23 : canRead (base + 23#64) 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 20)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some c2Inst7) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s c2Inst7) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 20 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 20 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 20) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 20) (size := 4) (by decide)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 20 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (20 + j) < 2 ^ 64)]
    omega
  have hSpan4 : canReadSpan canRead s.pc 4 = true := by
    apply canReadSpan_of; intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [hPc, BitVec.add_zero]; apply hImgRead; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; apply hImgRead; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPad22
    · rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPad23
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, c2Read16_linked s base hi20 lo12 20 (by decide) hCode]; simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let exp7 : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported c2Inst7).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp7) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp7]; rfl
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hregsNext := hAgree.regs.next (cpuAdvance s 2).pc
  have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc :=
    lookup_setNextPC m (cpuAdvance s 2).pc
  have hexec : (executeSupported exp7).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    simpa [exp7, show zreg = .Regidx 0#5 from rfl] using
      run_JALR_zero next s hregsNext hboardNext 1#5 0#5 (cpuAdvance s 2).pc hlink hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 c2Inst7 exp7 (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) (fun _ => hSpan4) 0x8082#16 hw16 hrvc c2Inst7 (dec_jr_ra m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

/-! ## Callee Execution Determinism & `SailWalk` Embedding -/

private theorem c3Step_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 0)
    (hWin0 : RAMWindow (s.reg 10#5) 1) (hCan0 : canReadSpan canRead (s.reg 10#5) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some c3Inst0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s c3Inst0) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc, BitVec.add_zero]; omega
  have hWin4 : RAMWindow s.pc 4 := by
    simpa only [← hPc] using hPlaced.offset (k := 0) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 16 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_zero]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + j < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = 0x00054603#32 := by
    rw [hPc, read32_raw s base C3Bytes 0 (by decide) hCode]; simp [C3Bytes]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_raw s base C3Bytes 0 (by decide) hCode]; simp [C3Bytes]; decide
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
  have hex := execute_LOAD1_RAM (canRead := canRead) (setNextPC m (cpuAdvance s 4).pc) s
    10#5 12#5 0#12 true hboardNext (hAgree.regs.next _) hramNext
  have ha0 : s.reg 10#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 10#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  rw [ha0] at hex
  have hex' := hex hWin0 hCan0
  simp only [ite_true] at hex'
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 c3Inst0 12#5 ((s.mem (s.reg 10#5)).zeroExtend 64) hex'
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_zero]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 2 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (2 + j) < 2 ^ 64)]
      omega)
    0x00054603#32 hw32 hnrvc c3Inst0 (c3Dec0 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem c3Step_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m', stepScalar.run m = .ok (some c3Inst1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s c3Inst1) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 4 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 4) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 4) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (4 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x1679#16 := by
    rw [hPc, read16_raw s base C3Bytes 4 (by decide) hCode]; simp [C3Bytes]; decide
  have hrvc : isRVC (0x1679#16 : BitVec 16) = true := by decide
  let exp1 : instruction :=
    .Make_instruction_I (.ITYPE ((0x3e#6 : BitVec 6).signExtend 12, .Regidx 12#5, .Regidx 12#5, .ADDI))
  have hexpand : (executeSupported c3Inst1).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp1) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp1]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((0x3e#6 : BitVec 6).signExtend 12) 12#5 12#5 .ADDI
  dsimp only at hexec
  rw [show ((0x3e#6 : BitVec 6).signExtend 12).signExtend 64 = (0x3e#6 : BitVec 6).signExtend 64 from by decide] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 c3Inst1 exp1 12#5
      (s.reg 12#5 + (0x3e#6 : BitVec 6).signExtend 64) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x1679#16 hw16 hrvc c3Inst1 (c3Dec1 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem c3Step_2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m', stepScalar.run m = .ok (some c3Inst2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s c3Inst2) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 6 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 6 < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by
    simpa only [← hPc] using hPlaced.offset (k := 6) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 6 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (6 + j) < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = 0x00163613#32 := by
    rw [hPc, read32_raw s base C3Bytes 6 (by decide) hCode]; simp [C3Bytes]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_raw s base C3Bytes 6 (by decide) hCode]; simp [C3Bytes]; decide
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _)
    1#12 12#5 12#5 .SLTIU
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 c3Inst2 12#5
      (if (s.reg 12#5).toNat < ((1#12 : BitVec 12).signExtend 64).toNat then 1#64 else 0#64) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 6 + 2 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (6 + 2 + j) < 2 ^ 64)]
      omega)
    0x00163613#32 hw32 hnrvc c3Inst2 (c3Dec2 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem c3Step_3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 10)
    (hWin : RAMWindow (s.reg 11#5) 8) (hAlign : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some c3Inst3) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s c3Inst3) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 10 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 10) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 10 < 2 ^ 64)] at hm4
    omega
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 10 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (10 + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 10 < 2 ^ 64)] at hm4
    omega
  have hw16 : readValue s.mem s.pc 2 = 0xe190#16 := by
    rw [hPc, read16_raw s base C3Bytes 10 (by decide) hCode]; simp [C3Bytes]; decide
  have hrvc : isRVC (0xe190#16 : BitVec 16) = true := by decide
  let exp3 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8))
  have hexpand : (executeSupported c3Inst3).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp3) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp3]; rfl
  have ha0 : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 11#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 c3Inst3 12#5 11#5 0#12
      (by rwa [ha0]) (by rwa [ha0]) hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0xe190#16 hw16 hrvc c3Inst3 (c3Dec3 m hBoard) hret
  have hagree'' : StateAgrees canRead m'
      (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s c3Inst3) := by
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp
    rw [hagree'.ram p hp]
    dsimp only [Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep,
      Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.store64Mem]
    rw [ha0]; rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem c3Step_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 12) :
    ∃ m', stepScalar.run m = .ok (some c3Inst4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s c3Inst4) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 12 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 12) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 12) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (12 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hPc, read16_raw s base C3Bytes 12 (by decide) hCode]; simp [C3Bytes]; decide
  have hrvc : isRVC (0x4501#16 : BitVec 16) = true := by decide
  let exp4 : instruction := .Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported c3Inst4).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp4) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp4]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((0#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
  dsimp only at hexec
  rw [show s.reg 0#5 = 0#64 from rfl] at hexec
  rw [show 0#64 + ((0#6 : BitVec 6).signExtend 12).signExtend 64 = (0#6 : BitVec 6).signExtend 64 from by decide] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 c3Inst4 exp4 10#5 ((0#6 : BitVec 6).signExtend 64) hexpand
      (by simpa [exp4, show zreg = .Regidx 0#5 from rfl] using hexec)
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x4501#16 hw16 hrvc c3Inst4 (c3Dec4 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem c3Step_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 14)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some c3Inst5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s c3Inst5) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 14 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 14 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 14) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 14 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 14 < 2 ^ 64)] at hm4
    omega
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 14 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (14 + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 14 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 14 < 2 ^ 64)] at hm4
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_raw s base C3Bytes 14 (by decide) hCode]; simp [C3Bytes]; decide
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let exp5 : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported c3Inst5).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp5) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp5]; rfl
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hregsNext := hAgree.regs.next (cpuAdvance s 2).pc
  have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc :=
    lookup_setNextPC m (cpuAdvance s 2).pc
  have hexec : (executeSupported exp5).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    simpa [exp5, show zreg = .Regidx 0#5 from rfl] using
      run_JALR_zero next s hregsNext hboardNext 1#5 0#5 (cpuAdvance s 2).pc hlink hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 c3Inst5 exp5 (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0x8082#16 hw16 hrvc c3Inst5 (dec_jr_ra m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩



/-! ## Caller Step Proofs (`bytes0`, 52 bytes) -/

private theorem signExtend_20_12 :
    ((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64 + (0xd65#12 : BitVec 12).signExtend 64 = 0x1dcd65#64 := by
  decide

private theorem val_comp_shift : (0x1dcd65#64 : BitVec 64) <<< 20 = 2048000000000#64 := by decide
private theorem val_noncomp_shift : (0x1dcd65#64 : BitVec 64) <<< 14 = 32000000000#64 := by decide

private theorem step_inst0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some inst0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst0) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc, BitVec.add_zero]; omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 0) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 0) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_zero]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + j < 2 ^ 64)]; omega
  have hw16 : readValue s.mem s.pc 2 = 0x1101#16 := by
    rw [hPc, read16_linked s base hi lo 0 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x1101#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_I (.ITYPE ((0x20#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported inst0).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) ((0x20#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
  dsimp only at hexec
  rw [show ((0x20#6 : BitVec 6).signExtend 12).signExtend 64 = (0x20#6 : BitVec 6).signExtend 64 from by decide] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst0 exp 2#5 (s.reg 2#5 + (0x20#6 : BitVec 6).signExtend 64) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x1101#16 hw16 hrvc inst0 (dec_inst0 m hBoard) hret, hboard', hagree'⟩

private theorem step_sdsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 52) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (src : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (off12, .Regidx src, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + off12.signExtend 64) (s.reg src) })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src 2#5 off12 hWin hAlign hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 hw16val hw16 hrvc inst hdec hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]; refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_inst1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 2)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst1) := by
  have ha16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  have hw16 : readValue s.mem s.pc 2 = 0xe806#16 := by
    rw [hPc, read16_linked s base hi lo 2 (by decide) hCode]; simp [linkedByte]; decide
  exact step_sdsp_gen m s base 2 (by decide) (by decide) 0xe806#16 inst1 1#5 16#12
    (dec_inst1 m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha16])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha16]) (by rwa [ha16])

private theorem step_inst2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 4)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst2) := by
  have ha0 : s.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 2#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hw16 : readValue s.mem s.pc 2 = 0xe02e#16 := by
    rw [hPc, read16_linked s base hi lo 4 (by decide) hCode]; simp [linkedByte]; decide
  exact step_sdsp_gen m s base 4 (by decide) (by decide) 0xe02e#16 inst2 11#5 0#12
    (dec_inst2 m hBoard) hw16 (by decide) rfl (by simp [cpuStep])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha0]) (by rwa [ha0])

private theorem step_inst3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m', stepScalar.run m = .ok (some inst3) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst3) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 6 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 6 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 6) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 6 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 6 < 2 ^ 64)] at hm4
    omega
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 6 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (6 + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 6 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 6 < 2 ^ 64)] at hm4
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x002c#16 := by
    rw [hPc, read16_linked s base hi lo 6 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x002c#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_I (.ITYPE (8#12, .Regidx 2#5, .Regidx 11#5, .ADDI))
  have hexpand : (executeSupported inst3).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 8#12 2#5 11#5 .ADDI
  dsimp only at hexec
  have ha8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  rw [ha8] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst3 exp 11#5 (s.reg 2#5 + 8#64) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0x002c#16 hw16 hrvc inst3 (dec_inst3 m hBoard) hret, hboard', hagree'⟩

private theorem step_auipc {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off + 4 ≤ 52) (hoff2 : off % 2 = 0)
    (hi : BitVec 20) (hw32 : readValue s.mem s.pc 4 = auipcWord hi)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (inst_auipc hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (inst_auipc hi)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#5 hi
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 (inst_auipc hi) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) hexec
  have hagree'' : StateAgrees canRead m' (cpuStep s (inst_auipc hi)) := by
    simpa [cpuStep, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep] using hagree'
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off + 2 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + 2 + j) < 2 ^ 64)]
      omega)
    (auipcWord hi) hw32 hnrvc (inst_auipc hi) (dec_auipc m hBoard hi) hret, hboard', hagree''⟩

private theorem step_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off + 4 ≤ 52) (hoff2 : off % 2 = 0)
    (lo : BitVec 12) (hw32 : readValue s.mem s.pc 4 = jalrWord lo)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hTargetMod : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (inst_jalr lo)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (inst_jalr lo)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jalr m s hAgree hBoard 4 lo 1#5 1#5 hTargetMod
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off + 2 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + 2 + j) < 2 ^ 64)]
      omega)
    (jalrWord lo) hw32 hnrvc (inst_jalr lo) (dec_jalr m hBoard lo) hret
  have hMask : Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 =
      s.reg 1#5 + lo.signExtend 64 := sail_update_even _ hTargetMod
  have hagree'' : StateAgrees canRead m' (cpuStep s (inst_jalr lo)) := by
    simpa [cpuStep, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep,
      cpuAdvance, hMask] using hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_ldsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 52) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (rd : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + off12.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
  have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 2).pc) s
    2#5 rd off12 hboardNext (hAgree.regs.next _) hramNext hWin hAlign hSpanSp
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst _ rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64))
      hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 hw16val hw16 hrvc inst hdec hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by rwa [hCpuStep]
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_inst6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 16)
    (hWin : RAMWindow (s.reg 2#5 + 8#64) 8) (hAlign : (s.reg 2#5 + 8#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 8#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst6) := by
  have ha8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  have hw16 : readValue s.mem s.pc 2 = 0x6622#16 := by
    rw [hPc, read16_linked s base hi lo 16 (by decide) hCode]; simp [linkedByte]; decide
  exact step_ldsp_gen m s base 16 (by decide) (by decide) 0x6622#16 inst6 12#5 8#12
    (dec_inst6 m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha8])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha8]) (by rwa [ha8]) (by rwa [ha8])

private theorem step_lui {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (_hi : BitVec 20) (_lo : BitVec 12)
    (off : Nat) (hoff : off + 4 ≤ 52) (hoff2 : off % 2 = 0)
    (hw32 : readValue s.mem s.pc 4 = 0x001dd6b7#32)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst_lui) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_lui) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hexec := exec_UTYPE_LUI (setNextPC m (cpuAdvance s 4).pc) 0x001dd#20 13#5
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 inst_lui 13#5 (((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off + 2 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + 2 + j) < 2 ^ 64)]
      omega)
    0x001dd6b7#32 hw32 hnrvc inst_lui (dec_lui m hBoard) hret, hboard', hagree'⟩

private theorem step_addi {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 52) (hoff2 : off % 2 = 0)
    (hw32 : readValue s.mem s.pc 4 = 0xd6568693#32)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst_addi) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_addi) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 0xd65#12 13#5 13#5 .ADDI
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 inst_addi 13#5 (s.reg 13#5 + (0xd65#12 : BitVec 12).signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off + 2 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + 2 + j) < 2 ^ 64)]
      omega)
    0xd6568693#32 hw32 hnrvc inst_addi (dec_addi m hBoard) hret, hboard', hagree'⟩

private theorem step_slli_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 52) (hoff2 : off % 2 = 0) (hoff4 : off % 4 = 2)
    (shamt : BitVec 6) (hw16val : BitVec 16) (inst : instruction)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx 13#5, .Regidx 13#5, .SLLI))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 <<< shamt.toNat))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    omega
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    omega
  have hexec := exec_SHIFTIOP (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) shamt 13#5 13#5 .SLLI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst _ 13#5 (s.reg 13#5 <<< shamt.toNat) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 hw16val hw16 hrvc inst hdec hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by rwa [hCpuStep]
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_bnez {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 28) :
    ∃ m', stepScalar.run m = .ok (some inst_bnez) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_bnez) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 28 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 28 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 28) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 28) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 28 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (28 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0xe611#16 := by
    rw [hPc, read16_linked s base hi lo 28 (by decide) hCode]; simp [linkedByte]
  let imm9 : BitVec 9 := 6#8 +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 12#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported inst_bnez).run next = .ok (.ExecuteAs exp) next := rfl
  have himm_eq : imm13.signExtend 64 = 12#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 12#5 ≠ 0#64) = true then setNextPC next (s.pc + 12#64) else next) := by
    have he := run_BTYPE_BNE next s (hAgree.regs.next pc')
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 12#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 12#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch_expanded m s hAgree hBoard 2 inst_bnez exp (decide (s.reg 12#5 ≠ 0#64)) (s.pc + 12#64) hexp hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide)) 0xe611#16 hw16 (by decide) inst_bnez (dec_bnez m hBoard) hret
  have hcpu : { s with pc := if decide (s.reg 12#5 ≠ 0#64) = true then s.pc + 12#64 else pc' } = cpuStep s inst_bnez := by
    dsimp only [cpuStep, inst_bnez, pc']
    by_cases hc : s.reg 12#5 ≠ 0#64 <;> simp [hc]
  rw [hcpu] at hag'
  exact ⟨m', hstep, hb', hag'⟩

private theorem step_ldsp_a1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 40)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst_ldsp_a1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_ldsp_a1) := by
  have ha0 : s.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 2#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hw16 : readValue s.mem s.pc 2 = 0x6582#16 := by
    rw [hPc, read16_linked s base hi lo 40 (by decide) hCode]; simp [linkedByte]; decide
  exact step_ldsp_gen m s base 40 (by decide) (by decide) 0x6582#16 inst_ldsp_a1 11#5 0#12
    (dec_ldsp_a1 m hBoard) hw16 (by decide) rfl (by simp [cpuStep])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha0]) (by rwa [ha0]) (by rwa [ha0])

private theorem step_sd {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 42)
    (hWin : RAMWindow (s.reg 11#5) 8) (hAlign : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst_sd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_sd) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 42 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 42 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 42) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 42 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 42 < 2 ^ 64)] at hm4
    omega
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 42 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (42 + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 42 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 42 < 2 ^ 64)] at hm4
    omega
  have hw16 : readValue s.mem s.pc 2 = 0xe194#16 := by
    rw [hPc, read16_linked s base hi lo 42 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 11#5, 8))
  have hexpand : (executeSupported inst_sd).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have ha0 : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 11#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst_sd 13#5 11#5 0#12 (by rwa [ha0]) (by rwa [ha0]) hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0xe194#16 hw16 (by decide) inst_sd (dec_sd m hBoard) hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst_sd) := by
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; dsimp only [cpuStep, store64Mem]; rw [ha0]; rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_li {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 44) :
    ∃ m', stepScalar.run m = .ok (some inst_li) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_li) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 44 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 44 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 44) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 44) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 44 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (44 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hPc, read16_linked s base hi lo 44 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported inst_li).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0#12 0#5 10#5 .ADDI
  dsimp only at hexec
  have hz : s.reg 0#5 + (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  rw [hz] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst_li exp 10#5 0#64 hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x4501#16 hw16 (by decide) inst_li (dec_li_a0 m hBoard) hret, hboard', hagree'⟩

private theorem step_ldsp_ra {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 46)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 16#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst_ldsp_ra) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_ldsp_ra) := by
  have ha16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  have hw16 : readValue s.mem s.pc 2 = 0x60c2#16 := by
    rw [hPc, read16_linked s base hi lo 46 (by decide) hCode]; simp [linkedByte]; decide
  exact step_ldsp_gen m s base 46 (by decide) (by decide) 0x60c2#16 inst_ldsp_ra 1#5 16#12
    (dec_ldsp_ra m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha16])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha16]) (by rwa [ha16]) (by rwa [ha16])

private theorem step_addi16sp {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 48) :
    ∃ m', stepScalar.run m = .ok (some inst_addi16sp) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_addi16sp) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 48 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 48 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 48) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 48) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (48 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x6105#16 := by
    rw [hPc, read16_linked s base hi lo 48 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE ((2#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported inst_addi16sp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) ((2#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst_addi16sp exp 2#5
      (s.reg 2#5 + (((2#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x6105#16 hw16 (by decide) inst_addi16sp (dec_addi16sp m hBoard) hret, hboard', hagree'⟩

private theorem step_jr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 52) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 52 p → canRead p 1 = true)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 50)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst_jr) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_jr) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 50 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 50 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 50) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 50 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 50 < 2 ^ 64)] at hm4
    omega
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 50 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (50 + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 50 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 50 < 2 ^ 64)] at hm4
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_linked s base hi lo 50 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported inst_jr).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hregsNext := hAgree.regs.next (cpuAdvance s 2).pc
  have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc := lookup_setNextPC m (cpuAdvance s 2).pc
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    simpa [exp, show zreg = .Regidx 0#5 from rfl] using
      run_JALR_zero next s hregsNext hboardNext 1#5 0#5 (cpuAdvance s 2).pc hlink hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 inst_jr exp (s.reg 1#5) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0x8082#16 hw16 (by decide) inst_jr (dec_jr_ra m hBoard) hret, hboard', hagree'⟩

private theorem bv8_sub2_lt1_iff (b : BitVec 8) :
    (b.zeroExtend 64 + (0x3e#6 : BitVec 6).signExtend 64).toNat < 1 ↔ b = 0x02#8 := by
  have hse : ((0x3e#6 : BitVec 6).signExtend 64 : BitVec 64) = 0xfffffffffffffffe#64 := by decide
  rw [hse, BitVec.toNat_add, show (b.zeroExtend 64).toNat = b.toNat from by rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))]]
  have hlt8 : b.toNat < 256 := b.isLt
  have h264 : (0xfffffffffffffffe#64 : BitVec 64).toNat = 2 ^ 64 - 2 := by decide
  rw [h264]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    change b.toNat = 2
    by_cases h2 : b.toNat = 2
    · exact h2
    · exfalso
      by_cases hlt2 : b.toNat < 2
      · have heq : (b.toNat + (2 ^ 64 - 2)) % 2 ^ 64 = b.toNat + (2 ^ 64 - 2) :=
          Nat.mod_eq_of_lt (by omega)
        omega
      · have heq : (b.toNat + (2 ^ 64 - 2)) % 2 ^ 64 = b.toNat - 2 := by
          rw [show b.toNat + (2 ^ 64 - 2) = (b.toNat - 2) + 2 ^ 64 by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        omega
  · intro h; subst h; decide

private theorem holdsU64_of_store64Mem (mem : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    HoldsU64 (store64Mem mem (addr a) v) a v.toNat := by
  unfold HoldsU64
  exact ⟨v.isLt, u64At_store64Mem mem a v hfit⟩

private theorem foldl_max_le (xs : List Nat) (init bound : Nat)
    (hi : init ≤ bound) (hx : ∀ x ∈ xs, x ≤ bound) :
    xs.foldl max init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x rest ih =>
    apply ih
    · exact Nat.max_le.mpr ⟨hi, hx x (by simp)⟩
    · intro y hy; exact hx y (by simp [hy])

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

private theorem lp64d_preserved_ne (r : Nat) (hr : r ∈ lp64dPreservedRegs) (hne2 : r ≠ 2) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 2#5 ∧
    BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧
    BitVec.ofNat 5 r ≠ 13#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne2
  all_goals decide

private theorem eval_c2_phase (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e) (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (hPlaced : RAMWindow e.base 52) (hBase4 : e.base.toNat % 4 = 0)
    (mInit : SailMachine) (sInit : CPU)
    (hBoardInit : ScalarBoard mInit) (hAgreeInit : StateAgrees e.canRead mInit sInit)
    (c2Base c3Base : Addr) (hi hi3 : BitVec 20) (lo lo3 : BitVec 12)
    (_hName2 : e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential")
    (hName3 : e.calleeName c3Base = "lantern_is_compounding_withdrawal_credential")
    (hReloc3 : (c2Base + 8#64 + (hi3.signExtend 64 <<< 12)) + lo3.signExtend 64 = c3Base)
    (hC2Win : RAMWindow c2Base 24) (hC2Align : c2Base.toNat % 4 = 0)
    (hC2Pad22 : e.canRead (c2Base + 22#64) 1 = true) (hC2Pad23 : e.canRead (c2Base + 23#64) 1 = true)
    (hC2Props : ∀ p, Within c2Base.toNat 22 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (_hC2Disj3 : ∀ p, Within c2Base.toNat 24 p → ¬Within c3Base.toNat 16 p)
    (hMemInit_c2 : ∀ i < C2Bytes.size, sInit.mem (c2Base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i)
    (hC3Win : RAMWindow c3Base 16) (hC3Align : c3Base.toNat % 4 = 0)
    (hC3Props : ∀ p, Within c3Base.toNat 16 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hMemInit_c3 : ∀ i < C3Bytes.size, sInit.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)
    (hPcInit : sInit.pc = c2Base) (hRaInit : sInit.reg 1#5 = e.base + BitVec.ofNat 64 16)
    (hSpInit : sInit.reg 2#5 = e.cpu.reg 2#5 - 32#64)
    (hA0_Init : sInit.reg 10#5 = addr a.validator)
    (hA1_Init : sInit.reg 11#5 = e.cpu.reg 2#5 - 24#64)
    (hMemInit_out : ∀ j < 8, sInit.mem (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8)
    (hMemInit_ra : ∀ j < 8, sInit.mem (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8)
    (hMemInit_caller : ∀ i < 52, sInit.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hMemInit_out_orig : ∀ p, ¬Within (e.cpu.reg 2#5 - 32#64).toNat 32 p → sInit.mem p = m p) :
    ∃ f2Sail f2Cpu evs2,
      (∀ fSail fCpu evsTail, SailDWalk e.canRead 0 f2Sail f2Cpu fSail fCpu evsTail →
        SailDWalk e.canRead 1 mInit sInit fSail fCpu (evs2 ++ evsTail)) ∧
      ScalarBoard f2Sail ∧ StateAgrees e.canRead f2Sail f2Cpu ∧
      evs2.length = 14 ∧
      (∀ ev ∈ evs2, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) ∧
      dataBytes e false evs2 = [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs2 = [] ∧
      calls e evs2 = ["lantern_is_compounding_withdrawal_credential"] ∧
      f2Cpu.pc = e.base + BitVec.ofNat 64 16 ∧
      f2Cpu.reg 2#5 = e.cpu.reg 2#5 - 32#64 ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → f2Cpu.reg (BitVec.ofNat 5 r) = sInit.reg (BitVec.ofNat 5 r)) ∧
      read64Mem f2Cpu.mem (e.cpu.reg 2#5 - 24#64) =
        (if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ then 1#64 else 0#64) ∧
      (∀ j < 8, f2Cpu.mem (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8) ∧
      (∀ j < 8, f2Cpu.mem (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8) ∧
      (∀ i < 52, f2Cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i) ∧
      (∀ p, ¬stack e p → f2Cpu.mem p = m p) := by
  have hCR : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := hfix.2.2.2.2.2.1
  have hStackBound : e.bound = 48 := by simpa [spec] using hadmBase.stackBound
  have hSp48 : 48 ≤ (e.cpu.reg 2#5).toNat := by
    have hr := hadmBase.stackRAM
    have hsb : spec.stackBound .riscv64 m a = 48 := rfl
    rw [hsb] at hr
    have h2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    omega
  have hSpLt : (e.cpu.reg 2#5).toNat < 2 ^ 64 := BitVec.isLt _
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := by
    simpa [show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl] using hadmBase.spAligned
  have h48le : (48#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have h32le : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have h24le : (24#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have h16le : (16#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hSp32_nat : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32 := by
    rw [BitVec.toNat_sub_of_le h32le]; rfl
  have hSp24_nat : (e.cpu.reg 2#5 - 24#64).toNat = (e.cpu.reg 2#5).toNat - 24 := by
    rw [BitVec.toNat_sub_of_le h24le]; rfl
  have hSp48_nat : (e.cpu.reg 2#5 - 48#64).toNat = (e.cpu.reg 2#5).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le h48le]; rfl
  have hC2ImgRead : ∀ p, Within c2Base.toNat 22 p → e.canRead p 1 = true := fun p hp => (hC2Props p hp).1
  have hC3ImgRead : ∀ p, Within c3Base.toNat 16 p → e.canRead p 1 = true := fun p hp => (hC3Props p hp).1
  have hFrameSubStack : ∀ {off len : Nat}, off + len ≤ 48 →
      ∀ p, Within ((e.cpu.reg 2#5).toNat - 48 + off) len p → stack e p := by
    intro off len hle p hp
    unfold Within at hp; unfold stack
    rw [show (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat from rfl, hStackBound]; omega
  -- Step 0 of c2: c.addi sp, -16
  obtain ⟨mc1, hcw0, hCB1, hCA1⟩ :=
    c2Step_0 mInit sInit c2Base hi3 lo3 hBoardInit hAgreeInit hC2Win hC2Align hC2ImgRead hMemInit_c2
      (by simpa [BitVec.add_zero] using hPcInit)
  obtain ⟨cs1, hcs1_our⟩ : ∃ cs1, cs1 = cpuStep sInit c2Inst0 := ⟨_, rfl⟩
  have hcs1_eq : cs1 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep sInit c2Inst0 := by
    rw [hcs1_our]; rfl
  have hCA1' : StateAgrees e.canRead mc1 cs1 := by rwa [← hcs1_eq] at hCA1
  have hcs1_def : cs1 = cpuPut (cpuAdvance sInit 2) 2#5 (sInit.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) := by
    rw [hcs1_our]; rfl
  have hCPc1 : cs1.pc = c2Base + BitVec.ofNat 64 2 := by
    rw [hcs1_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPcInit, ↓reduceIte]
  have hCRa1 : cs1.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
    rw [hcs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hRaInit
  have hCSp1 : cs1.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hcs1_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hSpInit]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hSp32_nat, hSp48_nat,
      show (0x30#6 : BitVec 6).signExtend 64 = 0xfffffffffffffff0#64 from by decide,
      show (0xfffffffffffffff0#64 : BitVec 64).toNat = 2 ^ 64 - 16 from by decide]
    omega
  have hCSp1_nat : (cs1.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 48 := by rw [hCSp1, hSp48_nat]
  have hCA0_1 : cs1.reg 10#5 = addr a.validator := by
    rw [hcs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_Init
  have hCA1_1 : cs1.reg 11#5 = e.cpu.reg 2#5 - 24#64 := by
    rw [hcs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1_Init
  have hCMem1_eq : cs1.mem = sInit.mem := by rw [hcs1_def, cpuPut_mem, cpuAdvance_mem]
  have hCMem1_c2 : ∀ i < 22, cs1.mem (c2Base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i := by
    intro i hi; rw [hCMem1_eq]; exact hMemInit_c2 i hi
  -- Step 1 of c2: c.sdsp ra, 0(sp)
  have hC1Win : RAMWindow (cs1.reg 2#5) 8 := by
    rw [show cs1.reg 2#5 = addr (cs1.reg 2#5).toNat from
      (BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])).symm]
    apply ramWindow_of_canRead8 e.canRead hCR (by unfold Fits; rw [hCSp1_nat]; omega)
    intro j hj
    have hst : stack e (cs1.reg 2#5 + BitVec.ofNat 64 j) := by
      apply hFrameSubStack (off := 0) (len := 8) (by omega); unfold Within
      rw [BitVec.toNat_add, hCSp1_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    exact (hadmBase.stackPerm _ (by rwa [show addr (cs1.reg 2#5).toNat = cs1.reg 2#5 from
      BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])])).1
  have hC1Align : (cs1.reg 2#5).toNat % 8 = 0 := by rw [hCSp1_nat]; omega
  obtain ⟨mc2, hcw1, hCB2, hCA2⟩ :=
    c2Step_1 mc1 cs1 c2Base hi3 lo3 hCB1 hCA1' hC2Win hC2Align hC2ImgRead hCMem1_c2 hCPc1 hC1Win hC1Align
  obtain ⟨cs2, hcs2_our⟩ : ∃ cs2, cs2 = cpuStep cs1 c2Inst1 := ⟨_, rfl⟩
  have hcs2_eq : cs2 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs1 c2Inst1 := by
    rw [hcs2_our]; rfl
  have hCA2' : StateAgrees e.canRead mc2 cs2 := by rwa [← hcs2_eq] at hCA2
  have hcs2_def : cs2 = { cpuAdvance cs1 2 with mem := store64Mem cs1.mem (cs1.reg 2#5) (cs1.reg 1#5) } := by
    rw [hcs2_our]; rfl
  have hCPc2 : cs2.pc = c2Base + BitVec.ofNat 64 4 := by
    rw [hcs2_def]; simp only [cpuAdvance, hCPc1]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 2 + BitVec.ofNat 64 2 = BitVec.ofNat 64 4 from by decide]
  have hCSp2 : cs2.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hcs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hCSp1
  have hCA0_2 : cs2.reg 10#5 = addr a.validator := by rw [hcs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hCA0_1
  have hCA1_2 : cs2.reg 11#5 = e.cpu.reg 2#5 - 24#64 := by rw [hcs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hCA1_1
  have hStack48_sub : ∀ p, Within (cs1.reg 2#5).toNat 8 p → stack e p := fun p hp =>
    hFrameSubStack (off := 0) (len := 8) (by omega) p (by rwa [hCSp1_nat] at hp)
  have hCMem2_c2 : ∀ i < 22, cs2.mem (c2Base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i := by
    intro i hi'; rw [hcs2_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC1Win.noWrap _ (fun hw => (hC2Props _ (by
      unfold Within
      have hnat : (c2Base + BitVec.ofNat 64 i).toNat = c2Base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by have := hC2Win.noWrap; omega)]
      rw [hnat]; omega)).2.1 (hStack48_sub _ hw))]
    exact hCMem1_c2 i hi'
  have hCMem2_c3 : ∀ i < 16, cs2.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec := by
    intro i hi'; rw [hcs2_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC1Win.noWrap _ (fun hw => (hC3Props _ (by
      unfold Within
      have hnat : (c3Base + BitVec.ofNat 64 i).toNat = c3Base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by have := hC3Win.noWrap; omega)]
      rw [hnat]; omega)).2.1 (hStack48_sub _ hw))]
    rw [hCMem1_eq]; exact hMemInit_c3 i hi'
  have hBaseNoWrap : e.base.toNat + 52 ≤ 2 ^ 64 := hPlaced.noWrap
  have hCMem2_caller : ∀ i < 52, cs2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := by
    intro i hi'; rw [hcs2_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC1Win.noWrap _ (fun hw =>
      hadmBase.stackApart _ (hStack48_sub _ hw) |>.1 (by
        unfold image Within
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        have hsz : bytes0.size = 52 := rfl
        rw [hnat, hfix.1, hsz]; omega))]
    rw [hCMem1_eq]; exact hMemInit_caller i hi'
  have hCMem2_sp48 : ∀ j < 8, cs2.mem (cs1.reg 2#5 + BitVec.ofNat 64 j) = (e.base + BitVec.ofNat 64 16).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hcs2_def]; dsimp only
    have hfit : Fits (cs1.reg 2#5).toNat 8 := hC1Win.noWrap
    have hsc : addr (cs1.reg 2#5).toNat = cs1.reg 2#5 :=
      BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have haddr : cs1.reg 2#5 + BitVec.ofNat 64 j = addr ((cs1.reg 2#5).toNat + j) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    have hst : store64Mem _ _ _ _ = _ := Lantern.Proofs.RISCV64.SailData.Mem.store64Mem_byte cs1.mem (cs1.reg 2#5).toNat (cs1.reg 1#5) hfit j hj
    rw [hsc] at hst; rw [haddr, hst, hCRa1]
  have hCMem2_out : ∀ j < 8, cs2.mem (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hcs2_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC1Win.noWrap _ (fun hw => by
      unfold Within at hw
      have hnat : (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 32 + j := by
        rw [BitVec.toNat_add, hSp32_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      rw [hnat, hCSp1_nat] at hw; omega)]
    rw [hCMem1_eq]; exact hMemInit_out j hj
  have hCMem2_ra : ∀ j < 8, cs2.mem (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hcs2_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC1Win.noWrap _ (fun hw => by
      unfold Within at hw
      have hnat : (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
        rw [BitVec.toNat_add, BitVec.toNat_sub_of_le h16le, show (16#64 : BitVec 64).toNat = 16 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      rw [hnat, hCSp1_nat] at hw; omega)]
    rw [hCMem1_eq]; exact hMemInit_ra j hj
  have hCMem2_nonstk : ∀ p, ¬stack e p → cs2.mem p = m p := by
    intro p hns; rw [hcs2_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC1Win.noWrap _ (fun hw => hns (hStack48_sub _ hw))]
    rw [hCMem1_eq]; apply hMemInit_out_orig
    intro hw; apply hns; unfold stack; unfold Within at hw
    rw [show (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat from rfl, hStackBound]; rw [hSp32_nat] at hw; omega
  -- Step 2 of c2: addi a0, a0, 48
  obtain ⟨mc3, hcw2, hCB3, hCA3⟩ :=
    c2Step_2 mc2 cs2 c2Base hi3 lo3 hCB2 hCA2' hC2Win hC2Align hC2ImgRead hCMem2_c2 hCPc2
  obtain ⟨cs3, hcs3_our⟩ : ∃ cs3, cs3 = cpuStep cs2 c2Inst2 := ⟨_, rfl⟩
  have hcs3_eq : cs3 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs2 c2Inst2 := by
    rw [hcs3_our]; rfl
  have hCA3' : StateAgrees e.canRead mc3 cs3 := by rwa [← hcs3_eq] at hCA3
  have hcs3_def : cs3 = cpuPut (cpuAdvance cs2 4) 10#5 (cs2.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) := by
    rw [hcs3_our]; rfl
  have hCPc3 : cs3.pc = c2Base + BitVec.ofNat 64 8 := by
    rw [hcs3_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc2, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = BitVec.ofNat 64 8 from by decide]
  have hCA0_3 : cs3.reg 10#5 = addr (a.validator + 48) := by
    rw [hcs3_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hCA0_2]
    apply BitVec.eq_of_toNat_eq
    have hf := hEnt.2.1; unfold Fits at hf
    rw [BitVec.toNat_add, addr, addr, show (0x030#12 : BitVec 12).signExtend 64 = 48#64 from by decide]
    simp only [BitVec.toNat_ofNat]; omega
  have hCA1_3 : cs3.reg 11#5 = e.cpu.reg 2#5 - 24#64 := by
    rw [hcs3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA1_2
  have hCSp3 : cs3.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hcs3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp2
  have hCMem3_eq : cs3.mem = cs2.mem := by rw [hcs3_def, cpuPut_mem, cpuAdvance_mem]
  -- Step 3 of c2: auipc ra, hi3
  obtain ⟨mc4, hcw3, hCB4, hCA4⟩ :=
    c2Step_3 mc3 cs3 c2Base hi3 lo3 hCB3 hCA3' hC2Win hC2Align hC2ImgRead (by simpa [hCMem3_eq] using hCMem2_c2) hCPc3
  obtain ⟨cs4, hcs4_our⟩ : ∃ cs4, cs4 = cpuStep cs3 (c2Inst3 hi3) := ⟨_, rfl⟩
  have hcs4_def : cs4 = cpuPut (cpuAdvance cs3 4) 1#5 (cs3.pc + (hi3 +++ 0#12).signExtend 64) := by
    rw [hcs4_our]; exact cpuStep_auipc cs3 hi3
  have hcs4_eq : cs4 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs3 (c2Inst3 hi3) :=
    hcs4_def
  have hCA4' : StateAgrees e.canRead mc4 cs4 := by rwa [← hcs4_eq] at hCA4
  have hCPc4 : cs4.pc = c2Base + BitVec.ofNat 64 12 := by
    rw [hcs4_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc3, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofNat 64 4 = BitVec.ofNat 64 12 from by decide]
  have hCTarget4 : cs4.reg 1#5 + lo3.signExtend 64 = c3Base := by
    have hRa4 : cs4.reg 1#5 = c2Base + 8#64 + (hi3 +++ 0#12).signExtend 64 := by
      rw [hcs4_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hCPc3]
    rw [hRa4, signExtend_auipc_shift]; exact hReloc3
  have hCTarget4Mod : (cs4.reg 1#5 + lo3.signExtend 64).toNat % 2 = 0 := by rw [hCTarget4]; omega
  have hCSp4 : cs4.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hcs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp3
  have hCA0_4 : cs4.reg 10#5 = addr (a.validator + 48) := by
    rw [hcs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA0_3
  have hCA1_4 : cs4.reg 11#5 = e.cpu.reg 2#5 - 24#64 := by
    rw [hcs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA1_3
  have hCMem4_eq : cs4.mem = cs2.mem := by rw [hcs4_def, cpuPut_mem, cpuAdvance_mem, hCMem3_eq]
  -- Step 4 of c2: jalr ra, lo3(ra)
  obtain ⟨mc5, hcw4, hCB5, hCA5⟩ :=
    c2Step_4 mc4 cs4 c2Base hi3 lo3 hCB4 hCA4' hC2Win hC2Align hC2ImgRead (by simpa [hCMem4_eq] using hCMem2_c2) hCPc4 hCTarget4Mod
  obtain ⟨cs5, hcs5_our⟩ : ∃ cs5, cs5 = cpuStep cs4 (c2Inst4 lo3) := ⟨_, rfl⟩
  have hcs5_eq : cs5 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs4 (c2Inst4 lo3) := by
    rw [hcs5_our]; rfl
  have hCA5' : StateAgrees e.canRead mc5 cs5 := by rwa [← hcs5_eq] at hCA5
  have hcs5_def : cs5 = { cpuPut cs4 1#5 (cpuAdvance cs4 4).pc with
      pc := Sail.BitVec.update (cs4.reg 1#5 + lo3.signExtend 64) 0 0#1 } := by rw [hcs5_our]; rfl
  have hCPc5 : cs5.pc = c3Base := by
    rw [hcs5_def]; dsimp only; rw [sail_update_even _ hCTarget4Mod, hCTarget4]
  have hCRa5 : cs5.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_reg]
    simp only [show ((1#5 : Reg) = 0) = False from by decide, ↓reduceIte, cpuAdvance, hCPc4]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 12 + BitVec.ofNat 64 4 = BitVec.ofNat 64 16 from by decide]
  have hCSp5 : cs5.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp4
  have hCA0_5 : cs5.reg 10#5 = addr (a.validator + 48) := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA0_4
  have hCA1_5 : cs5.reg 11#5 = e.cpu.reg 2#5 - 24#64 := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA1_4
  have hCMem5_eq : cs5.mem = cs2.mem := by rw [hcs5_def, cpu_with_pc_mem, cpuPut_mem, hCMem4_eq]
  -- Step 0 of c3: lbu a2, 0(a0)
  have hC3ReadVal48 : e.canRead (addr (a.validator + 48)) 1 = true :=
    hadmBase.readPerm _ (by
      change Within a.validator 128 (addr (a.validator + 48))
      unfold Within; have hf := hEnt.2.1; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hC3Win0 : RAMWindow (cs5.reg 10#5) 1 := by rw [hCA0_5]; exact hCR _ hC3ReadVal48
  have hC3Can0 : canReadSpan e.canRead (cs5.reg 10#5) 1 = true := by
    rw [hCA0_5]; apply canReadSpan_of; intro j hj; have hj0 : j = 0 := by omega
    simpa [hj0, BitVec.add_zero] using hC3ReadVal48
  obtain ⟨mc6, hcw5, hCB6, hCA6⟩ :=
    c3Step_0 mc5 cs5 c3Base hCB5 hCA5' hC3Win hC3Align hC3ImgRead (by simpa [hCMem5_eq] using hCMem2_c3)
      (by simpa [BitVec.add_zero] using hCPc5) hC3Win0 hC3Can0
  obtain ⟨cs6, hcs6_our⟩ : ∃ cs6, cs6 = cpuStep cs5 c3Inst0 := ⟨_, rfl⟩
  have hcs6_eq : cs6 = Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs5 c3Inst0 := by
    rw [hcs6_our]; rfl
  have hCA6' : StateAgrees e.canRead mc6 cs6 := by rwa [← hcs6_eq] at hCA6
  have hcs6_def : cs6 = cpuPut (cpuAdvance cs5 4) 12#5 ((cs5.mem (cs5.reg 10#5)).zeroExtend 64) := by
    rw [hcs6_our]; rfl
  have hCPc6 : cs6.pc = c3Base + BitVec.ofNat 64 4 := by
    rw [hcs6_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc5, ↓reduceIte]
  have hCRa6 : cs6.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by
    rw [hcs6_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCRa5
  have hCSp6 : cs6.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hcs6_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp5
  have hCA1_6 : cs6.reg 11#5 = e.cpu.reg 2#5 - 24#64 := by
    rw [hcs6_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA1_5
  have hVal48_mem : cs5.mem (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
    rw [hCMem5_eq]; apply hCMem2_nonstk
    exact fun h => (hadmBase.stackApart _ h).2.1 (by
      change Within a.validator 128 (addr (a.validator + 48))
      unfold Within; have hf := hEnt.2.1; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hCA2_6 : cs6.reg 12#5 = (m (addr (a.validator + 48))).zeroExtend 64 := by
    rw [hcs6_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hCA0_5, hVal48_mem]
  have hCMem6_eq : cs6.mem = cs2.mem := by rw [hcs6_def, cpuPut_mem, cpuAdvance_mem, hCMem5_eq]
  -- Step 1 of c3: c.addi a2, -2
  obtain ⟨mc7, hcw6, hCB7, hCA7⟩ :=
    c3Step_1 mc6 cs6 c3Base hCB6 hCA6' hC3Win hC3Align hC3ImgRead (by simpa [hCMem6_eq] using hCMem2_c3) hCPc6
  obtain ⟨cs7, hcs7_our⟩ : ∃ cs7, cs7 = cpuStep cs6 c3Inst1 := ⟨_, rfl⟩
  have hcs7_eq : cs7 = Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs6 c3Inst1 := by
    rw [hcs7_our]; rfl
  have hCA7' : StateAgrees e.canRead mc7 cs7 := by rwa [← hcs7_eq] at hCA7
  have hcs7_def : cs7 = cpuPut (cpuAdvance cs6 2) 12#5 (cs6.reg 12#5 + (0x3e#6 : BitVec 6).signExtend 64) := by
    rw [hcs7_our]; rfl
  have hCPc7 : cs7.pc = c3Base + BitVec.ofNat 64 6 := by
    rw [hcs7_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc6, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 4 + BitVec.ofNat 64 2 = BitVec.ofNat 64 6 from by decide]
  have hCRa7 : cs7.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by
    rw [hcs7_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCRa6
  have hCSp7 : cs7.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hcs7_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp6
  have hCA1_7 : cs7.reg 11#5 = e.cpu.reg 2#5 - 24#64 := by
    rw [hcs7_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA1_6
  have hCA2_7 : cs7.reg 12#5 = (m (addr (a.validator + 48))).zeroExtend 64 + (0x3e#6 : BitVec 6).signExtend 64 := by
    rw [hcs7_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hCA2_6]
  have hCMem7_eq : cs7.mem = cs2.mem := by rw [hcs7_def, cpuPut_mem, cpuAdvance_mem, hCMem6_eq]
  -- Step 2 of c3: sltiu a2, a2, 1
  obtain ⟨mc8, hcw7, hCB8, hCA8⟩ :=
    c3Step_2 mc7 cs7 c3Base hCB7 hCA7' hC3Win hC3Align hC3ImgRead (by simpa [hCMem7_eq] using hCMem2_c3) hCPc7
  obtain ⟨cs8, hcs8_our⟩ : ∃ cs8, cs8 = cpuStep cs7 c3Inst2 := ⟨_, rfl⟩
  have hcs8_eq : cs8 = Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs7 c3Inst2 := by
    rw [hcs8_our]; rfl
  have hCA8' : StateAgrees e.canRead mc8 cs8 := by rwa [← hcs8_eq] at hCA8
  have hcs8_def : cs8 = cpuPut (cpuAdvance cs7 4) 12#5 (if (cs7.reg 12#5).toNat < 1 then 1#64 else 0#64) := by
    rw [hcs8_our]; rfl
  have hCPc8 : cs8.pc = c3Base + BitVec.ofNat 64 10 := by
    rw [hcs8_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc7, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 6 + BitVec.ofNat 64 4 = BitVec.ofNat 64 10 from by decide]
  have hCA1_8 : cs8.reg 11#5 = e.cpu.reg 2#5 - 24#64 := by
    rw [hcs8_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA1_7
  have hCSp8 : cs8.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hcs8_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp7
  have hCRa8 : cs8.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by
    rw [hcs8_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCRa7
  have hCA2_8 : cs8.reg 12#5 =
      (if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ then 1#64 else 0#64) := by
    rw [hcs8_def, cpuPut_reg, ite_eq_right (by decide : (12#5 : Reg) ≠ 0)]
    simp only [↓reduceIte, hCA2_7, HasCompoundingWithdrawalCredential.hasCompoundingBool_eq]
    by_cases h02 : m (addr (a.validator + 48)) = 0x02#8
    · rw [h02]; decide
    · have hnlt : ¬((m (addr (a.validator + 48))).zeroExtend 64 + (0x3e#6 : BitVec 6).signExtend 64).toNat < 1 :=
        mt (bv8_sub2_lt1_iff _).mp h02
      simp only [eq_false hnlt, decide_eq_false h02, ↓reduceIte]; decide
  have hCMem8_eq : cs8.mem = cs2.mem := by rw [hcs8_def, cpuPut_mem, cpuAdvance_mem, hCMem7_eq]
  -- Step 3 of c3: c.sd a2, 0(a1) -> writes tmpOut
  have hTmpSubStack : ∀ p, Within (cs8.reg 11#5).toNat 8 p → stack e p := by
    intro p hp; rw [hCA1_8] at hp
    exact hFrameSubStack (off := 24) (len := 8) (by omega) p (by
      rw [hSp24_nat] at hp
      simpa [show (e.cpu.reg 2#5).toNat - 48 + 24 = (e.cpu.reg 2#5).toNat - 24 by omega] using hp)
  have hC3OutWin : RAMWindow (cs8.reg 11#5) 8 := by
    rw [hCA1_8]
    rw [show e.cpu.reg 2#5 - 24#64 = addr (e.cpu.reg 2#5 - 24#64).toNat from
      (BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])).symm]
    apply ramWindow_of_canRead8 e.canRead hCR (by unfold Fits; rw [hSp24_nat]; omega)
    intro j hj
    have hst : stack e (e.cpu.reg 2#5 - 24#64 + BitVec.ofNat 64 j) := by
      apply hFrameSubStack (off := 24) (len := 8) (by omega); unfold Within
      rw [BitVec.toNat_add, hSp24_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    exact (hadmBase.stackPerm _ (by rwa [show addr (e.cpu.reg 2#5 - 24#64).toNat = e.cpu.reg 2#5 - 24#64 from
      BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])])).1
  have hC3OutAlign : (cs8.reg 11#5).toNat % 8 = 0 := by rw [hCA1_8, hSp24_nat]; omega
  obtain ⟨mc9, hcw8, hCB9, hCA9⟩ :=
    c3Step_3 mc8 cs8 c3Base hCB8 hCA8' hC3Win hC3Align hC3ImgRead (by simpa [hCMem8_eq] using hCMem2_c3) hCPc8 hC3OutWin hC3OutAlign
  obtain ⟨cs9, hcs9_our⟩ : ∃ cs9, cs9 = cpuStep cs8 c3Inst3 := ⟨_, rfl⟩
  have hcs9_eq : cs9 = Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs8 c3Inst3 := by
    rw [hcs9_our]; rfl
  have hCA9' : StateAgrees e.canRead mc9 cs9 := by rwa [← hcs9_eq] at hCA9
  have hcs9_def : cs9 = { cpuAdvance cs8 2 with mem := store64Mem cs8.mem (cs8.reg 11#5) (cs8.reg 12#5) } := by
    rw [hcs9_our]; rfl
  have hCPc9 : cs9.pc = c3Base + BitVec.ofNat 64 12 := by
    rw [hcs9_def]; simp only [cpuAdvance, hCPc8]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 10 + BitVec.ofNat 64 2 = BitVec.ofNat 64 12 from by decide]
  have hCRa9 : cs9.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by rw [hcs9_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hCRa8
  have hCSp9 : cs9.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hcs9_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hCSp8
  have hCMem9_c3 : ∀ i < 16, cs9.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec := by
    intro i hi'; rw [hcs9_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC3OutWin.noWrap _ (fun hw => (hC3Props _ (by
      unfold Within
      have hnat : (c3Base + BitVec.ofNat 64 i).toNat = c3Base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by have := hC3Win.noWrap; omega)]
      rw [hnat]; omega)).2.1 (hTmpSubStack _ hw))]
    rw [hCMem8_eq]; exact hCMem2_c3 i hi'
  have hCMem9_c2 : ∀ i < 22, cs9.mem (c2Base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i := by
    intro i hi'; rw [hcs9_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC3OutWin.noWrap _ (fun hw => (hC2Props _ (by
      unfold Within
      have hnat : (c2Base + BitVec.ofNat 64 i).toNat = c2Base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by have := hC2Win.noWrap; omega)]
      rw [hnat]; omega)).2.1 (hTmpSubStack _ hw))]
    rw [hCMem8_eq]; exact hCMem2_c2 i hi'
  have hCMem9_caller : ∀ i < 52, cs9.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := by
    intro i hi'; rw [hcs9_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC3OutWin.noWrap _ (fun hw =>
      hadmBase.stackApart _ (hTmpSubStack _ hw) |>.1 (by
        unfold image Within
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        have hsz : bytes0.size = 52 := rfl
        rw [hnat, hfix.1, hsz]; omega))]
    rw [hCMem8_eq]; exact hCMem2_caller i hi'
  have hCMem9_sp48 : ∀ j < 8, cs9.mem (cs1.reg 2#5 + BitVec.ofNat 64 j) = (e.base + BitVec.ofNat 64 16).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hcs9_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC3OutWin.noWrap _ (fun hw => by
      rw [hCA1_8] at hw; unfold Within at hw
      have hnat : (cs1.reg 2#5 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 48 + j := by
        rw [BitVec.toNat_add, hCSp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      rw [hnat, hSp24_nat] at hw; omega)]
    rw [hCMem8_eq]; exact hCMem2_sp48 j hj
  have hCMem9_out : ∀ j < 8, cs9.mem (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hcs9_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC3OutWin.noWrap _ (fun hw => by
      rw [hCA1_8] at hw; unfold Within at hw
      have hnat : (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 32 + j := by
        rw [BitVec.toNat_add, hSp32_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      rw [hnat, hSp24_nat] at hw; omega)]
    rw [hCMem8_eq]; exact hCMem2_out j hj
  have hCMem9_ra : ∀ j < 8, cs9.mem (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hcs9_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC3OutWin.noWrap _ (fun hw => by
      rw [hCA1_8] at hw; unfold Within at hw
      have hnat : (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
        rw [BitVec.toNat_add, BitVec.toNat_sub_of_le h16le, show (16#64 : BitVec 64).toNat = 16 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      rw [hnat, hSp24_nat] at hw; omega)]
    rw [hCMem8_eq]; exact hCMem2_ra j hj
  have hCMem9_nonstk : ∀ p, ¬stack e p → cs9.mem p = m p := by
    intro p hns; rw [hcs9_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC3OutWin.noWrap _ (fun hw => hns (hTmpSubStack _ hw))]
    rw [hCMem8_eq]; exact hCMem2_nonstk p hns
  have hCMem9_tmp : read64Mem cs9.mem (e.cpu.reg 2#5 - 24#64) =
      (if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ then 1#64 else 0#64) := by
    apply read64Mem_of_bytes; intro j hj
    rw [hcs9_def]; dsimp only
    have hfit : Fits (cs8.reg 11#5).toNat 8 := hC3OutWin.noWrap
    have hsc : addr (cs8.reg 11#5).toNat = cs8.reg 11#5 :=
      BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have haddr : e.cpu.reg 2#5 - 24#64 + BitVec.ofNat 64 j = addr ((cs8.reg 11#5).toNat + j) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hCA1_8, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    have hst : store64Mem _ _ _ _ = _ := Lantern.Proofs.RISCV64.SailData.Mem.store64Mem_byte cs8.mem (cs8.reg 11#5).toNat (cs8.reg 12#5) hfit j hj
    rw [hsc] at hst; rw [haddr, hst, hCA2_8]
  -- Step 4 of c3: c.li a0, 0
  obtain ⟨mc10, hcw9, hCB10, hCA10⟩ :=
    c3Step_4 mc9 cs9 c3Base hCB9 hCA9' hC3Win hC3Align hC3ImgRead hCMem9_c3 hCPc9
  obtain ⟨cs10, hcs10_our⟩ : ∃ cs10, cs10 = cpuStep cs9 c3Inst4 := ⟨_, rfl⟩
  have hcs10_eq : cs10 = Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs9 c3Inst4 := by
    rw [hcs10_our]; rfl
  have hCA10' : StateAgrees e.canRead mc10 cs10 := by rwa [← hcs10_eq] at hCA10
  have hcs10_def : cs10 = cpuPut (cpuAdvance cs9 2) 10#5 0#64 := by rw [hcs10_our]; rfl
  have hCPc10 : cs10.pc = c3Base + BitVec.ofNat 64 14 := by
    rw [hcs10_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc9, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 12 + BitVec.ofNat 64 2 = BitVec.ofNat 64 14 from by decide]
  have hCRa10 : cs10.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by
    rw [hcs10_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCRa9
  have hCSp10 : cs10.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hcs10_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp9
  have hCMem10_eq : cs10.mem = cs9.mem := by rw [hcs10_def, cpuPut_mem, cpuAdvance_mem]
  -- Step 5 of c3: c.jr ra
  have hCRa10_2 : (cs10.reg 1#5).toNat % 2 = 0 := by
    rw [hCRa10, BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (a := c2Base.toNat + 16) (b := 2 ^ 64) (by have := hC2Win.noWrap; omega)]
    omega
  obtain ⟨mc11, hcw10, hCB11, hCA11⟩ :=
    c3Step_5 mc10 cs10 c3Base hCB10 hCA10' hC3Win hC3Align hC3ImgRead (by simpa [hCMem10_eq] using hCMem9_c3) hCPc10 hCRa10_2
  obtain ⟨cs11, hcs11_our⟩ : ∃ cs11, cs11 = cpuStep cs10 c3Inst5 := ⟨_, rfl⟩
  have hcs11_eq : cs11 = Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs10 c3Inst5 := by
    rw [hcs11_our]; rfl
  have hCA11' : StateAgrees e.canRead mc11 cs11 := by rwa [← hcs11_eq] at hCA11
  have hcs11_def : cs11 = { cs10 with pc := cs10.reg 1#5 } := by rw [hcs11_our]; rfl
  have hCPc11 : cs11.pc = c2Base + BitVec.ofNat 64 16 := by rw [hcs11_def]; exact hCRa10
  have hCSp11 : cs11.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hcs11_def]; exact hCSp10
  have hCMem11_eq : cs11.mem = cs9.mem := by rw [hcs11_def]; exact hCMem10_eq
  -- Step 5 of c2: c.ldsp ra, 0(sp)
  have hCSp11_win : RAMWindow (cs11.reg 2#5) 8 := by rw [hCSp11, ← hCSp1]; exact hC1Win
  have hCSp11_align : (cs11.reg 2#5).toNat % 8 = 0 := by rw [hCSp11, ← hCSp1]; exact hC1Align
  have hCSp11_span : canReadSpan e.canRead (cs11.reg 2#5) 8 = true := by
    rw [hCSp11, ← hCSp1]
    apply canReadSpan_of; intro j hj
    exact (hadmBase.stackPerm _ (hStack48_sub _ (by
      unfold Within
      have hnat : (cs1.reg 2#5 + BitVec.ofNat 64 j).toNat = (cs1.reg 2#5).toNat + j := by
        rw [BitVec.toNat_add, hCSp1_nat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      rw [hnat]; omega))).1
  obtain ⟨mc12, hcw11, hCB12, hCA12⟩ :=
    c2Step_5 mc11 cs11 c2Base hi3 lo3 hCB11 hCA11' hC2Win hC2Align hC2ImgRead (by simpa [hCMem11_eq] using hCMem9_c2)
      hCPc11 hCSp11_win hCSp11_align hCSp11_span
  obtain ⟨cs12, hcs12_our⟩ : ∃ cs12, cs12 = cpuStep cs11 c2Inst5 := ⟨_, rfl⟩
  have hcs12_eq : cs12 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs11 c2Inst5 := by
    rw [hcs12_our]; rfl
  have hCA12' : StateAgrees e.canRead mc12 cs12 := by rwa [← hcs12_eq] at hCA12
  have hcs12_def : cs12 = cpuPut (cpuAdvance cs11 2) 1#5 (read64Mem cs11.mem (cs11.reg 2#5)) := by
    rw [hcs12_our]; rfl
  have hCPc12 : cs12.pc = c2Base + BitVec.ofNat 64 18 := by
    rw [hcs12_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc11, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 16 + BitVec.ofNat 64 2 = BitVec.ofNat 64 18 from by decide]
  have hCRa12 : cs12.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
    rw [hcs12_def, cpuPut_reg]; simp only [↓reduceIte, hCSp11, ← hCSp1, hCMem11_eq]
    exact read64Mem_of_bytes hCMem9_sp48
  have hCSp12 : cs12.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hcs12_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp11
  have hCMem12_eq : cs12.mem = cs9.mem := by rw [hcs12_def, cpuPut_mem, cpuAdvance_mem, hCMem11_eq]
  -- Step 6 of c2: c.addi sp, 16
  obtain ⟨mc13, hcw12, hCB13, hCA13⟩ :=
    c2Step_6 mc12 cs12 c2Base hi3 lo3 hCB12 hCA12' hC2Win hC2Align hC2ImgRead (by simpa [hCMem12_eq] using hCMem9_c2) hCPc12
  obtain ⟨cs13, hcs13_our⟩ : ∃ cs13, cs13 = cpuStep cs12 c2Inst6 := ⟨_, rfl⟩
  have hcs13_eq : cs13 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs12 c2Inst6 := by
    rw [hcs13_our]; rfl
  have hCA13' : StateAgrees e.canRead mc13 cs13 := by rwa [← hcs13_eq] at hCA13
  have hcs13_def : cs13 = cpuPut (cpuAdvance cs12 2) 2#5 (cs12.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) := by
    rw [hcs13_our]; rfl
  have hCPc13 : cs13.pc = c2Base + BitVec.ofNat 64 20 := by
    rw [hcs13_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc12, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 18 + BitVec.ofNat 64 2 = BitVec.ofNat 64 20 from by decide]
  have hCRa13 : cs13.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
    rw [hcs13_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCRa12
  have hCSp13 : cs13.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hcs13_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hCSp12]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hSp48_nat, hSp32_nat,
      show ((0x10#6 : BitVec 6).signExtend 64 : BitVec 64) = 16#64 from by decide,
      show (16#64 : BitVec 64).toNat = 16 from rfl]
    omega
  have hCMem13_eq : cs13.mem = cs9.mem := by rw [hcs13_def, cpuPut_mem, cpuAdvance_mem, hCMem12_eq]
  -- Step 7 of c2: c.jr ra
  have hCRa13_2 : (cs13.reg 1#5).toNat % 2 = 0 := by
    rw [hCRa13, BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (a := e.base.toNat + 16) (b := 2 ^ 64) (by omega)]
    omega
  obtain ⟨f2Sail, hcw13, hCBF2, hCAF2⟩ :=
    c2Step_7 mc13 cs13 c2Base hi3 lo3 hCB13 hCA13' hC2Win hC2Align hC2ImgRead hC2Pad22 hC2Pad23
      (by simpa [hCMem13_eq] using hCMem9_c2) hCPc13 hCRa13_2
  obtain ⟨f2Cpu, hf2_our⟩ : ∃ f2Cpu, f2Cpu = cpuStep cs13 c2Inst7 := ⟨_, rfl⟩
  have hf2_eq : f2Cpu = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs13 c2Inst7 := by
    rw [hf2_our]; rfl
  have hCAF2' : StateAgrees e.canRead f2Sail f2Cpu := by rwa [← hf2_eq] at hCAF2
  have hf2_def : f2Cpu = { cs13 with pc := cs13.reg 1#5 } := by rw [hf2_our]; rfl
  have hPcF2 : f2Cpu.pc = e.base + BitVec.ofNat 64 16 := by rw [hf2_def]; exact hCRa13
  have hSpF2 : f2Cpu.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by rw [hf2_def]; exact hCSp13
  have hMemF2_eq : f2Cpu.mem = cs9.mem := by rw [hf2_def]; exact hCMem13_eq
  have hPresF2 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → f2Cpu.reg (BitVec.ofNat 5 r) = sInit.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    obtain ⟨hn0, hn1, hn2, hn10, _hn11, hn12, _hn13⟩ := lp64d_preserved_ne r hr hne2
    rw [hf2_def, cpu_with_pc_reg, hcs13_def, cpuPut_reg_ne _ hn0 hn2, cpuAdvance_reg,
      hcs12_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg,
      hcs11_def, cpu_with_pc_reg, hcs10_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg,
      hcs9_def, cpu_with_mem_reg, cpuAdvance_reg,
      hcs8_def, cpuPut_reg_ne _ hn0 hn12, cpuAdvance_reg,
      hcs7_def, cpuPut_reg_ne _ hn0 hn12, cpuAdvance_reg,
      hcs6_def, cpuPut_reg_ne _ hn0 hn12, cpuAdvance_reg,
      hcs5_def, cpu_with_pc_reg, cpuPut_reg_ne _ hn0 hn1,
      hcs4_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg,
      hcs3_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg,
      hcs2_def, cpu_with_mem_reg, cpuAdvance_reg,
      hcs1_def, cpuPut_reg_ne _ hn0 hn2, cpuAdvance_reg]
  let evs2 : List Event :=
    [mkEvent sInit c2Inst0, mkEvent cs1 c2Inst1, mkEvent cs2 c2Inst2, mkEvent cs3 (c2Inst3 hi3),
     mkEvent cs4 (c2Inst4 lo3), mkEvent cs5 c3Inst0, mkEvent cs6 c3Inst1, mkEvent cs7 c3Inst2,
     mkEvent cs8 c3Inst3, mkEvent cs9 c3Inst4, mkEvent cs10 c3Inst5, mkEvent cs11 c2Inst5,
     mkEvent cs12 c2Inst6, mkEvent cs13 c2Inst7]
  have hWalk2 : ∀ fSail fCpu evsTail, SailDWalk e.canRead 0 f2Sail f2Cpu fSail fCpu evsTail →
      SailDWalk e.canRead 1 mInit sInit fSail fCpu (evs2 ++ evsTail) := by
    intro fSail fCpu evsTail hTail
    have hw13 := SailDWalk.ret (m := mc13) (s := cs13) (s1 := f2Cpu) rfl hcw13 hf2_our hCAF2' hTail
    have hw12 := SailDWalk.step (m := mc12) (s := cs12) (s1 := cs13) rfl rfl hcw12 hcs13_our hCA13' hw13
    have hw11 := SailDWalk.step (m := mc11) (s := cs11) (s1 := cs12) rfl rfl hcw11 hcs12_our hCA12' hw12
    have hw10 := SailDWalk.ret (m := mc10) (s := cs10) (s1 := cs11) rfl hcw10 hcs11_our hCA11' hw11
    have hw9  := SailDWalk.step (m := mc9)  (s := cs9)  (s1 := cs10) rfl rfl hcw9  hcs10_our hCA10' hw10
    have hw8  := SailDWalk.step (m := mc8)  (s := cs8)  (s1 := cs9)  rfl rfl hcw8  hcs9_our  hCA9'  hw9
    have hw7  := SailDWalk.step (m := mc7)  (s := cs7)  (s1 := cs8)  rfl rfl hcw7  hcs8_our  hCA8'  hw8
    have hw6  := SailDWalk.step (m := mc6)  (s := cs6)  (s1 := cs7)  rfl rfl hcw6  hcs7_our  hCA7'  hw7
    have hw5  := SailDWalk.step (m := mc5)  (s := cs5)  (s1 := cs6)  rfl rfl hcw5  hcs6_our  hCA6'  hw6
    have hw4  := SailDWalk.call (m := mc4)  (s := cs4)  (s1 := cs5)  rfl hcw4  hcs5_our  hCA5'  hw5
    have hw3  := SailDWalk.step (m := mc3)  (s := cs3)  (s1 := cs4)  rfl rfl hcw3  hcs4_our  hCA4'  hw4
    have hw2  := SailDWalk.step (m := mc2)  (s := cs2)  (s1 := cs3)  rfl rfl hcw2  hcs3_our  hCA3'  hw3
    have hw1  := SailDWalk.step (m := mc1)  (s := cs1)  (s1 := cs2)  rfl rfl hcw1  hcs2_our  hCA2'  hw2
    exact SailDWalk.step (m := mInit) (s := sInit) (s1 := cs1) rfl rfl hcw0 hcs1_our hCA1' hw1
  have hStk2 : ∀ ev ∈ evs2, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48 := by
    intro ev hev
    have hsp32 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 32#64)).toNat = 32 := by
      have := addr_sub_sub32 (e.cpu.reg 2#5)
      rw [this]; decide
    have hsp48 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 48#64)).toNat = 48 := by
      have := addr_sub_sub48 (e.cpu.reg 2#5)
      rw [this]; decide
    simp only [evs2, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (mkEvent sInit c2Inst0).sp = e.cpu.reg 2#5 - 32#64 from hSpInit, hsp32]; omega
    · rw [show (mkEvent cs1 c2Inst1).sp = e.cpu.reg 2#5 - 48#64 from hCSp1, hsp48]; omega
    · rw [show (mkEvent cs2 c2Inst2).sp = e.cpu.reg 2#5 - 48#64 from hCSp2, hsp48]; omega
    · rw [show (mkEvent cs3 (c2Inst3 hi3)).sp = e.cpu.reg 2#5 - 48#64 from hCSp3, hsp48]; omega
    · rw [show (mkEvent cs4 (c2Inst4 lo3)).sp = e.cpu.reg 2#5 - 48#64 from hCSp4, hsp48]; omega
    · rw [show (mkEvent cs5 c3Inst0).sp = e.cpu.reg 2#5 - 48#64 from hCSp5, hsp48]; omega
    · rw [show (mkEvent cs6 c3Inst1).sp = e.cpu.reg 2#5 - 48#64 from hCSp6, hsp48]; omega
    · rw [show (mkEvent cs7 c3Inst2).sp = e.cpu.reg 2#5 - 48#64 from hCSp7, hsp48]; omega
    · rw [show (mkEvent cs8 c3Inst3).sp = e.cpu.reg 2#5 - 48#64 from hCSp8, hsp48]; omega
    · rw [show (mkEvent cs9 c3Inst4).sp = e.cpu.reg 2#5 - 48#64 from hCSp9, hsp48]; omega
    · rw [show (mkEvent cs10 c3Inst5).sp = e.cpu.reg 2#5 - 48#64 from hCSp10, hsp48]; omega
    · rw [show (mkEvent cs11 c2Inst5).sp = e.cpu.reg 2#5 - 48#64 from hCSp11, hsp48]; omega
    · rw [show (mkEvent cs12 c2Inst6).sp = e.cpu.reg 2#5 - 48#64 from hCSp12, hsp48]; omega
    · rw [show (mkEvent cs13 c2Inst7).sp = e.cpu.reg 2#5 - 32#64 from hCSp13, hsp32]; omega
  have hStkFilt : ∀ p0 : Addr, (∀ k < 8, stack e (p0 + BitVec.ofNat 64 k)) →
      ((List.range 8).map (fun k => p0 + BitVec.ofNat 64 k)).filter (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    intro p0 hp0; rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩; simp [hp0 k hk]
  have hStk_cs1_0 : ∀ k < 8, stack e (cs1.reg 2#5 + BitVec.ofNat 64 k) := fun k hk => hStack48_sub _ (by
    unfold Within; rw [BitVec.toNat_add, hCSp1_nat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
  have hStk_cs11_0 : ∀ k < 8, stack e (cs11.reg 2#5 + BitVec.ofNat 64 k) := by
    rw [hCSp11, ← hCSp1]; exact hStk_cs1_0
  have hStk_cs8_0 : ∀ k < 8, stack e (cs8.reg 11#5 + BitVec.ofNat 64 k) := fun k hk => hTmpSubStack _ (by
    unfold Within; rw [hCA1_8]
    rw [BitVec.toNat_add, hSp24_nat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
  have hReads2 : dataBytes e false evs2 =
      [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (image e p)) := by
    have hmk_c2_1 : mkEvent cs1 c2Inst1 = ⟨cs1.pc, cs1.reg 2#5, [⟨true, cs1.reg 2#5, 8⟩], none⟩ := rfl
    have hmk_c3_0 : mkEvent cs5 c3Inst0 = ⟨cs5.pc, cs5.reg 2#5, [⟨false, cs5.reg 10#5, 1⟩], none⟩ := rfl
    have hmk_c3_3 : mkEvent cs8 c3Inst3 = ⟨cs8.pc, cs8.reg 2#5, [⟨true, cs8.reg 11#5, 8⟩], none⟩ := rfl
    have hmk_c2_5 : mkEvent cs11 c2Inst5 = ⟨cs11.pc, cs11.reg 2#5, [⟨false, cs11.reg 2#5, 8⟩], none⟩ := rfl
    dsimp only [evs2, dataBytes]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hmk_c2_1, hmk_c3_0, hmk_c3_3, hmk_c2_5]
    simp (config := {decide := true}) only [mkEvent, dataAccessesAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
      List.filter_cons, List.filter_nil, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte,
      DataAccess.addresses, List.flatMap_cons, List.flatMap_nil, List.filter_append]
    rw [hStkFilt _ hStk_cs11_0, hCA0_5]
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.append_nil,
      List.filter_cons, List.filter_nil]
  have hWrites2 : dataBytes e true evs2 = [] := by
    have hmk_c2_1 : mkEvent cs1 c2Inst1 = ⟨cs1.pc, cs1.reg 2#5, [⟨true, cs1.reg 2#5, 8⟩], none⟩ := rfl
    have hmk_c3_0 : mkEvent cs5 c3Inst0 = ⟨cs5.pc, cs5.reg 2#5, [⟨false, cs5.reg 10#5, 1⟩], none⟩ := rfl
    have hmk_c3_3 : mkEvent cs8 c3Inst3 = ⟨cs8.pc, cs8.reg 2#5, [⟨true, cs8.reg 11#5, 8⟩], none⟩ := rfl
    have hmk_c2_5 : mkEvent cs11 c2Inst5 = ⟨cs11.pc, cs11.reg 2#5, [⟨false, cs11.reg 2#5, 8⟩], none⟩ := rfl
    dsimp only [evs2, dataBytes]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hmk_c2_1, hmk_c3_0, hmk_c3_3, hmk_c2_5]
    simp (config := {decide := true}) only [mkEvent, dataAccessesAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
      List.filter_cons, List.filter_nil, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte,
      DataAccess.addresses, List.flatMap_cons, List.flatMap_nil, List.filter_append]
    rw [hStkFilt _ hStk_cs1_0, hStkFilt _ hStk_cs8_0]; rfl
  have hCalls2 : calls e evs2 = ["lantern_is_compounding_withdrawal_credential"] := by
    have hTc3 : Sail.BitVec.update (cs4.reg 1#5 + lo3.signExtend 64) 0 0#1 = c3Base := by
      rw [sail_update_even _ hCTarget4Mod, hCTarget4]
    dsimp only [evs2]
    dsimp only [c2Inst0, c2Inst1, c2Inst2, c2Inst3, c2Inst4, c2Inst5, c2Inst6, c2Inst7,
      c3Inst0, c3Inst1, c3Inst2, c3Inst3, c3Inst4, c3Inst5]
    simp only [calls, mkEvent, targetAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt,
      List.filterMap_cons, List.filterMap_nil, Option.map_none, Option.map_some, hTc3, hName3]
  refine ⟨f2Sail, f2Cpu, evs2, hWalk2, hCBF2, hCAF2', rfl, hStk2, hReads2, hWrites2, hCalls2,
    hPcF2, hSpF2, hPresF2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMemF2_eq]; exact hCMem9_tmp
  · intro j hj; rw [hMemF2_eq]; exact hCMem9_out j hj
  · intro j hj; rw [hMemF2_eq]; exact hCMem9_ra j hj
  · intro i hi'; rw [hMemF2_eq]; exact hCMem9_caller i hi'
  · intro p hns; rw [hMemF2_eq]; exact hCMem9_nonstk p hns

private theorem eval_post_merge (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e) (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (mM : SailMachine) (sM : CPU) (hi : BitVec 20) (lo : BitVec 12)
    (hBoardM : ScalarBoard mM) (hAgreeM : StateAgrees e.canRead mM sM)
    (hPlaced : RAMWindow e.base 52) (hBase4 : e.base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within e.base.toNat 52 p → e.canRead p 1 = true)
    (hMemM_code : ∀ i < 52, sM.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPcM : sM.pc = e.base + BitVec.ofNat 64 40)
    (hSpM : sM.reg 2#5 = e.cpu.reg 2#5 - 32#64)
    (hA3_M : sM.reg 13#5 = BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator))
    (hMemM_out : ∀ j < 8, sM.mem (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8)
    (hMemM_ra : ∀ j < 8, sM.mem (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8)
    (hMemM_nonstk : ∀ p, ¬stack e p → sM.mem p = m p)
    (hPresM : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sM.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ fSail fCpu evsTail,
      SailDWalk e.canRead 0 mM sM fSail fCpu evsTail ∧
      evsTail.length = 6 ∧
      (∀ ev ∈ evsTail, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) ∧
      dataBytes e false evsTail = [] ∧
      dataBytes e true evsTail = (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ∧
      calls e evsTail = [] ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      fCpu.reg 10#5 = 0#64 ∧
      HoldsU64 fCpu.mem a.out (maxEffectiveBalance a.preset m a.validator) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → fCpu.mem p = m p) := by
  have hCR : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := hfix.2.2.2.2.2.1
  have hStackBound : e.bound = 48 := by simpa [spec] using hadmBase.stackBound
  have hSp48 : 48 ≤ (e.cpu.reg 2#5).toNat := by
    have hr := hadmBase.stackRAM
    have hsb : spec.stackBound .riscv64 m a = 48 := rfl
    rw [hsb] at hr
    have h2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    omega
  have hSpLt : (e.cpu.reg 2#5).toNat < 2 ^ 64 := BitVec.isLt _
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := by
    simpa [show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl] using hadmBase.spAligned
  have h32le : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have h16le : (16#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hSp32_nat : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32 := by
    rw [BitVec.toNat_sub_of_le h32le]; rfl
  have hSp16_nat : (e.cpu.reg 2#5 - 16#64).toNat = (e.cpu.reg 2#5).toNat - 16 := by
    rw [BitVec.toNat_sub_of_le h16le]; rfl
  have hBaseNoWrap : e.base.toNat + 52 ≤ 2 ^ 64 := hPlaced.noWrap
  have hFrameSubStack : ∀ {off len : Nat}, off + len ≤ 48 →
      ∀ p, Within ((e.cpu.reg 2#5).toNat - 48 + off) len p → stack e p := by
    intro off len hle p hp
    unfold Within at hp; unfold stack
    rw [show (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat from rfl, hStackBound]; omega
  -- Step +40: c.ldsp a1, 0(sp)
  have hWin32 : RAMWindow (sM.reg 2#5) 8 := by
    rw [hSpM]
    rw [show e.cpu.reg 2#5 - 32#64 = addr (e.cpu.reg 2#5 - 32#64).toNat from
      (BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])).symm]
    apply ramWindow_of_canRead8 e.canRead hCR (by unfold Fits; rw [hSp32_nat]; omega)
    intro j hj
    have hst : stack e (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 j) :=
      hFrameSubStack (off := 16) (len := 8) (by omega) _ (by
        unfold Within; rw [BitVec.toNat_add, hSp32_nat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
    exact (hadmBase.stackPerm _ (by rwa [show addr (e.cpu.reg 2#5 - 32#64).toNat = e.cpu.reg 2#5 - 32#64 from
      BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])])).1
  have hAlign32 : (sM.reg 2#5).toNat % 8 = 0 := by rw [hSpM, hSp32_nat]; omega
  have hSpan32 : canReadSpan e.canRead (sM.reg 2#5) 8 = true := by
    rw [hSpM]; apply canReadSpan_of; intro j hj
    exact (hadmBase.stackPerm _ (hFrameSubStack (off := 16) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, hSp32_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega))).1
  obtain ⟨m1, hw1, hB1, hA1⟩ :=
    step_ldsp_a1 mM sM e.base hi lo hBoardM hAgreeM hPlaced hBase4 hImgRead hMemM_code hPcM hWin32 hAlign32 hSpan32
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep sM inst_ldsp_a1 := ⟨_, rfl⟩
  have hA1' : StateAgrees e.canRead m1 s1 := hs1_eq ▸ hA1
  have hs1_def : s1 = cpuPut (cpuAdvance sM 2) 11#5 (read64Mem sM.mem (sM.reg 2#5)) := by rw [hs1_eq]; rfl
  have hPc1 : s1.pc = e.base + BitVec.ofNat 64 42 := by
    rw [hs1_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPcM, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 40 + BitVec.ofNat 64 2 = BitVec.ofNat 64 42 from by decide]
  have hSp1 : s1.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSpM
  have hA1_1 : s1.reg 11#5 = addr a.out := by
    rw [hs1_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hSpM]
    exact read64Mem_of_bytes hMemM_out
  have hA3_1 : s1.reg 13#5 = BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator) := by
    rw [hs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA3_M
  have hMem1_eq : s1.mem = sM.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hPres1 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    obtain ⟨hn0, _, _, _, hn11, _, _⟩ := lp64d_preserved_ne r hr hne2
    rw [hs1_def, cpuPut_reg_ne _ hn0 hn11, cpuAdvance_reg]
    exact hPresM r hr hne2
  -- Step +42: c.sd a3, 0(a1)
  have hOutWin : RAMWindow (s1.reg 11#5) 8 := by
    rw [hA1_1]
    exact ramWindow_of_canRead8 e.canRead hCR hEnt.2.2.2.1 (fun j hj => (hadmBase.writePerm _ (by
      change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
      have hfit := hEnt.2.2.2.1; unfold Fits at hfit
      unfold Within; simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]; omega)).1)
  have hOutAlign : (s1.reg 11#5).toNat % 8 = 0 := by
    rw [hA1_1]; have hfit := hEnt.2.2.2.1; unfold Fits at hfit
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.out < 2 ^ 64 by omega)]; exact hEnt.2.2.1
  obtain ⟨m2, hw2, hB2, hA2⟩ :=
    step_sd m1 s1 e.base hi lo hB1 hA1' hPlaced hBase4 hImgRead (by simpa [hMem1_eq] using hMemM_code) hPc1 hOutWin hOutAlign
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 inst_sd := ⟨_, rfl⟩
  have hA2' : StateAgrees e.canRead m2 s2 := hs2_eq ▸ hA2
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 11#5) (s1.reg 13#5) } := by
    rw [hs2_eq]; rfl
  have hPc2 : s2.pc = e.base + BitVec.ofNat 64 44 := by
    rw [hs2_def]; simp only [cpuAdvance, hPc1]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 42 + BitVec.ofNat 64 2 = BitVec.ofNat 64 44 from by decide]
  have hSp2 : s2.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp1
  have hPres2 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hPres1 r hr hne2
  have hMem2_code : ∀ i < 52, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := by
    intro i hi'; rw [hs2_def]; dsimp only
    rw [store64Mem_outside _ _ _ hOutWin.noWrap _ (fun hw => by
      rw [hA1_1] at hw
      have hfit := hEnt.2.2.2.1; unfold Fits at hfit
      have hw' : Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
        unfold Within at hw ⊢; rwa [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw
      exact hadmBase.dataApart _ hw' (by
        unfold image Within
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        have hsz : bytes0.size = 52 := rfl
        rw [hnat, hfix.1, hsz]; omega))]
    rw [hMem1_eq]; exact hMemM_code i hi'
  have hMem2_ra : ∀ j < 8, s2.mem (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs2_def]; dsimp only
    rw [store64Mem_outside _ _ _ hOutWin.noWrap _ (fun hw => by
      rw [hA1_1] at hw
      have hfit := hEnt.2.2.2.1; unfold Fits at hfit
      have hw' : Within a.out 8 (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) := by
        unfold Within at hw ⊢; rwa [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw
      have hst : stack e (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) :=
        hFrameSubStack (off := 32) (len := 8) (by omega) _ (by
          unfold Within; rw [BitVec.toNat_add, hSp16_nat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
      exact (hadmBase.stackApart _ hst).2.2 hw')]
    rw [hMem1_eq]; exact hMemM_ra j hj
  have hMem2_holds : HoldsU64 s2.mem a.out (maxEffectiveBalance a.preset m a.validator) := by
    rw [hs2_def]; dsimp only; rw [hA1_1, hA3_1]
    have hlt := maxEffectiveBalance_lt a.preset m a.validator
    have hfit := hEnt.2.2.2.1
    have htonat : (BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator)).toNat =
        maxEffectiveBalance a.preset m a.validator := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    unfold HoldsU64
    have hU : u64At (store64Mem s1.mem (addr a.out) (BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator))) a.out =
        (BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator)).toNat :=
      u64At_store64Mem s1.mem a.out (BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator)) hfit
    exact ⟨hlt, hU.trans htonat⟩
  have hMem2_unchanged : ∀ p, ¬spec.writable m a p → ¬stack e p → s2.mem p = m p := by
    intro p hnw hns; rw [hs2_def]; dsimp only
    rw [store64Mem_outside _ _ _ hOutWin.noWrap _ (fun hw => by
      rw [hA1_1] at hw; apply hnw; change Within a.out 8 p
      unfold Within at hw ⊢; have hfit := hEnt.2.2.2.1; unfold Fits at hfit
      rwa [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw)]
    rw [hMem1_eq]; exact hMemM_nonstk p hns
  -- Step +44: c.li a0, 0
  obtain ⟨m3, hw3, hB3, hA3⟩ :=
    step_li m2 s2 e.base hi lo hB2 hA2' hPlaced hBase4 hImgRead hMem2_code hPc2
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 inst_li := ⟨_, rfl⟩
  have hA3' : StateAgrees e.canRead m3 s3 := hs3_eq ▸ hA3
  have hs3_def : s3 = cpuPut (cpuAdvance s2 2) 10#5 0#64 := by rw [hs3_eq]; rfl
  have hPc3 : s3.pc = e.base + BitVec.ofNat 64 46 := by
    rw [hs3_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc2, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 44 + BitVec.ofNat 64 2 = BitVec.ofNat 64 46 from by decide]
  have hSp3 : s3.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp2
  have hA0_3 : s3.reg 10#5 = 0#64 := by
    rw [hs3_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
  have hMem3_eq : s3.mem = s2.mem := by rw [hs3_def, cpuPut_mem, cpuAdvance_mem]
  have hPres3 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    obtain ⟨hn0, _, _, hn10, _, _, _⟩ := lp64d_preserved_ne r hr hne2
    rw [hs3_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg]
    exact hPres2 r hr hne2
  -- Step +46: c.ldsp ra, 16(sp)
  have hWin16 : RAMWindow (s3.reg 2#5 + 16#64) 8 := by
    rw [hSp3, addr_sub32_add16 (e.cpu.reg 2#5)]
    rw [show e.cpu.reg 2#5 - 16#64 = addr (e.cpu.reg 2#5 - 16#64).toNat from
      (BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])).symm]
    apply ramWindow_of_canRead8 e.canRead hCR (by unfold Fits; rw [hSp16_nat]; omega)
    intro j hj
    exact (hadmBase.stackPerm _ (hFrameSubStack (off := 32) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _), hSp16_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega))).1
  have hAlign16 : (s3.reg 2#5 + 16#64).toNat % 8 = 0 := by
    rw [hSp3, addr_sub32_add16 (e.cpu.reg 2#5), hSp16_nat]; omega
  have hSpan16 : canReadSpan e.canRead (s3.reg 2#5 + 16#64) 8 = true := by
    rw [hSp3, addr_sub32_add16 (e.cpu.reg 2#5)]
    apply canReadSpan_of; intro j hj
    exact (hadmBase.stackPerm _ (hFrameSubStack (off := 32) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, hSp16_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega))).1
  obtain ⟨m4, hw4, hB4, hA4⟩ :=
    step_ldsp_ra m3 s3 e.base hi lo hB3 hA3' hPlaced hBase4 hImgRead (by simpa [hMem3_eq] using hMem2_code)
      hPc3 hWin16 hAlign16 hSpan16
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 inst_ldsp_ra := ⟨_, rfl⟩
  have hA4' : StateAgrees e.canRead m4 s4 := hs4_eq ▸ hA4
  have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 1#5 (read64Mem s3.mem (s3.reg 2#5 + 16#64)) := by rw [hs4_eq]; rfl
  have hPc4 : s4.pc = e.base + BitVec.ofNat 64 48 := by
    rw [hs4_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc3, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 46 + BitVec.ofNat 64 2 = BitVec.ofNat 64 48 from by decide]
  have hSp4 : s4.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp3
  have hA0_4 : s4.reg 10#5 = 0#64 := by
    rw [hs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_3
  have hRa4 : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hSp3,
      addr_sub32_add16 (e.cpu.reg 2#5), hMem3_eq]
    exact read64Mem_of_bytes hMem2_ra
  have hMem4_eq : s4.mem = s2.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hMem3_eq]
  have hPres4 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    obtain ⟨hn0, hn1, _, _, _, _, _⟩ := lp64d_preserved_ne r hr hne2
    rw [hs4_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg]
    exact hPres3 r hr hne2
  -- Step +48: c.addi16sp sp, 32
  obtain ⟨m5, hw5, hB5, hA5⟩ :=
    step_addi16sp m4 s4 e.base hi lo hB4 hA4' hPlaced hBase4 hImgRead (by simpa [hMem4_eq] using hMem2_code) hPc4
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 inst_addi16sp := ⟨_, rfl⟩
  have hA5' : StateAgrees e.canRead m5 s5 := hs5_eq ▸ hA5
  have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 2#5 (s4.reg 2#5 + (((2#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) := by
    rw [hs5_eq]; rfl
  have hPc5 : s5.pc = e.base + BitVec.ofNat 64 50 := by
    rw [hs5_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc4, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 48 + BitVec.ofNat 64 2 = BitVec.ofNat 64 50 from by decide]
  have hSp5 : s5.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs5_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hSp4]
    rw [show (((2#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64 : BitVec 64) = 32#64 from by decide]
    exact addr_sub32_add32 (e.cpu.reg 2#5)
  have hRa5 : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hRa4
  have hA0_5 : s5.reg 10#5 = 0#64 := by
    rw [hs5_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_4
  have hMem5_eq : s5.mem = s2.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hMem4_eq]
  have hPres5 : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    by_cases h2 : r = 2
    · subst h2; exact hSp5
    · obtain ⟨hn0, _, hn2, _, _, _, _⟩ := lp64d_preserved_ne r hr h2
      rw [hs5_def, cpuPut_reg_ne _ hn0 hn2, cpuAdvance_reg]
      exact hPres4 r hr h2
  -- Step +50: c.jr ra
  have hRa5_2 : (s5.reg 1#5).toNat % 2 = 0 := by rw [hRa5]; exact hadmBase.raEven
  obtain ⟨fSail, hwf, _hBf, hAf⟩ :=
    step_jr m5 s5 e.base hi lo hB5 hA5' hPlaced hBase4 hImgRead (by simpa [hMem5_eq] using hMem2_code) hPc5 hRa5_2
  obtain ⟨fCpu, hf_eq⟩ : ∃ fCpu, fCpu = cpuStep s5 inst_jr := ⟨_, rfl⟩
  have hAf' : StateAgrees e.canRead fSail fCpu := hf_eq ▸ hAf
  have hf_def : fCpu = { s5 with pc := s5.reg 1#5 } := by rw [hf_eq]; rfl
  let evsTail : List Event :=
    [mkEvent sM inst_ldsp_a1, mkEvent s1 inst_sd, mkEvent s2 inst_li, mkEvent s3 inst_ldsp_ra, mkEvent s4 inst_addi16sp, mkEvent s5 inst_jr]
  have hWalkTail : SailDWalk e.canRead 0 mM sM fSail fCpu evsTail := by
    have w6 := SailDWalk.done rfl hwf hf_eq hAf'
    have w5 := SailDWalk.step rfl rfl hw5 hs5_eq hA5' w6
    have w4 := SailDWalk.step rfl rfl hw4 hs4_eq hA4' w5
    have w3 := SailDWalk.step rfl rfl hw3 hs3_eq hA3' w4
    have w2 := SailDWalk.step rfl rfl hw2 hs2_eq hA2' w3
    exact SailDWalk.step rfl rfl hw1 hs1_eq hA1' w2
  have hStkTail : ∀ ev ∈ evsTail, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48 := by
    intro ev hev
    have hsp32 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 32#64)).toNat = 32 := by
      have := addr_sub_sub32 (e.cpu.reg 2#5)
      rw [this]; decide
    have hsp0 : (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat = 0 := by simp
    simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (mkEvent sM inst_ldsp_a1).sp = e.cpu.reg 2#5 - 32#64 from hSpM, hsp32]; omega
    · rw [show (mkEvent s1 inst_sd).sp = e.cpu.reg 2#5 - 32#64 from hSp1, hsp32]; omega
    · rw [show (mkEvent s2 inst_li).sp = e.cpu.reg 2#5 - 32#64 from hSp2, hsp32]; omega
    · rw [show (mkEvent s3 inst_ldsp_ra).sp = e.cpu.reg 2#5 - 32#64 from hSp3, hsp32]; omega
    · rw [show (mkEvent s4 inst_addi16sp).sp = e.cpu.reg 2#5 - 32#64 from hSp4, hsp32]; omega
    · rw [show (mkEvent s5 inst_jr).sp = e.cpu.reg 2#5 from hSp5, hsp0]; omega
  have hStkFilt : ∀ p0 : Addr, (∀ k < 8, stack e (p0 + BitVec.ofNat 64 k)) →
      ((List.range 8).map (fun k => p0 + BitVec.ofNat 64 k)).filter (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    intro p0 hp0; rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩; simp [hp0 k hk]
  have hStk_sM_0 : ∀ k < 8, stack e (sM.reg 2#5 + BitVec.ofNat 64 k) := by
    rw [hSpM]; exact fun k hk => hFrameSubStack (off := 16) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, hSp32_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
  have hStk_s3_16 : ∀ k < 8, stack e (s3.reg 2#5 + 16#64 + BitVec.ofNat 64 k) := by
    rw [hSp3, addr_sub32_add16 (e.cpu.reg 2#5)]
    exact fun k hk => hFrameSubStack (off := 32) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, hSp16_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
  have hOut_ok : ∀ k < 8, (!decide (stack e (addr a.out + BitVec.ofNat 64 k)) && !decide (image e (addr a.out + BitVec.ofNat 64 k))) = true := by
    intro k hk
    have hw : Within a.out 8 (addr a.out + BitVec.ofNat 64 k) := by
      have hfit := hEnt.2.2.2.1; unfold Fits at hfit
      unfold Within; simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.out + k < 2 ^ 64)]; omega
    have hns : ¬stack e (addr a.out + BitVec.ofNat 64 k) := fun h => (hadmBase.stackApart _ h).2.2 hw
    have hni : ¬image e (addr a.out + BitVec.ofNat 64 k) := fun h => hadmBase.dataApart _ hw h
    simp [hns, hni]
  have hReadsTail : dataBytes e false evsTail = [] := by
    have hmk0 : mkEvent sM inst_ldsp_a1 = ⟨sM.pc, sM.reg 2#5, [⟨false, sM.reg 2#5, 8⟩], none⟩ := rfl
    have hmk1 : mkEvent s1 inst_sd = ⟨s1.pc, s1.reg 2#5, [⟨true, s1.reg 11#5, 8⟩], none⟩ := rfl
    have hmk3 : mkEvent s3 inst_ldsp_ra = ⟨s3.pc, s3.reg 2#5, [⟨false, s3.reg 2#5 + 16#64, 8⟩], none⟩ := rfl
    dsimp only [evsTail, dataBytes]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk0, hmk1, hmk3]
    simp (config := {decide := true}) only [mkEvent, dataAccessesAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
      List.filter_cons, List.filter_nil, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte,
      DataAccess.addresses, List.flatMap_cons, List.flatMap_nil, List.filter_append]
    rw [hStkFilt _ hStk_sM_0, hStkFilt _ hStk_s3_16]; rfl
  have hWritesTail : dataBytes e true evsTail = (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) := by
    have hmk0 : mkEvent sM inst_ldsp_a1 = ⟨sM.pc, sM.reg 2#5, [⟨false, sM.reg 2#5, 8⟩], none⟩ := rfl
    have hmk1 : mkEvent s1 inst_sd = ⟨s1.pc, s1.reg 2#5, [⟨true, s1.reg 11#5, 8⟩], none⟩ := rfl
    have hmk3 : mkEvent s3 inst_ldsp_ra = ⟨s3.pc, s3.reg 2#5, [⟨false, s3.reg 2#5 + 16#64, 8⟩], none⟩ := rfl
    dsimp only [evsTail, dataBytes]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk0, hmk1, hmk3]
    simp (config := {decide := true}) only [mkEvent, dataAccessesAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
      List.filter_cons, List.filter_nil, List.append_nil, List.nil_append, ↓reduceIte,
      DataAccess.addresses, List.flatMap_cons, List.flatMap_nil, List.filter_append, hA1_1]
    rw [List.filter_eq_self.mpr]
    intro p hp; simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩; exact hOut_ok k hk
  have hCallsTail : calls e evsTail = [] := by
    dsimp only [evsTail, inst_ldsp_a1, inst_sd, inst_li, inst_ldsp_ra, inst_addi16sp, inst_jr]
    simp only [calls, mkEvent, targetAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt,
      List.filterMap_cons, List.filterMap_nil, Option.map_none]
  refine ⟨fSail, fCpu, evsTail, hWalkTail, rfl, hStkTail, hReadsTail, hWritesTail, hCallsTail,
    by rw [hf_def]; exact hRa5, ?_, by rw [hf_def]; exact hA0_5, ?_, ?_⟩
  · intro r hr; rw [hf_def]; exact hPres5 r hr
  · rw [hf_def, hMem5_eq]; exact hMem2_holds
  · intro p hnw hns; rw [hf_def, hMem5_eq]; exact hMem2_unchanged p hnw hns

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ fSail fCpu evs,
      SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs ∧
      evs.length = stepBound m a ∧
      stackUse e evs ≤ 48 ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      fCpu.reg 10#5 = 0#64 ∧
      HoldsU64 fCpu.mem a.out (maxEffectiveBalance a.preset m a.validator) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → fCpu.mem p = m p) ∧
      dataBytes e false evs = [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs = (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ∧
      calls e evs = ["lantern_has_compounding_withdrawal_credential", "lantern_is_compounding_withdrawal_credential"] := by
  rcases hfix with ⟨hText, hEntry, hBoard0, hView0, hImgRead0, hCR, hExec0,
    c2Base, c3Base, hi, hi3, lo, lo3, hRelocs0, hName2, hName3, hReloc2, hReloc3, hPlaced0,
    hC2Win, hC2Align, hC2Pad22, hC2Pad23, hC2Props, hC2Disj3, hMemInit_c2,
    hC3Win, hC3Align, hC3Props, hMemInit_c3⟩
  have hfix : fixEnv e := ⟨hText, hEntry, hBoard0, hView0, hImgRead0, hCR, hExec0,
    c2Base, c3Base, hi, hi3, lo, lo3, hRelocs0, hName2, hName3, hReloc2, hReloc3, hPlaced0,
    hC2Win, hC2Align, hC2Pad22, hC2Pad23, hC2Props, hC2Disj3, hMemInit_c2,
    hC3Win, hC3Align, hC3Props, hMemInit_c3⟩
  have hBoard : ScalarBoard e.sail := hBoard0 ▸ hadmBase.board
  have hAgree : StateAgrees e.canRead e.sail e.cpu := hView0 ▸ hadmBase.view
  have hPlacedTuple := hPlaced0 ▸ hadmBase.placed
  have hPlaced : RAMWindow e.base 52 := hPlacedTuple.1
  have hBase4 : e.base.toNat % 4 = 0 := hPlacedTuple.2.1
  have hCode0 : ∀ i < 52, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := hPlacedTuple.2.2
  have hImgRead : ∀ p, Within e.base.toNat 52 p → e.canRead p 1 = true := by
    intro p hp; exact (hImgRead0 ▸ hadmBase.imageRead) p (by unfold image Within; rw [hText]; exact hp)
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [hEntry] using hadmBase.pc
  have hStackBound : e.bound = 48 := by simpa [spec] using hadmBase.stackBound
  have hSp48 : 48 ≤ (e.cpu.reg 2#5).toNat := by
    have hr := hadmBase.stackRAM
    have hsb : spec.stackBound .riscv64 m a = 48 := rfl
    rw [hsb] at hr
    have h2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    omega
  have hSpLt : (e.cpu.reg 2#5).toNat < 2 ^ 64 := BitVec.isLt _
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := by
    simpa [show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl] using hadmBase.spAligned
  have h32le : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have h24le : (24#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have h16le : (16#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hSp32_nat : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32 := by rw [BitVec.toNat_sub_of_le h32le]; rfl
  have hSp24_nat : (e.cpu.reg 2#5 - 24#64).toNat = (e.cpu.reg 2#5).toNat - 24 := by rw [BitVec.toNat_sub_of_le h24le]; rfl
  have hSp16_nat : (e.cpu.reg 2#5 - 16#64).toNat = (e.cpu.reg 2#5).toNat - 16 := by rw [BitVec.toNat_sub_of_le h16le]; rfl
  have hA0_0 : e.cpu.reg 10#5 = addr a.validator := by
    have := hadmBase.argRegs 0 (by simp [argsList]); simpa [argsList, addr] using this
  have hA1_0 : e.cpu.reg 11#5 = addr a.out := by
    have := hadmBase.argRegs 1 (by simp [argsList]); simpa [argsList, addr] using this
  have hFrameSubStack : ∀ {off len : Nat}, off + len ≤ 48 →
      ∀ p, Within ((e.cpu.reg 2#5).toNat - 48 + off) len p → stack e p := by
    intro off len hle p hp; unfold Within at hp; unfold stack
    rw [show (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat from rfl, hStackBound]; omega
  -- Step 0: +0 c.addi sp, -32
  obtain ⟨m1, hw0, hB1, hA1⟩ := step_inst0 e.sail e.cpu e.base hi lo hBoard hAgree hPlaced hBase4 hImgRead hCode0 hPc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep e.cpu inst0 := ⟨_, rfl⟩
  have hA1' : StateAgrees e.canRead m1 s1 := hs1_eq ▸ hA1
  have hs1_def : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (0x20#6 : BitVec 6).signExtend 64) := by rw [hs1_eq]; rfl
  have hPc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc0, ↓reduceIte, BitVec.add_zero]
  have hSp1 : s1.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs1_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [show ((0x20#6 : BitVec 6).signExtend 64 : BitVec 64) = (-32#64 : BitVec 64) from by decide, ← BitVec.sub_eq_add_neg]
  have hRa1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]
  have hA0_1 : s1.reg 10#5 = addr a.validator := by
    rw [hs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_0
  have hA1_1 : s1.reg 11#5 = addr a.out := by
    rw [hs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1_0
  have hMem1_eq : s1.mem = e.cpu.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hPres1 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; obtain ⟨hn0, _, hn2, _, _, _, _⟩ := lp64d_preserved_ne r hr hne2
    rw [hs1_def, cpuPut_reg_ne _ hn0 hn2, cpuAdvance_reg]
  -- Step 1: +2 c.sdsp ra, 16(sp)
  have hWin16 : RAMWindow (s1.reg 2#5 + 16#64) 8 := by
    rw [hSp1, addr_sub32_add16 (e.cpu.reg 2#5)]
    rw [show e.cpu.reg 2#5 - 16#64 = addr (e.cpu.reg 2#5 - 16#64).toNat from
      (BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])).symm]
    apply ramWindow_of_canRead8 e.canRead hCR (by unfold Fits; rw [hSp16_nat]; omega)
    intro j hj; exact (hadmBase.stackPerm _ (hFrameSubStack (off := 32) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _), hSp16_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega))).1
  have hAlign16 : (s1.reg 2#5 + 16#64).toNat % 8 = 0 := by
    rw [hSp1, addr_sub32_add16 (e.cpu.reg 2#5), hSp16_nat]; omega
  obtain ⟨m2, hw1, hB2, hA2⟩ :=
    step_inst1 m1 s1 e.base hi lo hB1 hA1' hPlaced hBase4 hImgRead (by simpa [hMem1_eq] using hCode0) hPc1 hWin16 hAlign16
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 inst1 := ⟨_, rfl⟩
  have hA2' : StateAgrees e.canRead m2 s2 := hs2_eq ▸ hA2
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + 16#64) (s1.reg 1#5) } := by rw [hs2_eq]; rfl
  have hPc2 : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_def]; simp only [cpuAdvance, hPc1]; rw [BitVec.add_assoc, show 2#64 + 2#64 = 4#64 from rfl]
  have hSp2 : s2.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp1
  have hA0_2 : s2.reg 10#5 = addr a.validator := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_1
  have hA1_2 : s2.reg 11#5 = addr a.out := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA1_1
  have hPres2 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hPres1 r hr hne2
  have hSub16_eq : s1.reg 2#5 + 16#64 = e.cpu.reg 2#5 - 16#64 := by rw [hSp1]; exact addr_sub32_add16 (e.cpu.reg 2#5)
  have hMem2_ra : ∀ j < 8, s2.mem (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs2_def]; dsimp only
    have hfit : Fits (s1.reg 2#5 + 16#64).toNat 8 := hWin16.noWrap
    have hsc : addr (s1.reg 2#5 + 16#64).toNat = s1.reg 2#5 + 16#64 :=
      BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have haddr : e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j = addr ((s1.reg 2#5 + 16#64).toNat + j) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hSub16_eq, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    have hst : store64Mem _ _ _ _ = _ := Lantern.Proofs.RISCV64.SailData.Mem.store64Mem_byte s1.mem (s1.reg 2#5 + 16#64).toNat (s1.reg 1#5) hfit j hj
    rw [hsc] at hst; rw [haddr, hst, hRa1]
  have hMem2_outside : ∀ p, ¬Within (e.cpu.reg 2#5 - 16#64).toNat 8 p → s2.mem p = e.cpu.mem p := by
    intro p hp; rw [hs2_def]; dsimp only
    rw [store64Mem_outside _ _ _ hWin16.noWrap _ (by rwa [hSub16_eq])]
    exact hMem1_eq ▸ rfl
  have hMem2_code : ∀ i < 52, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := by
    intro i hi'; rw [hMem2_outside _ (fun hw => hadmBase.stackApart _ (hFrameSubStack (off := 32) (len := 8) (by omega) _ (by
      rw [hSp16_nat] at hw; simpa [show (e.cpu.reg 2#5).toNat - 48 + 32 = (e.cpu.reg 2#5).toNat - 16 by omega] using hw)) |>.1 (by
        unfold image Within; have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by have := hPlaced.noWrap; omega)]
        have hsz : bytes0.size = 52 := rfl
        rw [hnat, hText, hsz]; omega))]
    exact hCode0 i hi'
  -- Step 2: +4 c.sdsp a1, 0(sp)
  have hWin32_2 : RAMWindow (s2.reg 2#5) 8 := by
    rw [hSp2]
    rw [show e.cpu.reg 2#5 - 32#64 = addr (e.cpu.reg 2#5 - 32#64).toNat from
      (BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])).symm]
    apply ramWindow_of_canRead8 e.canRead hCR (by unfold Fits; rw [hSp32_nat]; omega)
    intro j hj; exact (hadmBase.stackPerm _ (hFrameSubStack (off := 16) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _), hSp32_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega))).1
  have hAlign32_2 : (s2.reg 2#5).toNat % 8 = 0 := by rw [hSp2, hSp32_nat]; omega
  obtain ⟨m3, hw2, hB3, hA3⟩ := step_inst2 m2 s2 e.base hi lo hB2 hA2' hPlaced hBase4 hImgRead hMem2_code hPc2 hWin32_2 hAlign32_2
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 inst2 := ⟨_, rfl⟩
  have hA3' : StateAgrees e.canRead m3 s3 := hs3_eq ▸ hA3
  have hs3_def : s3 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5) (s2.reg 11#5) } := by rw [hs3_eq]; rfl
  have hPc3 : s3.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs3_def]; simp only [cpuAdvance, hPc2]; rw [BitVec.add_assoc, show 4#64 + 2#64 = 6#64 from rfl]
  have hSp3 : s3.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp2
  have hA0_3 : s3.reg 10#5 = addr a.validator := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_2
  have hPres3 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hPres2 r hr hne2
  have hMem3_out : ∀ j < 8, s3.mem (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs3_def]; dsimp only
    have hfit : Fits (s2.reg 2#5).toNat 8 := hWin32_2.noWrap
    have hsc : addr (s2.reg 2#5).toNat = s2.reg 2#5 :=
      BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have haddr : e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 j = addr ((s2.reg 2#5).toNat + j) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hSp2, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    have hst : store64Mem _ _ _ _ = _ := Lantern.Proofs.RISCV64.SailData.Mem.store64Mem_byte s2.mem (s2.reg 2#5).toNat (s2.reg 11#5) hfit j hj
    rw [hsc] at hst; rw [haddr, hst, hA1_2]
  have hMem3_ra : ∀ j < 8, s3.mem (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs3_def]; dsimp only
    rw [store64Mem_outside _ _ _ hWin32_2.noWrap _ (fun hw => by
      rw [hSp2] at hw; unfold Within at hw
      have hnat : (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
        rw [BitVec.toNat_add, hSp16_nat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      rw [hnat, hSp32_nat] at hw; omega)]
    exact hMem2_ra j hj
  have hMem3_outside : ∀ p, ¬Within (e.cpu.reg 2#5 - 32#64).toNat 32 p → s3.mem p = m p := by
    intro p hp; rw [hs3_def]; dsimp only
    rw [store64Mem_outside _ _ _ hWin32_2.noWrap _ (fun hw => by
      apply hp; rw [hSp2] at hw; unfold Within at hw ⊢; omega)]
    rw [hMem2_outside _ (fun hw => by apply hp; unfold Within at hw ⊢; rw [hSp16_nat] at hw; rw [hSp32_nat]; omega)]
    exact hadmBase.memory p
  have hMem3_code : ∀ i < 52, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := by
    intro i hi'; rw [hMem3_outside _ (fun hw => hadmBase.stackApart _ (hFrameSubStack (off := 16) (len := 32) (by omega) _ (by
      rw [hSp32_nat] at hw; simpa [show (e.cpu.reg 2#5).toNat - 48 + 16 = (e.cpu.reg 2#5).toNat - 32 by omega] using hw)) |>.1 (by
        unfold image Within; have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by have := hPlaced.noWrap; omega)]
        have hsz : bytes0.size = 52 := rfl
        rw [hnat, hText, hsz]; omega))]
    exact (hadmBase.memory (e.base + BitVec.ofNat 64 i)).symm.trans (hCode0 i hi')
  -- Step 3: +6 c.addi4spn a1, sp, 8
  obtain ⟨m4, hw3, hB4, hA4⟩ := step_inst3 m3 s3 e.base hi lo hB3 hA3' hPlaced hBase4 hImgRead hMem3_code hPc3
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 inst3 := ⟨_, rfl⟩
  have hA4' : StateAgrees e.canRead m4 s4 := hs4_eq ▸ hA4
  have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 11#5 (s3.reg 2#5 + 8#64) := by rw [hs4_eq]; rfl
  have hPc4 : s4.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs4_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc3, ↓reduceIte]
    rw [BitVec.add_assoc, show 6#64 + 2#64 = 8#64 from rfl]
  have hSp4 : s4.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp3
  have hA0_4 : s4.reg 10#5 = addr a.validator := by
    rw [hs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_3
  have hA1_4 : s4.reg 11#5 = e.cpu.reg 2#5 - 24#64 := by
    rw [hs4_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hSp3]; exact addr_sub32_add8 (e.cpu.reg 2#5)
  have hMem4_eq : s4.mem = s3.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem]
  have hPres4 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; obtain ⟨hn0, _, _, _, hn11, _, _⟩ := lp64d_preserved_ne r hr hne2
    rw [hs4_def, cpuPut_reg_ne _ hn0 hn11, cpuAdvance_reg]; exact hPres3 r hr hne2
  -- Step 4: +8 auipc ra, hi
  have hw32_au : readValue s4.mem s4.pc 4 = auipcWord hi := by
    rw [hPc4, read32_linked s4 e.base hi lo 8 (by decide) (by simpa [hMem4_eq] using hMem3_code)]
    simpa [linkedByte] using word32_bytes_roundtrip (auipcWord hi)
  have hnrvc_au : isRVC (readValue s4.mem s4.pc 2) = false := by
    rw [hPc4, read16_linked s4 e.base hi lo 8 (by decide) (by simpa [hMem4_eq] using hMem3_code)]
    simp only [linkedByte, show 8 ≤ 8 ∧ 8 < 12 by omega, show 8 ≤ 9 ∧ 9 < 12 by omega,
      show (9 - 8 : Nat) = 1 by decide, show (8 - 8 : Nat) = 0 by decide]
    exact isRVC_of_low3 _ _ (auipc_low_mod4 hi)
  obtain ⟨m5, hw4, hB5, hA5⟩ :=
    step_auipc m4 s4 e.base 8 (by decide) (by decide) hi hw32_au hnrvc_au hB4 hA4' hPlaced hBase4 hImgRead hPc4
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 (inst_auipc hi) := ⟨_, rfl⟩
  have hA5' : StateAgrees e.canRead m5 s5 := hs5_eq ▸ hA5
  have hs5_def : s5 = cpuPut (cpuAdvance s4 4) 1#5 (s4.pc + (hi +++ 0#12).signExtend 64) := by rw [hs5_eq]; exact cpuStep_auipc s4 hi
  have hPc5 : s5.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs5_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc4, ↓reduceIte]
    rw [BitVec.add_assoc, show 8#64 + 4#64 = 12#64 from rfl]
  have hSp5 : s5.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs5_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp4
  have hA0_5 : s5.reg 10#5 = addr a.validator := by
    rw [hs5_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_4
  have hA1_5 : s5.reg 11#5 = e.cpu.reg 2#5 - 24#64 := by
    rw [hs5_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1_4
  have hTarget5 : s5.reg 1#5 + lo.signExtend 64 = c2Base := by
    have hRa5 : s5.reg 1#5 = e.base + 8#64 + (hi +++ 0#12).signExtend 64 := by
      rw [hs5_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hPc4]
    rw [hRa5, signExtend_auipc_shift]; exact hReloc2
  have hTarget5Mod : (s5.reg 1#5 + lo.signExtend 64).toNat % 2 = 0 := by rw [hTarget5]; omega
  have hMem5_eq : s5.mem = s3.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hMem4_eq]
  have hPres5 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; obtain ⟨hn0, hn1, _, _, _, _, _⟩ := lp64d_preserved_ne r hr hne2
    rw [hs5_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg]; exact hPres4 r hr hne2
  -- Step 5: +12 jalr ra, lo(ra)
  have hw32_ja : readValue s5.mem s5.pc 4 = jalrWord lo := by
    rw [hPc5, read32_linked s5 e.base hi lo 12 (by decide) (by simpa [hMem5_eq] using hMem3_code)]
    simpa [linkedByte] using word32_bytes_roundtrip (jalrWord lo)
  have hnrvc_ja : isRVC (readValue s5.mem s5.pc 2) = false := by
    rw [hPc5, read16_linked s5 e.base hi lo 12 (by decide) (by simpa [hMem5_eq] using hMem3_code)]
    simp only [linkedByte, show ¬(8 ≤ 12 ∧ 12 < 12) by omega, show ¬(8 ≤ 13 ∧ 13 < 12) by omega,
      show 12 ≤ 12 ∧ 12 < 16 by omega, show 12 ≤ 13 ∧ 13 < 16 by omega, ↓reduceIte,
      show (13 - 12 : Nat) = 1 by decide, show (12 - 12 : Nat) = 0 by decide]
    exact isRVC_of_low3 _ _ (jalr_low_mod4 lo)
  obtain ⟨m6, hw5, hB6, hA6⟩ :=
    step_jalr m5 s5 e.base 12 (by decide) (by decide) lo hw32_ja hnrvc_ja hB5 hA5' hPlaced hBase4 hImgRead hPc5 hTarget5Mod
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 (inst_jalr lo) := ⟨_, rfl⟩
  have hA6' : StateAgrees e.canRead m6 s6 := hs6_eq ▸ hA6
  have hs6_def : s6 = { cpuPut s5 1#5 (cpuAdvance s5 4).pc with
      pc := Sail.BitVec.update (s5.reg 1#5 + lo.signExtend 64) 0 0#1 } := by rw [hs6_eq]; rfl
  have hPc6 : s6.pc = c2Base := by rw [hs6_def]; dsimp only; rw [sail_update_even _ hTarget5Mod, hTarget5]
  have hRa6 : s6.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
    rw [hs6_def, cpu_with_pc_reg, cpuPut_reg]
    simp only [show ((1#5 : Reg) = 0) = False from by decide, ↓reduceIte, cpuAdvance, hPc5]
    rw [BitVec.add_assoc, show 12#64 + 4#64 = 16#64 from rfl]
  have hSp6 : s6.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs6_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp5
  have hA0_6 : s6.reg 10#5 = addr a.validator := by
    rw [hs6_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_5
  have hA1_6 : s6.reg 11#5 = e.cpu.reg 2#5 - 24#64 := by
    rw [hs6_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1_5
  have hMem6_eq : s6.mem = s3.mem := by rw [hs6_def, cpu_with_pc_mem, cpuPut_mem, hMem5_eq]
  have hPres6 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; obtain ⟨hn0, hn1, _, _, _, _, _⟩ := lp64d_preserved_ne r hr hne2
    rw [hs6_def, cpu_with_pc_reg, cpuPut_reg_ne _ hn0 hn1]; exact hPres5 r hr hne2
  have hMem6_c2 : ∀ i < C2Bytes.size, s6.mem (c2Base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i := by
    intro i hi'; have hsz2 : C2Bytes.size = 22 := rfl
    rw [hMem6_eq, hMem3_outside _ (fun hw => (hC2Props _ (by
      unfold Within; have hnat : (c2Base + BitVec.ofNat 64 i).toNat = c2Base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hsz2] at hi'; omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by have := hC2Win.noWrap; rw [hsz2] at hi'; omega)]
      rw [hnat]; rw [hsz2] at hi'; omega)).2.1 (hFrameSubStack (off := 16) (len := 32) (by omega) _ (by
        rw [hSp32_nat] at hw; simpa [show (e.cpu.reg 2#5).toNat - 48 + 16 = (e.cpu.reg 2#5).toNat - 32 by omega] using hw)))]
    exact (hadmBase.memory _).symm.trans (hMemInit_c2 i hi')
  have hMem6_c3 : ∀ i < C3Bytes.size, s6.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec := by
    intro i hi'; have hsz3 : C3Bytes.size = 16 := rfl
    rw [hMem6_eq, hMem3_outside _ (fun hw => (hC3Props _ (by
      unfold Within; have hnat : (c3Base + BitVec.ofNat 64 i).toNat = c3Base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hsz3] at hi'; omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by have := hC3Win.noWrap; rw [hsz3] at hi'; omega)]
      rw [hnat]; rw [hsz3] at hi'; omega)).2.1 (hFrameSubStack (off := 16) (len := 32) (by omega) _ (by
        rw [hSp32_nat] at hw; simpa [show (e.cpu.reg 2#5).toNat - 48 + 16 = (e.cpu.reg 2#5).toNat - 32 by omega] using hw)))]
    exact (hadmBase.memory _).symm.trans (hMemInit_c3 i hi')
  -- Call c2 phase
  obtain ⟨f2Sail, f2Cpu, evs2, hWalk2, hBF2, hAF2, hLen2, hStk2, hReads2, hWrites2, hCalls2,
      hPcF2, hSpF2, hPresF2', hTmpF2, hMemF2_out, hMemF2_ra, hMemF2_code, hMemF2_nonstk⟩ :=
    eval_c2_phase e m a hfix hadmBase hEnt hPlaced hBase4 m6 s6 hB6 hA6' c2Base c3Base hi hi3 lo lo3
      hName2 hName3 hReloc3 hC2Win hC2Align hC2Pad22 hC2Pad23 hC2Props hC2Disj3 hMem6_c2
      hC3Win hC3Align hC3Props hMem6_c3 hPc6 hRa6 hSp6 hA0_6 hA1_6
      (by simpa [hMem6_eq] using hMem3_out) (by simpa [hMem6_eq] using hMem3_ra)
      (by simpa [hMem6_eq] using hMem3_code) (by simpa [hMem6_eq] using hMem3_outside)
  have hPresF2 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → f2Cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun r hr hne2 => (hPresF2' r hr hne2).trans (hPres6 r hr hne2)
  -- Post-call step 6: +16 c.ldsp a2, 8(sp)
  have hWin24 : RAMWindow (f2Cpu.reg 2#5 + 8#64) 8 := by
    rw [hSpF2, addr_sub32_add8 (e.cpu.reg 2#5)]
    rw [show e.cpu.reg 2#5 - 24#64 = addr (e.cpu.reg 2#5 - 24#64).toNat from
      (BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])).symm]
    apply ramWindow_of_canRead8 e.canRead hCR (by unfold Fits; rw [hSp24_nat]; omega)
    intro j hj; exact (hadmBase.stackPerm _ (hFrameSubStack (off := 24) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _), hSp24_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega))).1
  have hAlign24 : (f2Cpu.reg 2#5 + 8#64).toNat % 8 = 0 := by
    rw [hSpF2, addr_sub32_add8 (e.cpu.reg 2#5), hSp24_nat]; omega
  have hSpan24 : canReadSpan e.canRead (f2Cpu.reg 2#5 + 8#64) 8 = true := by
    rw [hSpF2, addr_sub32_add8 (e.cpu.reg 2#5)]
    apply canReadSpan_of; intro j hj; exact (hadmBase.stackPerm _ (hFrameSubStack (off := 24) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, hSp24_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega))).1
  obtain ⟨m7, hw6, hB7, hA7⟩ :=
    step_inst6 f2Sail f2Cpu e.base hi lo hBF2 hAF2 hPlaced hBase4 hImgRead hMemF2_code hPcF2 hWin24 hAlign24 hSpan24
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep f2Cpu inst6 := ⟨_, rfl⟩
  have hA7' : StateAgrees e.canRead m7 s7 := hs7_eq ▸ hA7
  have hs7_def : s7 = cpuPut (cpuAdvance f2Cpu 2) 12#5 (read64Mem f2Cpu.mem (f2Cpu.reg 2#5 + 8#64)) := by rw [hs7_eq]; rfl
  have hPc7 : s7.pc = e.base + BitVec.ofNat 64 18 := by
    rw [hs7_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPcF2, ↓reduceIte]
    rw [BitVec.add_assoc, show 16#64 + 2#64 = 18#64 from rfl]
  have hSp7 : s7.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs7_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSpF2
  have hA2_7 : s7.reg 12#5 =
      (if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ then 1#64 else 0#64) := by
    rw [hs7_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hSpF2,
      addr_sub32_add8 (e.cpu.reg 2#5), hTmpF2]
  have hMem7_eq : s7.mem = f2Cpu.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem]
  have hPres7 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; obtain ⟨hn0, _, _, _, _, hn12, _⟩ := lp64d_preserved_ne r hr hne2
    rw [hs7_def, cpuPut_reg_ne _ hn0 hn12, cpuAdvance_reg]; exact hPresF2 r hr hne2
  -- Step 7: +18 lui a3, 0x1dd
  have hw32_18 : readValue s7.mem s7.pc 4 = 0x001dd6b7#32 := by
    rw [hPc7, read32_linked s7 e.base hi lo 18 (by decide) (by simpa [hMem7_eq] using hMemF2_code)]; simp [linkedByte]; decide
  have hnrvc_18 : isRVC (readValue s7.mem s7.pc 2) = false := by
    rw [hPc7, read16_linked s7 e.base hi lo 18 (by decide) (by simpa [hMem7_eq] using hMemF2_code)]; simp [linkedByte]; decide
  obtain ⟨m8, hw7, hB8, hA8⟩ :=
    step_lui m7 s7 e.base hi lo 18 (by decide) (by decide) hw32_18 hnrvc_18 hB7 hA7' hPlaced hBase4 hImgRead hPc7
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 inst_lui := ⟨_, rfl⟩
  have hA8' : StateAgrees e.canRead m8 s8 := hs8_eq ▸ hA8
  have hs8_def : s8 = cpuPut (cpuAdvance s7 4) 13#5 (((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64) := by rw [hs8_eq]; rfl
  have hPc8 : s8.pc = e.base + BitVec.ofNat 64 22 := by
    rw [hs8_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc7, ↓reduceIte]
    rw [BitVec.add_assoc, show 18#64 + 4#64 = 22#64 from rfl]
  have hSp8 : s8.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs8_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp7
  have hA2_8 : s8.reg 12#5 = s7.reg 12#5 := by
    rw [hs8_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]
  have hA3_8 : s8.reg 13#5 = ((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64 := by
    rw [hs8_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
  have hMem8_eq : s8.mem = f2Cpu.mem := by rw [hs8_def, cpuPut_mem, cpuAdvance_mem, hMem7_eq]
  have hPres8 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; obtain ⟨hn0, _, _, _, _, _, hn13⟩ := lp64d_preserved_ne r hr hne2
    rw [hs8_def, cpuPut_reg_ne _ hn0 hn13, cpuAdvance_reg]; exact hPres7 r hr hne2
  -- Step 8: +22 addi a3, a3, -0x29b
  have hw32_22 : readValue s8.mem s8.pc 4 = 0xd6568693#32 := by
    rw [hPc8, read32_linked s8 e.base hi lo 22 (by decide) (by simpa [hMem8_eq] using hMemF2_code)]; simp [linkedByte]; decide
  have hnrvc_22 : isRVC (readValue s8.mem s8.pc 2) = false := by
    rw [hPc8, read16_linked s8 e.base hi lo 22 (by decide) (by simpa [hMem8_eq] using hMemF2_code)]; simp [linkedByte]; decide
  obtain ⟨m9, hw8, hB9, hA9⟩ :=
    step_addi m8 s8 e.base 22 (by decide) (by decide) hw32_22 hnrvc_22 hB8 hA8' hPlaced hBase4 hImgRead hPc8
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 inst_addi := ⟨_, rfl⟩
  have hA9' : StateAgrees e.canRead m9 s9 := hs9_eq ▸ hA9
  have hs9_def : s9 = cpuPut (cpuAdvance s8 4) 13#5 (s8.reg 13#5 + (0xd65#12 : BitVec 12).signExtend 64) := by rw [hs9_eq]; rfl
  have hPc9 : s9.pc = e.base + BitVec.ofNat 64 26 := by
    rw [hs9_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc8, ↓reduceIte]
    rw [BitVec.add_assoc, show 22#64 + 4#64 = 26#64 from rfl]
  have hSp9 : s9.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs9_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp8
  have hA2_9 : s9.reg 12#5 = s7.reg 12#5 := by
    rw [hs9_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA2_8
  have hA3_9 : s9.reg 13#5 = 0x1dcd65#64 := by
    rw [hs9_def, cpuPut_reg]; simp only [↓reduceIte, hA3_8]; exact signExtend_20_12
  have hMem9_eq : s9.mem = f2Cpu.mem := by rw [hs9_def, cpuPut_mem, cpuAdvance_mem, hMem8_eq]
  have hPres9 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; obtain ⟨hn0, _, _, _, _, _, hn13⟩ := lp64d_preserved_ne r hr hne2
    rw [hs9_def, cpuPut_reg_ne _ hn0 hn13, cpuAdvance_reg]; exact hPres8 r hr hne2
  -- Step 9: +26 c.slli a3, 20
  have hw16_26 : readValue s9.mem s9.pc 2 = 0x06d2#16 := by
    rw [hPc9, read16_linked s9 e.base hi lo 26 (by decide) (by simpa [hMem9_eq] using hMemF2_code)]; simp [linkedByte]; decide
  obtain ⟨m10, hw9, hB10, hA10⟩ :=
    step_slli_gen m9 s9 e.base 26 (by decide) (by decide) (by decide) 20#6 0x06d2#16 inst_slli_20
      (dec_slli_20 m9 hB9) hw16_26 (by decide) rfl rfl hB9 hA9' hPlaced hBase4 hImgRead hPc9
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = cpuStep s9 inst_slli_20 := ⟨_, rfl⟩
  have hA10' : StateAgrees e.canRead m10 s10 := hs10_eq ▸ hA10
  have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 13#5 (s9.reg 13#5 <<< 20) := by rw [hs10_eq]; rfl
  have hPc10 : s10.pc = e.base + BitVec.ofNat 64 28 := by
    rw [hs10_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc9, ↓reduceIte]
    rw [BitVec.add_assoc, show 26#64 + 2#64 = 28#64 from rfl]
  have hSp10 : s10.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs10_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp9
  have hA2_10 : s10.reg 12#5 = s7.reg 12#5 := by
    rw [hs10_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA2_9
  have hA3_10 : s10.reg 13#5 = 2048000000000#64 := by
    rw [hs10_def, cpuPut_reg]; simp only [↓reduceIte, hA3_9]; exact val_comp_shift
  have hMem10_eq : s10.mem = f2Cpu.mem := by rw [hs10_def, cpuPut_mem, cpuAdvance_mem, hMem9_eq]
  have hPres10 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2; obtain ⟨hn0, _, _, _, _, _, hn13⟩ := lp64d_preserved_ne r hr hne2
    rw [hs10_def, cpuPut_reg_ne _ hn0 hn13, cpuAdvance_reg]; exact hPres9 r hr hne2
  -- Step 10: +28 c.bnez a2, +12
  obtain ⟨m11, hw10, hB11, hA11⟩ :=
    step_bnez m10 s10 e.base hi lo hB10 hA10' hPlaced hBase4 hImgRead (by simpa [hMem10_eq] using hMemF2_code) hPc10
  obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = cpuStep s10 inst_bnez := ⟨_, rfl⟩
  have hA11' : StateAgrees e.canRead m11 s11 := hs11_eq ▸ hA11
  have hs11_def : s11 = { s10 with pc := if s10.reg 12#5 ≠ 0#64 then s10.pc + 12#64 else (cpuAdvance s10 2).pc } := by
    rw [hs11_eq]; rfl
  have hSp32 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 32#64)).toNat = 32 := by
    have := addr_sub_sub32 (e.cpu.reg 2#5)
    rw [this]; decide
  have hSp0 : (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat = 0 := by simp
  have hStkFilt : ∀ p0 : Addr, (∀ k < 8, stack e (p0 + BitVec.ofNat 64 k)) →
      ((List.range 8).map (fun k => p0 + BitVec.ofNat 64 k)).filter (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    intro p0 hp0; rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩; simp [hp0 k hk]
  have hStk_s1_16 : ∀ k < 8, stack e (s1.reg 2#5 + 16#64 + BitVec.ofNat 64 k) := by
    rw [hSp1, addr_sub32_add16 (e.cpu.reg 2#5)]
    exact fun k hk => hFrameSubStack (off := 32) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, hSp16_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
  have hStk_s2_0 : ∀ k < 8, stack e (s2.reg 2#5 + BitVec.ofNat 64 k) := by
    rw [hSp2]; exact fun k hk => hFrameSubStack (off := 16) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, hSp32_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
  have hStk_f2_8 : ∀ k < 8, stack e (f2Cpu.reg 2#5 + 8#64 + BitVec.ofNat 64 k) := by
    rw [hSpF2, addr_sub32_add8 (e.cpu.reg 2#5)]
    exact fun k hk => hFrameSubStack (off := 24) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, hSp24_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
  let evsPre : List Event :=
    [mkEvent e.cpu inst0, mkEvent s1 inst1, mkEvent s2 inst2, mkEvent s3 inst3, mkEvent s4 (inst_auipc hi), mkEvent s5 (inst_jalr lo)]
  have hStkPre : ∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48 := by
    intro ev hev; simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (mkEvent e.cpu inst0).sp = e.cpu.reg 2#5 from rfl, hSp0]; omega
    · rw [show (mkEvent s1 inst1).sp = e.cpu.reg 2#5 - 32#64 from hSp1, hSp32]; omega
    · rw [show (mkEvent s2 inst2).sp = e.cpu.reg 2#5 - 32#64 from hSp2, hSp32]; omega
    · rw [show (mkEvent s3 inst3).sp = e.cpu.reg 2#5 - 32#64 from hSp3, hSp32]; omega
    · rw [show (mkEvent s4 (inst_auipc hi)).sp = e.cpu.reg 2#5 - 32#64 from hSp4, hSp32]; omega
    · rw [show (mkEvent s5 (inst_jalr lo)).sp = e.cpu.reg 2#5 - 32#64 from hSp5, hSp32]; omega
  have hReadsPre : dataBytes e false evsPre = [] := by
    dsimp only [evsPre, dataBytes]
    simp (config := {decide := true}) [mkEvent, dataAccessesAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt]
  have hWritesPre : dataBytes e true evsPre = [] := by
    have hmk1 : mkEvent s1 inst1 = ⟨s1.pc, s1.reg 2#5, [⟨true, s1.reg 2#5 + 16#64, 8⟩], none⟩ := rfl
    have hmk2 : mkEvent s2 inst2 = ⟨s2.pc, s2.reg 2#5, [⟨true, s2.reg 2#5, 8⟩], none⟩ := rfl
    dsimp only [evsPre, dataBytes]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk1, hmk2]
    simp (config := {decide := true}) only [mkEvent, dataAccessesAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
      List.filter_cons, List.filter_nil, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte,
      DataAccess.addresses, List.flatMap_cons, List.flatMap_nil, List.filter_append]
    rw [hStkFilt _ hStk_s1_16, hStkFilt _ hStk_s2_0]; rfl
  have hCallsPre : calls e evsPre = [e.calleeName c2Base] := by
    have hT5 : Sail.BitVec.update (s5.reg 1#5 + lo.signExtend 64) 0 0#1 = c2Base := by
      rw [sail_update_even _ hTarget5Mod, hTarget5]
    dsimp only [evsPre]
    simp only [calls, mkEvent, targetAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt,
      List.filterMap_cons, List.filterMap_nil, Option.map_none, Option.map_some, hT5]
  let evsMid0 : List Event :=
    [mkEvent f2Cpu inst6, mkEvent s7 inst_lui, mkEvent s8 inst_addi, mkEvent s9 inst_slli_20, mkEvent s10 inst_bnez]
  have hStkMid0 : ∀ ev ∈ evsMid0, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48 := by
    intro ev hev; simp only [evsMid0, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · rw [show (mkEvent f2Cpu inst6).sp = e.cpu.reg 2#5 - 32#64 from hSpF2, hSp32]; omega
    · rw [show (mkEvent s7 inst_lui).sp = e.cpu.reg 2#5 - 32#64 from hSp7, hSp32]; omega
    · rw [show (mkEvent s8 inst_addi).sp = e.cpu.reg 2#5 - 32#64 from hSp8, hSp32]; omega
    · rw [show (mkEvent s9 inst_slli_20).sp = e.cpu.reg 2#5 - 32#64 from hSp9, hSp32]; omega
    · rw [show (mkEvent s10 inst_bnez).sp = e.cpu.reg 2#5 - 32#64 from hSp10, hSp32]; omega
  have hReadsMid0 : dataBytes e false evsMid0 = [] := by
    have hmk0 : mkEvent f2Cpu inst6 = ⟨f2Cpu.pc, f2Cpu.reg 2#5, [⟨false, f2Cpu.reg 2#5 + 8#64, 8⟩], none⟩ := rfl
    dsimp only [evsMid0, dataBytes]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk0]
    simp (config := {decide := true}) only [mkEvent, dataAccessesAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
      List.filter_cons, List.filter_nil, List.append_nil, ↓reduceIte,
      DataAccess.addresses, List.flatMap_cons, List.flatMap_nil]
    exact hStkFilt _ hStk_f2_8
  have hWritesMid0 : dataBytes e true evsMid0 = [] := by
    dsimp only [evsMid0, dataBytes]
    simp (config := {decide := true}) [mkEvent, dataAccessesAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt]
  have hCallsMid0 : calls e evsMid0 = [] := by
    dsimp only [evsMid0]
    simp only [calls, mkEvent, targetAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt,
      List.filterMap_cons, List.filterMap_nil, Option.map_none]
  by_cases hc : HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ = true
  · have hA2_10_ne : s10.reg 12#5 ≠ 0#64 := by rw [hA2_10, hA2_7, hc]; decide
    have hPc11 : s11.pc = e.base + BitVec.ofNat 64 40 := by
      rw [hs11_def]; dsimp only; simp only [eq_true hA2_10_ne, ↓reduceIte, hPc10, BitVec.add_assoc, show 28#64 + 12#64 = 40#64 from rfl]
    have hSp11 : s11.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by rw [hs11_def, cpu_with_pc_reg]; exact hSp10
    have hA3_11 : s11.reg 13#5 = BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator) := by
      rw [hs11_def, cpu_with_pc_reg, hA3_10, maxEffectiveBalance_eq _ m a.validator a.out, hc]; rfl
    have hMem11_eq : s11.mem = f2Cpu.mem := by rw [hs11_def, cpu_with_pc_mem]; exact hMem10_eq
    have hPres11 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; rw [hs11_def, cpu_with_pc_reg]; exact hPres10 r hr hne2
    obtain ⟨fSail, fCpu, evsTail, hWalkTail, hLenTail, hStkTail, hReadsTail, hWritesTail, hCallsTail,
        hPcF, hPresF, hA0F, hOutF, hUnchF⟩ :=
      eval_post_merge e m a hfix hadmBase hEnt m11 s11 hi lo hB11 hA11' hPlaced hBase4 hImgRead
        (by simpa [hMem11_eq] using hMemF2_code) hPc11 hSp11 hA3_11
        (by simpa [hMem11_eq] using hMemF2_out) (by simpa [hMem11_eq] using hMemF2_ra)
        (by simpa [hMem11_eq] using hMemF2_nonstk) hPres11
    let evs : List Event := evsPre ++ (evs2 ++ (evsMid0 ++ evsTail))
    have hWalkMid0 : SailDWalk e.canRead 0 f2Sail f2Cpu fSail fCpu (evsMid0 ++ evsTail) := by
      have w10 := SailDWalk.step rfl rfl hw10 hs11_eq hA11' hWalkTail
      have w9  := SailDWalk.step rfl rfl hw9  hs10_eq hA10' w10
      have w8  := SailDWalk.step rfl rfl hw8  hs9_eq  hA9'  w9
      have w7  := SailDWalk.step rfl rfl hw7  hs8_eq  hA8'  w8
      exact SailDWalk.step rfl rfl hw6 hs7_eq hA7' w7
    have hWalkC2 := hWalk2 fSail fCpu (evsMid0 ++ evsTail) hWalkMid0
    have hWalkAll : SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs := by
      have w5 := SailDWalk.call rfl hw5 hs6_eq hA6' hWalkC2
      have w4 := SailDWalk.step rfl rfl hw4 hs5_eq hA5' w5
      have w3 := SailDWalk.step rfl rfl hw3 hs4_eq hA4' w4
      have w2 := SailDWalk.step rfl rfl hw2 hs3_eq hA3' w3
      have w1 := SailDWalk.step rfl rfl hw1 hs2_eq hA2' w2
      exact SailDWalk.step rfl rfl hw0 hs1_eq hA1' w1
    have hLen : evs.length = stepBound m a := by
      dsimp only [evs, evsPre, evsMid0, stepBound]; simp [hc, hLen2, hLenTail]
    have hStk : stackUse e evs ≤ 48 := by
      apply stackUse_le_of_all; intro ev hev
      dsimp only [evs] at hev
      simp only [List.mem_append] at hev
      rcases hev with hev | hev | hev | hev
      · exact hStkPre ev hev
      · exact hStk2 ev hev
      · exact hStkMid0 ev hev
      · exact hStkTail ev hev
    have hReads : dataBytes e false evs =
        [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (image e p)) := by
      dsimp only [evs]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, hReadsPre, hReads2, hReadsMid0, hReadsTail]
      simp
    have hWrites : dataBytes e true evs = (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) := by
      dsimp only [evs]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, hWritesPre, hWrites2, hWritesMid0, hWritesTail]
      simp
    have hCalls : calls e evs =
        ["lantern_has_compounding_withdrawal_credential", "lantern_is_compounding_withdrawal_credential"] := by
      dsimp only [evs]
      rw [calls_append, calls_append, calls_append, hCallsPre, hCalls2, hCallsMid0, hCallsTail]
      simp [hName2]
    exact ⟨fSail, fCpu, evs, hWalkAll, hLen, hStk, hPcF, hPresF, hA0F, hOutF, hUnchF, hReads, hWrites, hCalls⟩
  · have hA2_10_eq : s10.reg 12#5 = 0#64 := by rw [hA2_10, hA2_7]; simp [hc]
    have hPc11 : s11.pc = e.base + BitVec.ofNat 64 30 := by
      have hnot : ¬(s10.reg 12#5 ≠ 0#64) := by simp [hA2_10_eq]
      rw [hs11_def]; dsimp only; simp only [eq_false hnot, ↓reduceIte]
      simp [cpuAdvance, hPc10]; rw [BitVec.add_assoc, show 28#64 + 2#64 = 30#64 from rfl]
    have hSp11 : s11.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by rw [hs11_def, cpu_with_pc_reg]; exact hSp10
    have hMem11_eq : s11.mem = f2Cpu.mem := by rw [hs11_def, cpu_with_pc_mem]; exact hMem10_eq
    have hPres11 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; rw [hs11_def, cpu_with_pc_reg]; exact hPres10 r hr hne2
    -- Step 11: +30 lui a3, 0x1dd
    have hw32_30 : readValue s11.mem s11.pc 4 = 0x001dd6b7#32 := by
      rw [hPc11, read32_linked s11 e.base hi lo 30 (by decide) (by simpa [hMem11_eq] using hMemF2_code)]; simp [linkedByte]; decide
    have hnrvc_30 : isRVC (readValue s11.mem s11.pc 2) = false := by
      rw [hPc11, read16_linked s11 e.base hi lo 30 (by decide) (by simpa [hMem11_eq] using hMemF2_code)]; simp [linkedByte]; decide
    obtain ⟨m12, hw11, hB12, hA12⟩ :=
      step_lui m11 s11 e.base hi lo 30 (by decide) (by decide) hw32_30 hnrvc_30 hB11 hA11' hPlaced hBase4 hImgRead hPc11
    obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = cpuStep s11 inst_lui := ⟨_, rfl⟩
    have hA12' : StateAgrees e.canRead m12 s12 := hs12_eq ▸ hA12
    have hs12_def : s12 = cpuPut (cpuAdvance s11 4) 13#5 (((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64) := by rw [hs12_eq]; rfl
    have hPc12 : s12.pc = e.base + BitVec.ofNat 64 34 := by
      rw [hs12_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc11, ↓reduceIte]
      rw [BitVec.add_assoc, show 30#64 + 4#64 = 34#64 from rfl]
    have hSp12 : s12.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
      rw [hs12_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp11
    have hA3_12 : s12.reg 13#5 = ((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64 := by
      rw [hs12_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    have hMem12_eq : s12.mem = f2Cpu.mem := by rw [hs12_def, cpuPut_mem, cpuAdvance_mem, hMem11_eq]
    have hPres12 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; obtain ⟨hn0, _, _, _, _, _, hn13⟩ := lp64d_preserved_ne r hr hne2
      rw [hs12_def, cpuPut_reg_ne _ hn0 hn13, cpuAdvance_reg]; exact hPres11 r hr hne2
    -- Step 12: +34 addi a3, a3, -0x29b
    have hw32_34 : readValue s12.mem s12.pc 4 = 0xd6568693#32 := by
      rw [hPc12, read32_linked s12 e.base hi lo 34 (by decide) (by simpa [hMem12_eq] using hMemF2_code)]; simp [linkedByte]; decide
    have hnrvc_34 : isRVC (readValue s12.mem s12.pc 2) = false := by
      rw [hPc12, read16_linked s12 e.base hi lo 34 (by decide) (by simpa [hMem12_eq] using hMemF2_code)]; simp [linkedByte]; decide
    obtain ⟨m13, hw12, hB13, hA13⟩ :=
      step_addi m12 s12 e.base 34 (by decide) (by decide) hw32_34 hnrvc_34 hB12 hA12' hPlaced hBase4 hImgRead hPc12
    obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = cpuStep s12 inst_addi := ⟨_, rfl⟩
    have hA13' : StateAgrees e.canRead m13 s13 := hs13_eq ▸ hA13
    have hs13_def : s13 = cpuPut (cpuAdvance s12 4) 13#5 (s12.reg 13#5 + (0xd65#12 : BitVec 12).signExtend 64) := by rw [hs13_eq]; rfl
    have hPc13 : s13.pc = e.base + BitVec.ofNat 64 38 := by
      rw [hs13_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc12, ↓reduceIte]
      rw [BitVec.add_assoc, show 34#64 + 4#64 = 38#64 from rfl]
    have hSp13 : s13.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
      rw [hs13_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp12
    have hA3_13 : s13.reg 13#5 = 0x1dcd65#64 := by
      rw [hs13_def, cpuPut_reg]; simp only [↓reduceIte, hA3_12]; exact signExtend_20_12
    have hMem13_eq : s13.mem = f2Cpu.mem := by rw [hs13_def, cpuPut_mem, cpuAdvance_mem, hMem12_eq]
    have hPres13 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; obtain ⟨hn0, _, _, _, _, _, hn13⟩ := lp64d_preserved_ne r hr hne2
      rw [hs13_def, cpuPut_reg_ne _ hn0 hn13, cpuAdvance_reg]; exact hPres12 r hr hne2
    -- Step 13: +38 c.slli a3, 14
    have hw16_38 : readValue s13.mem s13.pc 2 = 0x06ba#16 := by
      rw [hPc13, read16_linked s13 e.base hi lo 38 (by decide) (by simpa [hMem13_eq] using hMemF2_code)]; simp [linkedByte]; decide
    obtain ⟨m14, hw13, hB14, hA14⟩ :=
      step_slli_gen m13 s13 e.base 38 (by decide) (by decide) (by decide) 14#6 0x06ba#16 inst_slli_14
        (dec_slli_14 m13 hB13) hw16_38 (by decide) rfl rfl hB13 hA13' hPlaced hBase4 hImgRead hPc13
    obtain ⟨s14, hs14_eq⟩ : ∃ s14, s14 = cpuStep s13 inst_slli_14 := ⟨_, rfl⟩
    have hA14' : StateAgrees e.canRead m14 s14 := hs14_eq ▸ hA14
    have hs14_def : s14 = cpuPut (cpuAdvance s13 2) 13#5 (s13.reg 13#5 <<< 14) := by rw [hs14_eq]; rfl
    have hPc14 : s14.pc = e.base + BitVec.ofNat 64 40 := by
      rw [hs14_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc13, ↓reduceIte]
      rw [BitVec.add_assoc, show 38#64 + 2#64 = 40#64 from rfl]
    have hSp14 : s14.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
      rw [hs14_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp13
    have hA3_14 : s14.reg 13#5 = BitVec.ofNat 64 (maxEffectiveBalance a.preset m a.validator) := by
      rw [hs14_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hA3_13, val_noncomp_shift]
      rw [maxEffectiveBalance_eq _ m a.validator a.out, Bool.eq_false_iff.mpr hc]; rfl
    have hMem14_eq : s14.mem = f2Cpu.mem := by rw [hs14_def, cpuPut_mem, cpuAdvance_mem, hMem13_eq]
    have hPres14 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; obtain ⟨hn0, _, _, _, _, _, hn13⟩ := lp64d_preserved_ne r hr hne2
      rw [hs14_def, cpuPut_reg_ne _ hn0 hn13, cpuAdvance_reg]; exact hPres13 r hr hne2
    obtain ⟨fSail, fCpu, evsTail, hWalkTail, hLenTail, hStkTail, hReadsTail, hWritesTail, hCallsTail,
        hPcF, hPresF, hA0F, hOutF, hUnchF⟩ :=
      eval_post_merge e m a hfix hadmBase hEnt m14 s14 hi lo hB14 hA14' hPlaced hBase4 hImgRead
        (by simpa [hMem14_eq] using hMemF2_code) hPc14 hSp14 hA3_14
        (by simpa [hMem14_eq] using hMemF2_out) (by simpa [hMem14_eq] using hMemF2_ra)
        (by simpa [hMem14_eq] using hMemF2_nonstk) hPres14
    let evsBranch : List Event := [mkEvent s11 inst_lui, mkEvent s12 inst_addi, mkEvent s13 inst_slli_14]
    let evs : List Event := evsPre ++ (evs2 ++ (evsMid0 ++ (evsBranch ++ evsTail)))
    have hWalkMid : SailDWalk e.canRead 0 f2Sail f2Cpu fSail fCpu (evsMid0 ++ (evsBranch ++ evsTail)) := by
      have w13 := SailDWalk.step rfl rfl hw13 hs14_eq hA14' hWalkTail
      have w12 := SailDWalk.step rfl rfl hw12 hs13_eq hA13' w13
      have w11 := SailDWalk.step rfl rfl hw11 hs12_eq hA12' w12
      have w10 := SailDWalk.step rfl rfl hw10 hs11_eq hA11' w11
      have w9  := SailDWalk.step rfl rfl hw9  hs10_eq hA10' w10
      have w8  := SailDWalk.step rfl rfl hw8  hs9_eq  hA9'  w9
      have w7  := SailDWalk.step rfl rfl hw7  hs8_eq  hA8'  w8
      exact SailDWalk.step rfl rfl hw6 hs7_eq hA7' w7
    have hWalkC2 := hWalk2 fSail fCpu (evsMid0 ++ (evsBranch ++ evsTail)) hWalkMid
    have hWalkAll : SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs := by
      have w5 := SailDWalk.call rfl hw5 hs6_eq hA6' hWalkC2
      have w4 := SailDWalk.step rfl rfl hw4 hs5_eq hA5' w5
      have w3 := SailDWalk.step rfl rfl hw3 hs4_eq hA4' w4
      have w2 := SailDWalk.step rfl rfl hw2 hs3_eq hA3' w3
      have w1 := SailDWalk.step rfl rfl hw1 hs2_eq hA2' w2
      exact SailDWalk.step rfl rfl hw0 hs1_eq hA1' w1
    have hLen : evs.length = stepBound m a := by
      dsimp only [evs, evsPre, evsMid0, evsBranch, stepBound]
      simp [Bool.eq_false_iff.mpr hc, hLen2, hLenTail]
    have hStkBranch : ∀ ev ∈ evsBranch, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48 := by
      intro ev hev; simp only [evsBranch, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · rw [show (mkEvent s11 inst_lui).sp = e.cpu.reg 2#5 - 32#64 from hSp11, hSp32]; omega
      · rw [show (mkEvent s12 inst_addi).sp = e.cpu.reg 2#5 - 32#64 from hSp12, hSp32]; omega
      · rw [show (mkEvent s13 inst_slli_14).sp = e.cpu.reg 2#5 - 32#64 from hSp13, hSp32]; omega
    have hStk : stackUse e evs ≤ 48 := by
      apply stackUse_le_of_all; intro ev hev
      dsimp only [evs] at hev; simp only [List.mem_append] at hev
      rcases hev with hev | hev | hev | hev | hev
      · exact hStkPre ev hev
      · exact hStk2 ev hev
      · exact hStkMid0 ev hev
      · exact hStkBranch ev hev
      · exact hStkTail ev hev
    have hReadsBranch : dataBytes e false evsBranch = [] := by
      dsimp only [evsBranch, dataBytes]
      simp (config := {decide := true}) [mkEvent, dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt]
    have hWritesBranch : dataBytes e true evsBranch = [] := by
      dsimp only [evsBranch, dataBytes]
      simp (config := {decide := true}) [mkEvent, dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt]
    have hCallsBranch : calls e evsBranch = [] := by
      dsimp only [evsBranch]
      simp only [calls, mkEvent, targetAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt,
        List.filterMap_cons, List.filterMap_nil, Option.map_none]
    have hReads : dataBytes e false evs =
        [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (image e p)) := by
      dsimp only [evs]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hReadsPre, hReads2, hReadsMid0, hReadsBranch, hReadsTail]
      simp
    have hWrites : dataBytes e true evs = (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) := by
      dsimp only [evs]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hWritesPre, hWrites2, hWritesMid0, hWritesBranch, hWritesTail]
      simp
    have hCalls : calls e evs =
        ["lantern_has_compounding_withdrawal_credential", "lantern_is_compounding_withdrawal_credential"] := by
      dsimp only [evs]
      rw [calls_append, calls_append, calls_append, calls_append,
        hCallsPre, hCalls2, hCallsMid0, hCallsBranch, hCallsTail]
      simp [hName2]
    exact ⟨fSail, fCpu, evs, hWalkAll, hLen, hStk, hPcF, hPresF, hA0F, hOutF, hUnchF, hReads, hWrites, hCalls⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt hadm
  change Lantern.Proofs.RISCV64.Contract.Env at e
  rcases hadm with ⟨hfix, hadmBase⟩
  have hExecEq : e.execRun = SailDWalk e.canRead 0 := hfix.2.2.2.2.2.2.1
  obtain ⟨ms, f, evs, hWalk, hLen, hStkLe, hPcRet, hPresRet, hA0Ret, hMemOut, hMemUnch, hReads, hWrites, hCalls⟩ :=
    eval_fn e m a hfix hadmBase hEnt
  refine ⟨⟨⟨ms, f⟩, project e f evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hExecEq]; exact hWalk
  intro f' run' hexec'
  rcases hexec' with ⟨evs', hWalk', rfl⟩
  rw [hExecEq] at hWalk'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hWalk' hWalk
  refine ⟨?_, ⟨hPcRet, hPresRet⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [project, spec, result]
    refine ⟨?_, hMemOut⟩
    have hA0Nat := congrArg BitVec.toNat hA0Ret
    simpa [Status.OK] using hA0Nat
  · intro p hp
    simp only [project, hWrites, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    left; change Within a.out 8 _
    exact addr_within_sub hEnt.2.2.2.1 (off := 0) (by omega) hk
  · intro p hp
    simp only [project, hReads] at hp
    simp only [List.mem_filter, List.mem_singleton] at hp
    rcases hp with ⟨rfl, _⟩
    left; change Within a.validator 128 _
    simpa only [BitVec.add_zero] using addr_within_sub hEnt.2.1 (off := 48) (by omega) (show 0 < 1 by omega)
  · intro p hnw _ hns
    simp only [project]
    exact hMemUnch p hnw hns
  · intro _ p hst; cases hst
  · intro _; rfl
  · simp only [project, hCalls, spec]
    intro c hc; exact hc
  · simp only [project, stackUse, spec]
    exact hStkLe
  · simp only [project, hLen]; exact Nat.le_refl _
  · simp only [project]; trivial

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub hmemPub hex1 hex2
  change Lantern.Proofs.RISCV64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨hfix1, hadm1_base⟩
  rcases hadm2 with ⟨hfix2, hadm2_base⟩
  obtain ⟨ms1, f1', evs1, hw1, hlen1, _, _, _, _, _, _, hreads1, hwrites1, hcalls1⟩ :=
    eval_fn e₁ m₁ a hfix1 hadm1_base he1
  obtain ⟨ms2, f2', evs2, hw2, hlen2, _, _, _, _, _, _, hreads2, hwrites2, hcalls2⟩ :=
    eval_fn e₂ m₂ a hfix2 hadm2_base he2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  have hExecEq1 : e₁.execRun = SailDWalk e₁.canRead 0 := hfix1.2.2.2.2.2.2.1
  have hExecEq2 : e₂.execRun = SailDWalk e₂.canRead 0 := hfix2.2.2.2.2.2.2.1
  rw [hExecEq1] at hw1'
  rw [hExecEq2] at hw2'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw1' hw1
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw2' hw2
  rcases hpub with ⟨hbase, htext, _, hbound, _, _, hsp, _⟩
  have hstk : stack e₁ (addr (a.validator + 48)) ↔ stack e₂ (addr (a.validator + 48)) := by
    have hsp' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hsp
    simp [stack, hsp', hbound]
  have him : image e₁ (addr (a.validator + 48)) ↔ image e₂ (addr (a.validator + 48)) := by
    simp [image, hbase, htext]
  have hm48 : m₁ (addr (a.validator + 48)) = m₂ (addr (a.validator + 48)) := by
    apply hmemPub
    · show Within a.validator 128 (addr (a.validator + 48))
      unfold Within; have hf := he1.2.1; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · intro h; cases h
  have hCompEq : HasCompoundingWithdrawalCredential.hasCompoundingBool m₁ ⟨a.validator, a.out⟩ =
      HasCompoundingWithdrawalCredential.hasCompoundingBool m₂ ⟨a.validator, a.out⟩ := by
    simp only [HasCompoundingWithdrawalCredential.hasCompoundingBool_eq, hm48]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [project, hreads1, hreads2]
    simp only [List.filter_cons, List.filter_nil, hstk, him]
  · simp only [project, hwrites1, hwrites2]
  · simp only [project, hcalls1, hcalls2]
  · rfl
  · simp only [project, hlen1, hlen2, stepBound, hCompEq]

section Witness

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) :
    (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n' = k
    · simp [heq]
    · simp [heq]; exact ih (by omega)

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some (bs[i]'hi) := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [fillBytes, Std.ExtHashMap.get?_eq_getElem?]
    | succ i' =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      simp
      rw [show base + (i' + 1) = (base + 1) + i' by omega]
      exact ih (base + 1) i' (by simp at hi; omega)

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : base ≠ k := by simp at hk; omega
    simp [hne]
    exact ih (base + 1) (by simp at hk; omega)

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by simp [hi]

private def nvBase : Addr := 0x80000000#64
private def nvC2Base : Addr := 0x80000200#64
private def nvC3Base : Addr := 0x80000300#64
private def nvHi : BitVec 20 := 0#20
private def nvLo : BitVec 12 := 0x1f8#12
private def nvHi3 : BitVec 20 := 0#20
private def nvLo3 : BitVec 12 := 0x0f8#12
private def nvRa : Addr := 0x80000400#64
private def nvVal : Nat := 0x80001000
private def nvOut : Nat := 0x80001100
private def nvSp : Addr := 0x80002000#64
private def nvArgs : Args := ⟨.mainnet, nvVal, nvOut⟩

private def nvCallerBytes : List (BitVec 8) :=
  (List.range 52).map (linkedByte nvHi nvLo)

private theorem nvCallerBytes_length : nvCallerBytes.length = 52 := by simp [nvCallerBytes]

private theorem nvCallerBytes_eq (i : Nat) (hi : i < 52) :
    nvCallerBytes[i]' (by rw [nvCallerBytes_length]; exact hi) = linkedByte nvHi nvLo i := by
  simp [nvCallerBytes]

private def nvC2Bytes : List (BitVec 8) :=
  (List.range 22).map (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte nvHi3 nvLo3)

private theorem nvC2Bytes_length : nvC2Bytes.length = 22 := by simp [nvC2Bytes]

private theorem nvC2Bytes_eq (i : Nat) (hi : i < 22) :
    nvC2Bytes[i]' (by rw [nvC2Bytes_length]; exact hi) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte nvHi3 nvLo3 i := by
  simp [nvC2Bytes]

private def nvC3Bytes : List (BitVec 8) :=
  (List.range 16).map (fun i => C3Bytes[i]!.toBitVec)

private theorem nvC3Bytes_length : nvC3Bytes.length = 16 := by simp [nvC3Bytes]

private theorem nvC3Bytes_eq (i : Nat) (hi : i < 16) :
    nvC3Bytes[i]' (by rw [nvC3Bytes_length]; exact hi) = C3Bytes[i]!.toBitVec := by
  simp [nvC3Bytes]

private def nvMem : Lantern.Reference.Memory := fun p =>
  let n := p.toNat
  if 0x80000000 ≤ n ∧ n < 0x80000000 + 52 then nvCallerBytes[n - 0x80000000]!
  else if 0x80000200 ≤ n ∧ n < 0x80000200 + 22 then nvC2Bytes[n - 0x80000200]!
  else if 0x80000300 ≤ n ∧ n < 0x80000300 + 16 then nvC3Bytes[n - 0x80000300]!
  else 0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillBytes (fillBytes (fillZeros ∅ 0x80000000 0x2000)
    0x80000000 nvCallerBytes) 0x80000200 nvC2Bytes) 0x80000300 nvC3Bytes

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvVal
      else if r = 11#5 then addr nvOut
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private def canReadPred (a : Addr) (w : Nat) : Bool :=
  decide (0x80000000 ≤ a.toNat ∧ a.toNat + w ≤ 0x80002000)

private def canWritePred (a : Addr) (w : Nat) : Bool :=
  decide (0x80000000 ≤ a.toNat ∧ a.toNat + w ≤ 0x80002000 ∧ ∀ k < w,
    ¬Within nvBase.toNat 52 (a + BitVec.ofNat 64 k) ∧
    ¬Within nvC2Base.toNat 24 (a + BitVec.ofNat 64 k) ∧
    ¬Within nvC3Base.toNat 16 (a + BitVec.ofNat 64 k))

private def nvCalleeName (p : Addr) : String :=
  if p = nvC2Base then "lantern_has_compounding_withdrawal_credential"
  else if p = nvC3Base then "lantern_is_compounding_withdrawal_credential"
  else ""

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees canReadPred nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  have hwin : 0x80000000 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80002000 := of_decide_eq_true hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  by_cases h3 : 0x80000300 ≤ p.toNat ∧ p.toNat < 0x80000300 + 16
  · have hlen : p.toNat - 0x80000300 < nvC3Bytes.length := by rw [nvC3Bytes_length]; omega
    have hit := fillBytes_get?_hit
      (fillBytes (fillBytes (fillZeros ∅ 0x80000000 0x2000) 0x80000000 nvCallerBytes) 0x80000200 nvC2Bytes)
      0x80000300 nvC3Bytes (p.toNat - 0x80000300) hlen
    rw [show 0x80000300 + (p.toNat - 0x80000300) = p.toNat by omega] at hit
    rw [hit]; dsimp only [nvMem]
    have h0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 52) := by omega
    have h2 : ¬(0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 22) := by omega
    simp only [h0, h2, h3, and_self, ↓reduceIte]
    exact congrArg some (list_getElem!_eq nvC3Bytes (p.toNat - 0x80000300) hlen).symm
  · rw [fillBytes_get?_miss _ 0x80000300 nvC3Bytes p.toNat (by rw [nvC3Bytes_length]; omega)]
    by_cases h2 : 0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 22
    · have hlen : p.toNat - 0x80000200 < nvC2Bytes.length := by rw [nvC2Bytes_length]; omega
      have hit := fillBytes_get?_hit
        (fillBytes (fillZeros ∅ 0x80000000 0x2000) 0x80000000 nvCallerBytes)
        0x80000200 nvC2Bytes (p.toNat - 0x80000200) hlen
      rw [show 0x80000200 + (p.toNat - 0x80000200) = p.toNat by omega] at hit
      rw [hit]; dsimp only [nvMem]
      have h0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 52) := by omega
      simp only [h0, h2, and_self, ↓reduceIte]
      exact congrArg some (list_getElem!_eq nvC2Bytes (p.toNat - 0x80000200) hlen).symm
    · rw [fillBytes_get?_miss _ 0x80000200 nvC2Bytes p.toNat (by rw [nvC2Bytes_length]; omega)]
      by_cases h0 : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 52
      · have hlen : p.toNat - 0x80000000 < nvCallerBytes.length := by rw [nvCallerBytes_length]; omega
        have hit := fillBytes_get?_hit
          (fillZeros ∅ 0x80000000 0x2000) 0x80000000 nvCallerBytes (p.toNat - 0x80000000) hlen
        rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hit
        rw [hit]; dsimp only [nvMem]
        simp only [h0, and_self, ↓reduceIte]
        exact congrArg some (list_getElem!_eq nvCallerBytes (p.toNat - 0x80000000) hlen).symm
      · rw [fillBytes_get?_miss _ 0x80000000 nvCallerBytes p.toNat (by rw [nvCallerBytes_length]; omega)]
        rw [fillZeros_get? ∅ 0x80000000 0x2000 p.toNat (by omega)]
        simp [nvMem, h0, h2, h3]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBytesLen : bytes0.size = 52 := rfl
  have hC2Len : C2Bytes.size = 22 := rfl
  have hC3Len : C3Bytes.size = 16 := rfl
  have hnvBase : nvBase.toNat = 0x80000000 := rfl
  have hnvC2 : nvC2Base.toNat = 0x80000200 := rfl
  have hnvC3 : nvC3Base.toNat = 0x80000300 := rfl
  have hnvSp : nvSp.toNat = 0x80002000 := rfl
  have hnvReg2 : nvCpu.reg 2 = nvSp := rfl
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 48
      calleeName := nvCalleeName
      view := StateAgrees canReadPred nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase 52 ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi nvLo i
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → canReadPred p 1 = true
      canRead := canReadPred
      canWrite := canWritePred
      execRun := SailDWalk canReadPred 0 }
  have hentry : spec.entry nvMem nvArgs := by
    change entry nvMem nvArgs
    unfold entry Fits Apart nvArgs nvVal nvOut
    decide
  refine ⟨e, nvMem, nvArgs, hentry, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl,
      fun _ ha => by have h := of_decide_eq_true ha; unfold RAMWindow; omega, rfl,
      nvC2Base, nvC3Base, nvHi, nvHi3, nvLo, nvLo3,
      rfl, by simp [e, nvCalleeName],
      by simp [e, nvCalleeName, nvC2Base, nvC3Base],
      by decide, by decide, rfl,
      by unfold RAMWindow; rw [hnvC2]; omega, by decide,
      by decide, by decide,
      fun p hp => by
        unfold Within at hp; rw [hnvC2] at hp
        refine ⟨decide_eq_true (by omega), ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2]; rw [hnvSp]; omega
        · simp only [e, image, Within, hBytesLen]; rw [hnvBase]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]
          intro ⟨_, _, h⟩
          have h0 := h 0 (by omega); simp only [BitVec.add_zero] at h0
          apply h0.2.1; unfold Within; rw [hnvC2]; omega,
      fun p hp => by unfold Within at hp ⊢; rw [hnvC2] at hp; rw [hnvC3]; omega,
      fun i hi => by
        have hi' : i < 22 := by simpa [hC2Len] using hi
        change nvMem (nvC2Base + BitVec.ofNat 64 i) =
          Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte nvHi3 nvLo3 i
        have hnat : (nvC2Base + BitVec.ofNat 64 i).toNat = 0x80000200 + i := by simp [nvC2Base]; omega
        dsimp only [nvMem]; rw [hnat]
        have h0 : ¬(0x80000000 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000000 + 52) := by omega
        have h2 : 0x80000200 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000200 + 22 := by omega
        simp only [h0, h2, and_self, ↓reduceIte]
        rw [show 0x80000200 + i - 0x80000200 = i by omega, list_getElem!_eq nvC2Bytes i (by rw [nvC2Bytes_length]; exact hi')]
        exact nvC2Bytes_eq i hi',
      by unfold RAMWindow; rw [hnvC3]; omega, by decide,
      fun p hp => by
        unfold Within at hp; rw [hnvC3] at hp
        refine ⟨decide_eq_true (by omega), ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2]; rw [hnvSp]; omega
        · simp only [e, image, Within, hBytesLen]; rw [hnvBase]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]
          intro ⟨_, _, h⟩
          have h0 := h 0 (by omega); simp only [BitVec.add_zero] at h0
          apply h0.2.2; unfold Within; rw [hnvC3]; exact hp,
      fun i hi => by
        have hi' : i < 16 := by simpa [hC3Len] using hi
        change nvMem (nvC3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec
        have hnat : (nvC3Base + BitVec.ofNat 64 i).toNat = 0x80000300 + i := by simp [nvC3Base]; omega
        dsimp only [nvMem]; rw [hnat]
        have h0 : ¬(0x80000000 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000000 + 52) := by omega
        have h2 : ¬(0x80000200 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000200 + 22) := by omega
        have h3 : 0x80000300 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000300 + 16 := by omega
        simp only [h0, h2, h3, and_self, ↓reduceIte]
        rw [show 0x80000300 + i - 0x80000300 = i by omega, list_getElem!_eq nvC3Bytes i (by rw [nvC3Bytes_length]; exact hi')]
        exact nvC3Bytes_eq i hi'⟩
  · refine ⟨nvSail_board, nvSail_view,
      ⟨by unfold RAMWindow; rw [hnvBase]; omega, by decide, ?_⟩,
      ?_, fun _ => rfl, by simp [e, nvCpu, nvBase], by decide, ?_, ?_, by decide, rfl, ?_,
      by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hi' : i < 52 := by simpa [hBytesLen] using hi
      change nvMem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi nvLo i
      have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by simp [nvBase]; omega
      have h0 : 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + 52 := by omega
      dsimp only [nvMem]; rw [hnat]; simp only [h0, and_self, ↓reduceIte]
      rw [show 0x80000000 + i - 0x80000000 = i by omega, list_getElem!_eq nvCallerBytes i (by rw [nvCallerBytes_length]; exact hi')]
      exact nvCallerBytes_eq i hi'
    · intro p hp
      simp only [Within, hBytesLen] at hp
      rw [hnvBase] at hp
      exact decide_eq_true (by omega)
    · intro i hi
      simp [argsList] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
    · intro x hx
      simp [argsList, nvArgs, nvVal, nvOut] at hx
      rcases hx with rfl | rfl <;> omega
    · simp only [spec]; change 0x80000000 + 48 ≤ (nvCpu.reg 2).toNat ∧ (nvCpu.reg 2).toNat ≤ 0x100000000
      rw [hnvReg2, hnvSp]; omega
    · intro p hst
      simp only [e, stack, hnvReg2, nvArgs, nvVal, nvOut, spec, readable, writable, Within, image, hBytesLen] at hst ⊢
      rw [hnvBase, hnvSp] at *; omega
    · intro p hw
      simp only [spec, writable, Within, nvArgs, nvOut, image, e, hBytesLen] at hw ⊢
      rw [hnvBase]; omega
    · intro p hst
      simp only [e, stack, hnvReg2] at hst; rw [hnvSp] at hst
      refine ⟨decide_eq_true (by omega), ?_⟩
      simp only [e, canWritePred, decide_eq_true_eq]
      refine ⟨by omega, by omega, ?_⟩
      intro k hk
      unfold Within
      have hpk : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hpk, hnvBase, hnvC2, hnvC3]; omega
    · intro p hr
      simp only [spec, readable, Within, nvArgs, nvVal] at hr
      exact decide_eq_true (by omega)
    · intro p hw
      simp only [spec, writable, Within, nvArgs, nvOut] at hw
      refine ⟨decide_eq_true (by omega), ?_⟩
      simp only [e, canWritePred, decide_eq_true_eq]
      refine ⟨by omega, by omega, ?_⟩
      intro k hk
      unfold Within
      have hpk : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hpk, hnvBase, hnvC2, hnvC3]; omega

end Witness
end Lantern.Proofs.RISCV64.lantern_get_max_effective_balance

namespace Lantern.RISCV64.lantern_get_max_effective_balance

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetMaxEffectiveBalance.Args :=
  Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.GetMaxEffectiveBalance.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.stepBound

theorem equal :
    Lantern.Reference.GetMaxEffectiveBalance.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.equal

theorem publicTrace :
    Lantern.Reference.GetMaxEffectiveBalance.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.GetMaxEffectiveBalance.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.nonVacuity

end Lantern.RISCV64.lantern_get_max_effective_balance
end
