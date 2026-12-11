import LanternReference.IsFullyWithdrawableValidator
import LanternReference.HasEth1WithdrawalCredential
import LanternReference.IsCompoundingWithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternReference.HasExecutionWithdrawalCredential
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_fully_withdrawable_validatorImage
import LanternModels.RISCV64.lantern_has_eth1_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_has_compounding_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_has_execution_withdrawal_credentialImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_has_eth1_withdrawal_credential.Equal
import LanternProofs.RISCV64.lantern_has_execution_withdrawal_credential.Equal

import LanternProofs.RISCV64.lantern_is_fully_withdrawable_validator.ExecTrace

noncomputable section


namespace Lantern.Proofs.RISCV64.lantern_is_fully_withdrawable_validator

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_fully_withdrawable_validator
open Lantern.Reference
open Lantern.Reference.IsFullyWithdrawableValidator
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.IsFullyWithdrawableValidator.spec
abbrev C1Bytes := Lantern.Models.RISCV64.lantern_has_eth1_withdrawal_credential.bytes0
abbrev CExecBytes := Lantern.Models.RISCV64.lantern_has_execution_withdrawal_credential.bytes0
abbrev C2Bytes := Lantern.Models.RISCV64.lantern_has_compounding_withdrawal_credential.bytes0
abbrev C3Bytes := Lantern.Models.RISCV64.lantern_is_compounding_withdrawal_credential.bytes0

def argsList (a : Args) : List Nat := [a.validator, a.balance, a.epoch, a.out]

theorem credBool_eq (m : Lantern.Reference.Memory) (a : Args) :
    credBool m a =
      (if isElectraOrLater a.fork then
        HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩
      else
        HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩) := rfl

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  (if isElectraOrLater a.fork then
    if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 21 else 36
  else 6) +
  (24 + (if u64At m (a.validator + 120) ≤ u64At m a.epoch then 0 else 1) +
    (if 0 < u64At m a.balance then 0 else 1))

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| 0x00000097#32

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| 0x000080e7#32

def linkedByte (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : BitVec 8 :=
  if 14 ≤ i ∧ i < 18 then (auipcWord hi).extractLsb' (8 * (i - 14)) 8
  else if 18 ≤ i ∧ i < 22 then (jalrWord lo).extractLsb' (8 * (i - 18)) 8
  else if 40 ≤ i ∧ i < 44 then (0x0063f363#32 : BitVec 32).extractLsb' (8 * (i - 40)) 8
  else if 50 ≤ i ∧ i < 54 then (0x00031363#32 : BitVec 32).extractLsb' (8 * (i - 50)) 8
  else bytes0[i]!.toBitVec

abbrev i00 : instruction := .Make_instruction_C (.C_ADDI16SP 60#6)
abbrev i01 : instruction := .Make_instruction_C (.C_SDSP (6#6, .Regidx 1#5))
abbrev i02 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5))
abbrev i03 : instruction := .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5))
abbrev i04 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 12#5))
abbrev i05 : instruction := .Make_instruction_C (.C_SDSP (3#6, .Regidx 13#5))
abbrev i06 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 8#8))
abbrev i07 (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
abbrev i08 (lo : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
abbrev i09 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5))
abbrev i10 : instruction := .Make_instruction_C (.C_LDSP (1#6, .Regidx 11#5))
abbrev i11 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 12#5))
abbrev i12 : instruction := .Make_instruction_C (.C_LDSP (3#6, .Regidx 13#5))
abbrev i13 : instruction := .Make_instruction_C (.C_LDSP (4#6, .Regidx 5#5))
abbrev i14 : instruction := .Make_instruction_L (.LOAD (0x078#12, .Regidx 10#5, .Regidx 6#5, false, 8))
abbrev i15 : instruction := .Make_instruction_L (.LOAD (0x000#12, .Regidx 12#5, .Regidx 7#5, false, 8))
abbrev i16 : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 6#5, .Regidx 7#5, .BGEU))
abbrev i17 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 5#5))
abbrev i18 : instruction := .Make_instruction_L (.LOAD (0x000#12, .Regidx 11#5, .Regidx 6#5, false, 8))
abbrev i19 : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 0#5, .Regidx 6#5, .BNE))
abbrev i20 : instruction := i17
abbrev i21 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 13#5, 8))
abbrev i22 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
abbrev i23 : instruction := .Make_instruction_C (.C_LDSP (6#6, .Regidx 1#5))
abbrev i24 : instruction := .Make_instruction_C (.C_ADDI16SP 4#6)
abbrev i25 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

def store64Mem (m : Lantern.Reference.Memory) (a v : BitVec 64) : Lantern.Reference.Memory :=
  ExecTrace.store64Mem m a v

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (6#6, .Regidx 1#5)) => [⟨true, s.reg 2#5 + 48#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 12#5)) => [⟨true, s.reg 2#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (3#6, .Regidx 13#5)) => [⟨true, s.reg 2#5 + 24#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 12#5)) => [⟨false, s.reg 2#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (3#6, .Regidx 13#5)) => [⟨false, s.reg 2#5 + 24#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 5#5)) => [⟨false, s.reg 2#5 + 32#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (6#6, .Regidx 1#5)) => [⟨false, s.reg 2#5 + 48#64, 8⟩]
  | .Make_instruction_L (.LOAD (0x078#12, .Regidx 10#5, .Regidx 6#5, false, 8)) => [⟨false, s.reg 10#5 + 120#64, 8⟩]
  | .Make_instruction_L (.LOAD (0x000#12, .Regidx 12#5, .Regidx 7#5, false, 8)) => [⟨false, s.reg 12#5, 8⟩]
  | .Make_instruction_L (.LOAD (0x000#12, .Regidx 11#5, .Regidx 6#5, false, 8)) => [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 13#5, 8)) => [⟨true, s.reg 13#5, 8⟩]
  | i => ExecTrace.dataAccessesAt s i

def targetAt (s : CPU) : instruction → Option Addr := ExecTrace.targetAt s

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP 60#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (((60#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))
  | .Make_instruction_C (.C_SDSP (6#6, .Regidx 1#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 48#64) (s.reg 1#5) }
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 12#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 16#64) (s.reg 12#5) }
  | .Make_instruction_C (.C_SDSP (3#6, .Regidx 13#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 24#64) (s.reg 13#5) }
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 8#8)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 32#64)
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 2#5 + 16#64))
  | .Make_instruction_C (.C_LDSP (3#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 2#5 + 24#64))
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (read64Mem s.mem (s.reg 2#5 + 32#64))
  | .Make_instruction_L (.LOAD (0x078#12, .Regidx 10#5, .Regidx 6#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 10#5 + 120#64))
  | .Make_instruction_L (.LOAD (0x000#12, .Regidx 12#5, .Regidx 7#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 7#5 (read64Mem s.mem (s.reg 12#5))
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 6#5, .Regidx 7#5, .BGEU)) =>
      { s with pc := if (s.reg 6#5).toNat ≤ (s.reg 7#5).toNat then s.pc + (6#13 : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 0#64
  | .Make_instruction_L (.LOAD (0x000#12, .Regidx 11#5, .Regidx 6#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 0#5, .Regidx 6#5, .BNE)) =>
      { s with pc := if s.reg 6#5 ≠ 0#64 then s.pc + (6#13 : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 13#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 13#5) (s.reg 5#5) }
  | .Make_instruction_C (.C_LDSP (6#6, .Regidx 1#5)) =>
      cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 48#64))
  | .Make_instruction_C (.C_ADDI16SP 4#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (((4#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))
  | i => ExecTrace.cpuStep s i

def isCall : instruction → Bool := ExecTrace.isCall
def isRet : instruction → Bool := ExecTrace.isRet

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

theorem SailDWalk.unique {canRead : Addr → Nat → Bool} {d : Nat}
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
      simp [isRet, ExecTrace.isRet, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₁
      split at hRet₁ <;> cases hRet₁ <;>
        simp [isCall, ExecTrace.isCall, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₂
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
      simp [isRet, ExecTrace.isRet, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₁
      split at hRet₁ <;> cases hRet₁ <;>
        simp [isCall, ExecTrace.isCall, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₂
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isCall, ExecTrace.isCall, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₁
      split at hCall₁ <;> cases hCall₁ <;>
        simp [isRet, ExecTrace.isRet, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isCall, ExecTrace.isCall, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₁
      split at hCall₁ <;> cases hCall₁ <;>
        simp [isRet, ExecTrace.isRet, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₂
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

theorem execInst_compat (s : CPU) (i : instruction) (hi : ExecTrace.isNewCallerInst i = false) :
    isCall i = ExecTrace.isCall i ∧
    isRet i = ExecTrace.isRet i ∧
    cpuStep s i = ExecTrace.cpuStep s i ∧
    mkEvent s i = ExecTrace.mkEvent s i := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · dsimp only [cpuStep]
    split <;> first | (dsimp only [ExecTrace.isNewCallerInst] at hi; cases hi) | rfl
  · dsimp only [mkEvent, ExecTrace.mkEvent]
    congr 1
    dsimp only [dataAccessesAt]
    split <;> first | (dsimp only [ExecTrace.isNewCallerInst] at hi; cases hi) | rfl

theorem dwalk_exec_compose {canRead : Addr → Nat → Bool} {d : Nat}
    {m m1 m' : SailMachine} {s s1 s' : CPU} {evsC evsTail : List Event}
    (wC : ExecTrace.TaggedWalk canRead d m s m1 s1 evsC)
    (wTail : SailDWalk canRead 0 m1 s1 m' s' evsTail) :
    SailDWalk canRead (d + 1) m s m' s' (evsC ++ evsTail) := by
  induction wC with
  | @done m m1 s s1 i hi hr hrun hcpu hag =>
    have hc := execInst_compat s i hi
    simpa only [List.cons_append, List.nil_append, hc.2.2.2] using
      SailDWalk.ret (hc.2.1.trans hr) hrun (hcpu.trans hc.2.2.1.symm) hag wTail
  | @ret d m m1 m2 s s1 s2 i evs hi hr hrun hcpu hag _ ih =>
    have hc := execInst_compat s i hi
    simpa only [List.cons_append, hc.2.2.2] using
      SailDWalk.ret (hc.2.1.trans hr) hrun (hcpu.trans hc.2.2.1.symm) hag (ih wTail)
  | @call d m m1 m2 s s1 s2 i evs hi hc_ hrun hcpu hag _ ih =>
    have hc := execInst_compat s i hi
    simpa only [List.cons_append, hc.2.2.2] using
      SailDWalk.call (hc.1.trans hc_) hrun (hcpu.trans hc.2.2.1.symm) hag (ih wTail)
  | @step d m m1 m2 s s1 s2 i evs hi hnc hnr hrun hcpu hag _ ih =>
    have hc := execInst_compat s i hi
    simpa only [List.cons_append, hc.2.2.2] using
      SailDWalk.step (hc.1.trans hnc) (hc.2.1.trans hnr) hrun (hcpu.trans hc.2.2.1.symm) hag (ih wTail)

def HasForkEnv (e : Env) (fk : Lantern.Models.Fork) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  if isElectraOrLater fk then
    ∃ cExecBase c1Base c2Base c3Base : Addr,
      ∃ hiE hi1 hi2 hi3 : BitVec 20, ∃ loE lo1 lo2 lo3 : BitVec 12,
        relocations1 = [
          ⟨0xe, "lantern_has_execution_withdrawal_credential", "R_RISCV_CALL_PLT"⟩,
          ⟨0x28, ".local+0x2e", "R_RISCV_BRANCH"⟩,
          ⟨0x32, ".local+0x38", "R_RISCV_BRANCH"⟩
        ] ∧
        e.calleeName cExecBase = "lantern_has_execution_withdrawal_credential" ∧
        e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential" ∧
        e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential" ∧
        e.calleeName c3Base = "lantern_is_compounding_withdrawal_credential" ∧
        (e.base + 14#64 + (hiE.signExtend 64 <<< 12)) + loE.signExtend 64 = cExecBase ∧
        (cExecBase + 10#64 + (hi1.signExtend 64 <<< 12)) + lo1.signExtend 64 = c1Base ∧
        (cExecBase + 28#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = c2Base ∧
        (c2Base + 8#64 + (hi3.signExtend 64 <<< 12)) + lo3.signExtend 64 = c3Base ∧
        e.placed = (RAMWindow e.base 68 ∧ e.base.toNat % 4 = 0 ∧
          ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hiE loE i) ∧
        RAMWindow cExecBase 56 ∧ cExecBase.toNat % 4 = 0 ∧
        (∀ p, Within cExecBase.toNat 56 p →
          e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
        (∀ p, Within cExecBase.toNat 56 p →
          ¬Within c1Base.toNat 16 p ∧ ¬Within c2Base.toNat 24 p ∧ ¬Within c3Base.toNat 16 p) ∧
        (∀ i < CExecBytes.size,
          e.cpu.mem (cExecBase + BitVec.ofNat 64 i) = ExecTrace.linkedByte hi1 lo1 hi2 lo2 i) ∧
        RAMWindow c1Base 16 ∧ c1Base.toNat % 4 = 0 ∧
        (∀ p, Within c1Base.toNat 16 p →
          e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
        (∀ i < C1Bytes.size,
          e.cpu.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec) ∧
        RAMWindow c2Base 24 ∧ c2Base.toNat % 4 = 0 ∧
        e.canRead (c2Base + 22#64) 1 = true ∧ e.canRead (c2Base + 23#64) 1 = true ∧
        (∀ p, Within c2Base.toNat 22 p →
          e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
        (∀ p, Within c2Base.toNat 24 p → ¬Within c1Base.toNat 16 p ∧ ¬Within c3Base.toNat 16 p) ∧
        (∀ p, Within c1Base.toNat 16 p → ¬Within c3Base.toNat 16 p) ∧
        (∀ i < C2Bytes.size,
          e.cpu.mem (c2Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i) ∧
        RAMWindow c3Base 16 ∧ c3Base.toNat % 4 = 0 ∧
        (∀ p, Within c3Base.toNat 16 p →
          e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
        (∀ i < C3Bytes.size,
          e.cpu.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)
  else
    ∃ c1Base : Addr, ∃ hi1 : BitVec 20, ∃ lo1 : BitVec 12,
      relocations0 = [
        ⟨0xe, "lantern_has_eth1_withdrawal_credential", "R_RISCV_CALL_PLT"⟩,
        ⟨0x28, ".local+0x2e", "R_RISCV_BRANCH"⟩,
        ⟨0x32, ".local+0x38", "R_RISCV_BRANCH"⟩
      ] ∧
      e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential" ∧
      (e.base + 14#64 + (hi1.signExtend 64 <<< 12)) + lo1.signExtend 64 = c1Base ∧
      e.placed = (RAMWindow e.base 68 ∧ e.base.toNat % 4 = 0 ∧
        ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 i) ∧
      RAMWindow c1Base 16 ∧ c1Base.toNat % 4 = 0 ∧
      (∀ p, Within c1Base.toNat 16 p →
        e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
      (∀ i < C1Bytes.size,
        e.cpu.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec)

def fixEnv (e : Env) : Prop :=
  ∃ fk : Lantern.Models.Fork, HasForkEnv e fk

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasForkEnv e a.fork }

/-! ## Linked Byte Helpers & Decode Lemmas -/

theorem read16_linked (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 1 < 68)
    (hCode : ∀ i < 68, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((linkedByte hi lo (off + 1)).append (linkedByte hi lo off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

theorem read32_linked (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 3 < 68)
    (hCode : ∀ i < 68, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i) :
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

theorem dec_i00 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7139#16).run s = .ok i00 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i00
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

theorem dec_i01 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xf806#16).run s = .ok i01 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i01
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

theorem dec_i02 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe02a#16).run s = .ok i02 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i02
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

theorem dec_i03 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe42e#16).run s = .ok i03 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i03
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

theorem dec_i04 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe832#16).run s = .ok i04 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i04
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

theorem dec_i05 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xec36#16).run s = .ok i05 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i05
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

theorem dec_i06 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x100c#16).run s = .ok i06 s := by
  unfold ext_decode_compressed encdec_compressed_backwards encdec_creg_backwards i06
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_i07 (s : SailMachine) (b : ScalarBoard s) (hi20 : BitVec 20) :
    (ext_decode (auipcWord hi20)).run s = .ok (i07 hi20) s :=
  ExecTrace.dec_auipc s b hi20

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_i08 (s : SailMachine) (b : ScalarBoard s) (lo12 : BitVec 12) :
    (ext_decode (jalrWord lo12)).run s = .ok (i08 lo12) s :=
  ExecTrace.dec_jalr s b lo12

theorem dec_i09 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6502#16).run s = .ok i09 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i09
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

theorem dec_i10 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x65a2#16).run s = .ok i10 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

theorem dec_i11 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6642#16).run s = .ok i11 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i11
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

theorem dec_i12 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x66e2#16).run s = .ok i12 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i12
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

theorem dec_i13 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7282#16).run s = .ok i13 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i13
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_i14 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x07853303#32).run s = .ok i14 s := by
  unfold ext_decode encdec_backwards i14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_i15 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00063383#32).run s = .ok i15 s := by
  unfold ext_decode encdec_backwards i15
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_i16 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x0063f363#32).run s = .ok i16 s := by
  unfold ext_decode encdec_backwards encdec_bop_backwards i16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    show BitVec.extractLsb' 12 (14 - 12 + 1) (0x0063f363#32 : BitVec 32) = 7#3 from rfl,
    ite_false, ite_true]
  congr

theorem dec_i17 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4281#16).run s = .ok i17 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i17
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_i18 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x0005b303#32).run s = .ok i18 s := by
  unfold ext_decode encdec_backwards i18
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_i19 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00031363#32).run s = .ok i19 s := by
  unfold ext_decode encdec_backwards encdec_bop_backwards i19
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    show BitVec.extractLsb' 12 (14 - 12 + 1) (0x00031363#32 : BitVec 32) = 1#3 from rfl,
    ite_false, ite_true]
  congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec_i21 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x0056b023#32).run s = .ok i21 s := by
  unfold ext_decode encdec_backwards i21
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

theorem dec_i22 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok i22 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i22
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

theorem dec_i23 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x70c2#16).run s = .ok i23 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i23
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

theorem dec_i24 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6121#16).run s = .ok i24 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i24
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

theorem dec_i25 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok i25 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i25
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

/-! ## Caller Step Proofs (`bytes0`, 68 bytes) -/

theorem step_i00 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
    (hCode : ∀ i < 68, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some i00) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i00) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc, BitVec.add_zero]; omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 0) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 0) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_zero]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + j < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x7139#16 := by
    rw [hPc, read16_linked s base hi lo 0 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x7139#16 : BitVec 16) = true := by decide
  let exp0 : instruction := .Make_instruction_I (.ITYPE ((60#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported i00).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp0) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp0, i00]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((60#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 i00 exp0 2#5
      (s.reg 2#5 + (((60#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x7139#16 hw16 hrvc i00 (dec_i00 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

theorem step_sdsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 68) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (src : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (off12, .Regidx src, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + off12.signExtend 64) (s.reg src) })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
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
    have hm4 : s.pc.toNat % 4 = 0 := ExecTrace.mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := ExecTrace.mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    ExecTrace.retire_store_8_expanded m s hAgree hBoard 2 inst src 2#5 off12 hWin hAlign hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 hw16val hw16 hrvc inst hdec hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; rfl
  exact ⟨m', hstep, hboard', hagree''⟩

theorem step_i06 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
    (hCode : ∀ i < 68, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 12) :
    ∃ m', stepScalar.run m = .ok (some i06) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i06) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 12 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 12) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 12) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (12 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x100c#16 := by
    rw [hPc, read16_linked s base hi lo 12 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x100c#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_I (.ITYPE (32#12, .Regidx 2#5, .Regidx 11#5, .ADDI))
  have hexpand : (executeSupported i06).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp, i06]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 32#12 2#5 11#5 .ADDI
  dsimp only at hexec
  have ha32 : (32#12 : BitVec 12).signExtend 64 = 32#64 := rfl
  rw [ha32] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 i06 exp 11#5 (s.reg 2#5 + 32#64) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x100c#16 hw16 hrvc i06 (dec_i06 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

theorem step_i07 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
    (hCode : ∀ i < 68, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 14) :
    ∃ m', stepScalar.run m = .ok (some (i07 hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (i07 hi)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 14 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 14 < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := 14) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 14 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (14 + j) < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = auipcWord hi := by
    rw [hPc, read32_linked s base hi lo 14 (by decide) hCode]; simp [linkedByte]; exact ExecTrace.word32_bytes_roundtrip _
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 14 (by decide) hCode]; simp [linkedByte]
    exact ExecTrace.isRVC_of_low3 _ _ (ExecTrace.auipc_low_mod4 hi)
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#5 hi
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 (i07 hi) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 14 + 2 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (14 + 2 + j) < 2 ^ 64)]
      omega)
    (auipcWord hi) hw32 hnrvc (i07 hi) (dec_i07 m hBoard hi) hret
  exact ⟨m', hstep, hboard', hagree'⟩

theorem step_i08 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
    (hCode : ∀ i < 68, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 18)
    (hTargetMod : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (i08 lo)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (i08 lo)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 18 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 18 < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := 18) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 18 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (18 + j) < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = jalrWord lo := by
    rw [hPc, read32_linked s base hi lo 18 (by decide) hCode]; simp [linkedByte]; exact ExecTrace.word32_bytes_roundtrip _
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 18 (by decide) hCode]; simp [linkedByte]
    exact ExecTrace.isRVC_of_low3 _ _ (ExecTrace.jalr_low_mod4 lo)
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    ExecTrace.retire_jalr m s hAgree hBoard 4 lo 1#5 1#5 hTargetMod
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 18 + 2 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (18 + 2 + j) < 2 ^ 64)]
      omega)
    (jalrWord lo) hw32 hnrvc (i08 lo) (dec_i08 m hBoard lo) hret
  have hMask : Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 =
      s.reg 1#5 + lo.signExtend 64 := ExecTrace.sail_update_even _ hTargetMod
  have hagree'' : StateAgrees canRead m' (cpuStep s (i08 lo)) := by
    simpa [cpuStep, ExecTrace.cpuStep, hMask] using hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

theorem step_ldsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 68) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (rd : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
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
    have hm4 : s.pc.toNat % 4 = 0 := ExecTrace.mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := ExecTrace.mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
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

theorem step_load8_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 68) (hoff2 : off % 2 = 0)
    (hw32val : BitVec 32) (inst : instruction) (rs1 rd : Reg) (off12 : BitVec 12)
    (hinst : inst = .Make_instruction_L (.LOAD (off12, .Regidx rs1, .Regidx rd, false, 8)))
    (hdec : (ext_decode hw32val).run m = .ok inst m)
    (hw32 : readValue s.mem s.pc 4 = hw32val)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + off12.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg rs1 + off12.signExtend 64) 8)
    (hAlign : (s.reg rs1 + off12.signExtend 64).toNat % 8 = 0)
    (hSpanMem : canReadSpan canRead (s.reg rs1 + off12.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
  have hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) rd (read64Mem s.mem (s.reg rs1 + off12.signExtend 64))) := by
    rw [hinst]
    exact execute_LOAD8_RAM (setNextPC m (cpuAdvance s 4).pc) s
      rs1 rd off12 hboardNext (hAgree.regs.next _) hramNext hWin hAlign hSpanMem
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 inst rd (read64Mem s.mem (s.reg rs1 + off12.signExtend 64)) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off + 2 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + 2 + j) < 2 ^ 64)]
      omega)
    hw32val hw32 hnrvc inst hdec hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by rwa [hCpuStep]
  exact ⟨m', hstep, hboard', hagree''⟩

theorem step_i16 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
    (hCode : ∀ i < 68, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 40) :
    ∃ m', stepScalar.run m = .ok (some i16) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i16) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 40 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 40 < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := 40) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 40 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (40 + j) < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = 0x0063f363#32 := by
    rw [hPc, read32_linked s base hi lo 40 (by decide) hCode]; simp [linkedByte]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 40 (by decide) hCode]; simp [linkedByte]; decide
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hexec := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) hboardNext
    7#5 6#5 6#13 (by decide) hm2
  have hexec' : (executeSupported i16).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if decide ((s.reg 6#5).toNat ≤ (s.reg 7#5).toNat) then setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.pc + (6#13 : BitVec 13).signExtend 64)
         else setNextPC m (cpuAdvance s 4).pc) := by
    simpa [i16] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch m s hAgree hBoard 4 i16 (decide ((s.reg 6#5).toNat ≤ (s.reg 7#5).toNat)) (s.pc + (6#13 : BitVec 13).signExtend 64) hexec'
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 40 + 2 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (40 + 2 + j) < 2 ^ 64)]
      omega)
    0x0063f363#32 hw32 hnrvc i16 (dec_i16 m hBoard) hret
  have hagree'' : StateAgrees canRead m' (cpuStep s i16) := by simpa [cpuStep] using hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

theorem step_li_t0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 68) (hoff2 : off % 2 = 0)
    (hw16 : readValue s.mem s.pc 2 = 0x4281#16)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some i17) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i17) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := ExecTrace.mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := ExecTrace.mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hrvc : isRVC (0x4281#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 5#5, .ADDI))
  have hexpand : (executeSupported i17).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp, i17]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0#12 0#5 5#5 .ADDI
  dsimp only at hexec
  have hz : s.reg 0#5 + (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  rw [hz] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 i17 exp 5#5 0#64 hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0x4281#16 hw16 hrvc i17 (dec_i17 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

theorem step_i19 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
    (hCode : ∀ i < 68, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 50) :
    ∃ m', stepScalar.run m = .ok (some i19) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i19) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 50 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 50 < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := 50) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 50 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (50 + j) < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = 0x00031363#32 := by
    rw [hPc, read32_linked s base hi lo 50 (by decide) hCode]; simp [linkedByte]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 50 (by decide) hCode]; simp [linkedByte]; decide
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have h0 : s.reg 0#5 = 0#64 := rfl
  have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) hboardNext
    6#5 0#5 6#13 (by decide) hm2
  have hexec' : (executeSupported i19).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if decide (s.reg 6#5 ≠ 0#64) then setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.pc + (6#13 : BitVec 13).signExtend 64)
         else setNextPC m (cpuAdvance s 4).pc) := by
    simpa [i19, h0] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch m s hAgree hBoard 4 i19 (decide (s.reg 6#5 ≠ 0#64)) (s.pc + (6#13 : BitVec 13).signExtend 64) hexec'
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 50 + 2 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (50 + 2 + j) < 2 ^ 64)]
      omega)
    0x00031363#32 hw32 hnrvc i19 (dec_i19 m hBoard) hret
  have hagree'' : StateAgrees canRead m' (cpuStep s i19) := by simpa [cpuStep] using hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

theorem step_i21 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
    (hCode : ∀ i < 68, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 56)
    (hWin : RAMWindow (s.reg 13#5) 8) (hAlign : (s.reg 13#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i21) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i21) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 56 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 56 < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := 56) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 56 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (56 + j) < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = 0x0056b023#32 := by
    rw [hPc, read32_linked s base hi lo 56 (by decide) hCode]; simp [linkedByte]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 56 (by decide) hCode]; simp [linkedByte]; decide
  have ha0 : s.reg 13#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 13#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8 m s hAgree hBoard 5#5 13#5 0#12 (by rwa [ha0]) (by rwa [ha0])
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 56 + 2 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (56 + 2 + j) < 2 ^ 64)]
      omega)
    0x0056b023#32 hw32 hnrvc i21 (dec_i21 m hBoard) hret
  have hagree'' : StateAgrees canRead m' (cpuStep s i21) := by
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; dsimp only [cpuStep, store64Mem]; rw [ha0]; rfl
  exact ⟨m', hstep, hboard', hagree''⟩

theorem step_i22 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
    (hCode : ∀ i < 68, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 60) :
    ∃ m', stepScalar.run m = .ok (some i22) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i22) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 60 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 60 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 60) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 60) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 60 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (60 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hPc, read16_linked s base hi lo 60 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x4501#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported i22).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp, i22]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0#12 0#5 10#5 .ADDI
  dsimp only at hexec
  have hz : s.reg 0#5 + (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  rw [hz] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 i22 exp 10#5 0#64 hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x4501#16 hw16 hrvc i22 (dec_i22 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

theorem step_i24 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
    (hCode : ∀ i < 68, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 64) :
    ∃ m', stepScalar.run m = .ok (some i24) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i24) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 64 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 64 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 64) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 64) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 64 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (64 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x6121#16 := by
    rw [hPc, read16_linked s base hi lo 64 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x6121#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_I (.ITYPE ((4#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported i24).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp, i24]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((4#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 i24 exp 2#5
      (s.reg 2#5 + (((4#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x6121#16 hw16 hrvc i24 (dec_i24 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

theorem step_i25 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 68) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 68 p → canRead p 1 = true)
    (hCode : ∀ i < 68, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 66)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i25) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i25) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 66 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 66 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 66) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := ExecTrace.mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 66 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 66 < 2 ^ 64)] at hm4
    omega
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply ExecTrace.canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 66 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (66 + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := ExecTrace.mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 66 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + 66 < 2 ^ 64)] at hm4
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_linked s base hi lo 66 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported i25).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp, i25, ExecTrace.inst_jr_ra]; rfl
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hregsNext := hAgree.regs.next (cpuAdvance s 2).pc
  have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc := lookup_setNextPC m (cpuAdvance s 2).pc
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    simpa [exp, show zreg = .Regidx 0#5 from rfl] using
      run_JALR_zero next s hregsNext hboardNext 1#5 0#5 (cpuAdvance s 2).pc hlink hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 i25 exp (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0x8082#16 hw16 hrvc i25 (dec_i25 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩


end Lantern.Proofs.RISCV64.lantern_is_fully_withdrawable_validator
end
