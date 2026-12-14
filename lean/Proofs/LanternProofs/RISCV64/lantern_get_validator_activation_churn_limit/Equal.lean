import LanternReference.GetValidatorChurnLimit
import LanternReference.GetValidatorActivationChurnLimit
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_validator_churn_limitImage
import LanternModels.RISCV64.lantern_get_validator_activation_churn_limitImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_get_validator_churn_limit.Equal

/-!
# Equality Proof: `lantern_get_validator_activation_churn_limit` on RISC-V (LP64D)

Genuine Sail-based formal verification for `lantern_get_validator_activation_churn_limit`
(`deneb` x `mainnet`/`minimal`, `bytes0`, 46 bytes, `R_RISCV_CALL_PLT` to
`lantern_get_validator_churn_limit` at `+0xa`, `R_RISCV_BRANCH` at `+0x1a`),
composing directly with `Lantern.RISCV64.lantern_get_validator_churn_limit.equal`.
Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard Lean axioms only.
-/

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_validator_activation_churn_limit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_validator_activation_churn_limit
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem


private abbrev cInstRet := Lantern.RISCV64.lantern_get_validator_churn_limit.instRet
private abbrev cCpuStep := Lantern.RISCV64.lantern_get_validator_churn_limit.cpuStep
private abbrev cDataAccessesAt := Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt
private abbrev cSailWalk := Lantern.RISCV64.lantern_get_validator_churn_limit.SailWalk

private abbrev iAddi16spSub : instruction := .Make_instruction_C (.C_ADDI16SP 61#6)
private abbrev iSdsp4_1     : instruction := .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5))
private abbrev iSdsp0_11    : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5))
private abbrev iSdsp1_12    : instruction := .Make_instruction_C (.C_SDSP (1#6, .Regidx 12#5))
private abbrev iAddi4spn12  : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4#3, 4#8))
private abbrev iAuipc (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
private abbrev iJalr (lo : BitVec 12)  : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
private abbrev iLdsp0_11    : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5))
private abbrev iLdsp2_5     : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 5#5))
private abbrev iLd168       : instruction := .Make_instruction_L (.LOAD (0x0a8#12, .Regidx 11#5, .Regidx 6#5, false, 8))
private abbrev iBgeuCap     : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 5#5, .Regidx 6#5, .BGEU))
private abbrev iCmv5_6      : instruction := .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 6#5))
private abbrev iLdsp1_6     : instruction := .Make_instruction_C (.C_LDSP (1#6, .Regidx 6#5))
private abbrev iSd5_6       : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 6#5, 8))
private abbrev iCli10_0     : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iLdsp4_1     : instruction := .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5))
private abbrev iAddi16spAdd : instruction := .Make_instruction_C (.C_ADDI16SP 3#6)
private abbrev iJrRa        : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5)) => [⟨true, s.reg 2#5 + 32#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5)) => [⟨true, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_SDSP (1#6, .Regidx 12#5)) => [⟨true, s.reg 2#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5)) => [⟨false, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 5#5)) => [⟨false, s.reg 2#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 6#5)) => [⟨false, s.reg 2#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5)) => [⟨false, s.reg 2#5 + 32#64, 8⟩]
  | .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      [{ write := false, address := s.reg 10#5 + 0x30#64, bytes := 8 }]
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, _, false, 8)) =>
      [{ write := false, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }]
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx rs1, 8)) =>
      [{ write := true, address := s.reg rs1, bytes := 8 }]
  | _ => []

def targetAt (s : CPU) : instruction → Option Addr
  | .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)) =>
      some (Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1)
  | _ => none

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP 61#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (((61#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))
  | .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 32#64) (s.reg 1#5) }
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5) (s.reg 11#5) }
  | .Make_instruction_C (.C_SDSP (1#6, .Regidx 12#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 8#64) (s.reg 12#5) }
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4#3, 4#8)) =>
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 2#5 + 16#64)
  | .Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)) =>
      { cpuPut s 1#5 (cpuAdvance s 4).pc with
        pc := Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1 }
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 2#5))
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (read64Mem s.mem (s.reg 2#5 + 16#64))
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 6#5 (read64Mem s.mem (s.reg 2#5 + 8#64))
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5)) =>
      cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 32#64))
  | .Make_instruction_C (.C_ADDI16SP 3#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (((3#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))
  | .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5 + 0x30#64))
  | .Make_instruction_C (.C_SRLI (shamt, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 >>> shamt.toNat)
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x1000#64
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))
  | .Make_instruction_C (.C_LI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64)
  | .Make_instruction_C (.C_BEQZ (14#8, .Cregidx 7#3)) =>
      { s with pc := if s.reg 15#5 = 0#64
          then s.pc + 28#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_B (.BTYPE (10#13, .Regidx 6#5, .Regidx 13#5, .BLTU)) =>
      { s with pc := if (s.reg 13#5).toNat < (s.reg 6#5).toNat
          then s.pc + 10#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (6#13, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      { s with pc := if (s.reg rs2).toNat ≤ (s.reg rs1).toNat
          then s.pc + 6#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_ADDI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64)
  | .Make_instruction_C (.C_J (0x7f3#11)) =>
      { s with pc := s.pc + (-26#64 : Addr) }
  | .Make_instruction_D (.DIV (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, true)) =>
      cpuPut (cpuAdvance s 4) 5#5 (BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 6#5).toNat))
  | .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (s.reg 6#5)
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx rs1, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg rs1) (s.reg 5#5) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

def isCall : instruction → Bool
  | .Make_instruction_J (.JALR (_, .Regidx 1#5, .Regidx 1#5)) => true
  | _ => false

def isRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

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
      unfold isRet at hRet₁; split at hRet₁ <;> cases hRet₁; simp [isCall] at hCall₂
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
      unfold isRet at hRet₁; split at hRet₁ <;> cases hRet₁; simp [isCall] at hCall₂
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      unfold isCall at hCall₁; split at hCall₁ <;> cases hCall₁; simp [isRet] at hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      unfold isCall at hCall₁; split at hCall₁ <;> cases hCall₁; simp [isRet] at hRet₂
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

private theorem cSailWalk_unique {canRead : Addr → Nat → Bool}
    {m0 m1 m2 : SailMachine} {s0 s1 s2 : CPU} {evs1 evs2 : List Event}
    (h1 : Lantern.RISCV64.lantern_get_validator_churn_limit.SailWalk canRead m0 s0 m1 s1 evs1)
    (h2 : Lantern.RISCV64.lantern_get_validator_churn_limit.SailWalk canRead m0 s0 m2 s2 evs2) :
    m1 = m2 ∧ s1 = s2 ∧ evs1 = evs2 := by
  induction h1 generalizing m2 s2 evs2 with
  | last hr1 hs1 hcpu1 _ =>
    cases h2 with
    | last hr2 hs2 hcpu2 _ =>
      rw [hs1] at hs2
      injection hs2 with hopt hm
      injection hopt with hi
      subst hi; subst hm; subst hcpu1; subst hcpu2
      exact ⟨rfl, rfl, rfl⟩
    | step hr2 hs2 _ _ _ =>
      rw [hs1] at hs2
      injection hs2 with hopt _
      injection hopt with hi
      subst hi; rw [hr1] at hr2; contradiction
  | step hr1 hs1 hcpu1 _ _ ih =>
    cases h2 with
    | last hr2 hs2 _ _ =>
      rw [hs1] at hs2
      injection hs2 with hopt _
      injection hopt with hi
      subst hi; rw [hr1] at hr2; contradiction
    | step hr2 hs2 hcpu2 _ hrest2 =>
      rw [hs1] at hs2
      injection hs2 with hopt hm
      injection hopt with hi
      subst hi; subst hm; subst hcpu1; subst hcpu2
      obtain ⟨rfl, rfl, rfl⟩ := ih hrest2
      exact ⟨rfl, rfl, rfl⟩


def DualWalk (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU)
    (mf : SailMachine) (sf : CPU) (evs : List Event) : Prop :=
  cSailWalk canRead m s mf sf evs ∧
  ∀ fm fs evsR, SailDWalk canRead 0 mf sf fm fs evsR → SailDWalk canRead 1 m s fm fs (evs ++ evsR)

inductive DualSeg (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | nil (m : SailMachine) (s : CPU) : DualSeg canRead m s m s []
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      isCall i = false →
      isRet i = false →
      cInstRet i = false →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      cCpuStep s i = cpuStep s i →
      cDataAccessesAt s i = dataAccessesAt s i →
      targetAt s i = none →
      StateAgrees canRead m1 s1 →
      DualSeg canRead m1 s1 m' s' evs →
      DualSeg canRead m s m' s' (⟨s.pc, s.reg 2#5, cDataAccessesAt s i, none⟩ :: evs)

private theorem dual_step {canRead : Addr → Nat → Bool}
    {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event}
    (hcret : cInstRet i = false)
    (hstep : stepScalar.run m = .ok (some i) m1)
    (hcpu : s1 = cCpuStep s i)
    (hag : StateAgrees canRead m1 s1)
    (rest : DualSeg canRead m1 s1 m' s' evs)
    (hic : isCall i = false := by rfl)
    (hiret : isRet i = false := by rfl)
    (hccpu : cCpuStep s i = cpuStep s i := by rfl)
    (hcda : cDataAccessesAt s i = dataAccessesAt s i := by rfl)
    (htgt : targetAt s i = none := by rfl) :
    DualSeg canRead m s m' s' (⟨s.pc, s.reg 2#5, cDataAccessesAt s i, none⟩ :: evs) :=
  DualSeg.step hic hiret hcret hstep (hcpu.trans hccpu) hccpu hcda htgt hag rest

private theorem DualSeg.toDualWalk {canRead : Addr → Nat → Bool}
    {m0 m1 m2 : SailMachine} {s0 s1 s2 : CPU} {evs1 evs2 : List Event}
    (a : DualSeg canRead m0 s0 m1 s1 evs1)
    (b : DualWalk canRead m1 s1 m2 s2 evs2) :
    DualWalk canRead m0 s0 m2 s2 (evs1 ++ evs2) := by
  induction a with
  | nil => exact b
  | @step m m1 _ s s1 _ i _ hic hir hcret hstep hcpu hccpu hcda htgt hag _ ih =>
    have hw := ih b
    refine ⟨Lantern.RISCV64.lantern_get_validator_churn_limit.SailWalk.step hcret hstep (hcpu.trans hccpu.symm) hag hw.1, fun fm fs evsR htail => ?_⟩
    have hev : (⟨s.pc, s.reg 2#5, cDataAccessesAt s i, none⟩ : Event) = mkEvent s i := by
      simp only [mkEvent, hcda, htgt]
    rw [List.cons_append, hev]
    exact SailDWalk.step hic hir hstep hcpu hag (hw.2 fm fs evsR htail)

private theorem dual_last {canRead : Addr → Nat → Bool}
    {m m' : SailMachine} {s s' : CPU} {i : instruction}
    (hcret : cInstRet i = true)
    (hstep : stepScalar.run m = .ok (some i) m')
    (hcpu : s' = cCpuStep s i)
    (hag : StateAgrees canRead m' s')
    (hir : isRet i = true := by rfl)
    (hccpu : cCpuStep s i = cpuStep s i := by rfl)
    (hcda : cDataAccessesAt s i = dataAccessesAt s i := by rfl)
    (htgt : targetAt s i = none := by rfl) :
    DualWalk canRead m s m' s' [⟨s.pc, s.reg 2#5, cDataAccessesAt s i, none⟩] := by
  refine ⟨Lantern.RISCV64.lantern_get_validator_churn_limit.SailWalk.last hcret hstep hcpu hag, fun fm fs evsR htail => ?_⟩
  have hev : (⟨s.pc, s.reg 2#5, cDataAccessesAt s i, none⟩ : Event) = mkEvent s i := by
    simp only [mkEvent, hcda, htgt]
  rw [List.singleton_append, hev]
  exact SailDWalk.ret hir hstep (hcpu.trans hccpu) hag htail

/-! ## Callee Symbolic Execution (`CalleeHelper`, dual `cSailWalk` + `SailDWalk`) -/


private theorem dual_walk_step {canRead : Addr → Nat → Bool}
    {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event}
    (hcret : cInstRet i = false)
    (hstep : stepScalar.run m = .ok (some i) m1)
    (hcpu : s1 = cCpuStep s i)
    (hag : StateAgrees canRead m1 s1)
    (rest : DualWalk canRead m1 s1 m' s' evs)
    (hic : isCall i = false := by rfl)
    (hiret : isRet i = false := by rfl)
    (hccpu : cCpuStep s i = cpuStep s i := by rfl)
    (hcda : cDataAccessesAt s i = dataAccessesAt s i := by rfl)
    (htgt : targetAt s i = none := by rfl) :
    DualWalk canRead m s m' s' (⟨s.pc, s.reg 2#5, cDataAccessesAt s i, none⟩ :: evs) :=
  (dual_step hcret hstep hcpu hag (.nil m1 s1) hic hiret hccpu hcda htgt).toDualWalk rest

namespace CalleeHelper

open Lantern.Reference.GetValidatorChurnLimit
open Lantern.RISCV64.lantern_get_validator_churn_limit hiding cpuStep dataAccessesAt instRet SailWalk spec argsList


def lHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p (off + 1) +++ linkedByte p off)

def lWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p (off + 3) +++ linkedByte p (off + 2)) +++
    linkedByte p (off + 1)) +++ linkedByte p off)

private theorem presetText_le_fetchText (p : Preset) :
    presetTextBytes p ≤ fetchTextBytes p := by
  cases p <;> decide

/-! ### Exact Byte Checks -/

private theorem ch_00 (p : Preset) : lHalf p 0 = 0x7914#16          := by cases p <;> decide
private theorem ch_m_02 : lHalf .mainnet 2 = 0x8295#16             := by decide
private theorem cw_m_04 : lWord .mainnet 4 = 0x000808b7#32         := by decide
private theorem cw_m_08 : lWord .mainnet 8 = 0x13088893#32         := by decide
private theorem ch_m_0c : lHalf .mainnet 12 = 0x98aa#16            := by decide
private theorem cw_m_0e : lWord .mainnet 14 = 0x0008b783#32        := by decide
private theorem cw_m_12 : lWord .mainnet 18 = 0x000808b7#32        := by decide
private theorem cw_m_16 : lWord .mainnet 22 = 0x12888893#32        := by decide
private theorem ch_m_1a : lHalf .mainnet 26 = 0x98aa#16            := by decide
private theorem cw_m_1c : lWord .mainnet 28 = 0x0008b703#32        := by decide
private theorem ch_m_20 : lHalf .mainnet 32 = 0x972a#16            := by decide
private theorem ch_m_22 : lHalf .mainnet 34 = 0x4281#16            := by decide

private theorem ch_n_02 : lHalf .minimal 2 = 0x828d#16             := by decide
private theorem ch_n_04 : lHalf .minimal 4 = 0x6885#16             := by decide
private theorem cw_n_06 : lWord .minimal 6 = 0x13088893#32         := by decide
private theorem ch_n_0a : lHalf .minimal 10 = 0x98aa#16            := by decide
private theorem cw_n_0c : lWord .minimal 12 = 0x0008b783#32        := by decide
private theorem ch_n_10 : lHalf .minimal 16 = 0x6885#16            := by decide
private theorem cw_n_12 : lWord .minimal 18 = 0x12888893#32        := by decide
private theorem ch_n_16 : lHalf .minimal 22 = 0x98aa#16            := by decide
private theorem cw_n_18 : lWord .minimal 24 = 0x0008b703#32        := by decide
private theorem ch_n_1c : lHalf .minimal 28 = 0x972a#16            := by decide
private theorem ch_n_1e : lHalf .minimal 30 = 0x4281#16            := by decide

private theorem ch_lp_00 (p : Preset) : lHalf p (loopOff p) = 0xcf91#16         := by cases p <;> decide
private theorem cw_lp_02 (p : Preset) : lWord p (loopOff p + 2) = 0x06873303#32 := by cases p <;> decide
private theorem cw_lp_06 (p : Preset) : lWord p (loopOff p + 6) = 0x07073383#32 := by cases p <;> decide
private theorem cw_lp_0a (p : Preset) : lWord p (loopOff p + 10) = 0x0066e563#32 := by cases p <;> decide
private theorem cw_lp_0e (p : Preset) : lWord p (loopOff p + 14) = 0x0076f363#32 := by cases p <;> decide
private theorem ch_lp_12 (p : Preset) : lHalf p (loopOff p + 18) = 0x0285#16     := by cases p <;> decide
private theorem cw_lp_14 (p : Preset) : lWord p (loopOff p + 20) = 0x08070713#32 := by cases p <;> decide
private theorem ch_lp_18 (p : Preset) : lHalf p (loopOff p + 24) = 0x17fd#16     := by cases p <;> decide
private theorem ch_lp_1a (p : Preset) : lHalf p (loopOff p + 26) = 0xb7dd#16     := by cases p <;> decide

private theorem cw_tl_00 (p : Preset) : lWord p (tailOff p) = 0x0a05b303#32      := by cases p <;> decide
private theorem cw_tl_04 (p : Preset) : lWord p (tailOff p + 4) = 0x0262d2b3#32  := by cases p <;> decide
private theorem cw_tl_08 (p : Preset) : lWord p (tailOff p + 8) = 0x0985b303#32  := by cases p <;> decide
private theorem cw_tl_0c (p : Preset) : lWord p (tailOff p + 12) = 0x0062f363#32 := by cases p <;> decide
private theorem ch_tl_10 (p : Preset) : lHalf p (tailOff p + 16) = 0x829a#16     := by cases p <;> decide
private theorem cw_tl_12 (p : Preset) : lWord p (tailOff p + 18) = 0x00563023#32 := by cases p <;> decide
private theorem ch_tl_16 (p : Preset) : lHalf p (tailOff p + 22) = 0x4501#16     := by cases p <;> decide
private theorem ch_tl_18 (p : Preset) : lHalf p (tailOff p + 24) = 0x8082#16     := by cases p <;> decide

/-! ## Decoded Instructions -/

private abbrev iCldSlot : instruction := .Make_instruction_C (.C_LD (6#5, .Cregidx 2#3, .Cregidx 5#3))
private abbrev iCsrli5  : instruction := .Make_instruction_C (.C_SRLI (5#6, .Cregidx 5#3))
private abbrev iCsrli3  : instruction := .Make_instruction_C (.C_SRLI (3#6, .Cregidx 5#3))
private abbrev iLui80   : instruction := .Make_instruction_U (.UTYPE (0x00080#20, .Regidx 17#5, .LUI))
private abbrev iClui1   : instruction := .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5))
private abbrev iAddi17  (imm12 : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCadd17  : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev iLd15    : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 15#5, false, 8))
private abbrev iLd14    : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 14#5, false, 8))
private abbrev iCadd14  : instruction := .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 10#5))
private abbrev iCli5    : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 5#5))

private abbrev iBeqz    : instruction := .Make_instruction_C (.C_BEQZ (14#8, .Cregidx 7#3))
private abbrev iLdAct   : instruction := .Make_instruction_L (.LOAD (0x068#12, .Regidx 14#5, .Regidx 6#5, false, 8))
private abbrev iLdExit  : instruction := .Make_instruction_L (.LOAD (0x070#12, .Regidx 14#5, .Regidx 7#5, false, 8))
private abbrev iBltu    : instruction := .Make_instruction_B (.BTYPE (10#13, .Regidx 6#5, .Regidx 13#5, .BLTU))
private abbrev iBgeuLp  : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 7#5, .Regidx 13#5, .BGEU))
private abbrev iCaddi5  : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 5#5))
private abbrev iAddi14  : instruction := .Make_instruction_I (.ITYPE (0x080#12, .Regidx 14#5, .Regidx 14#5, .ADDI))
private abbrev iCaddi15 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 15#5))
private abbrev iCj      : instruction := .Make_instruction_C (.C_J (0x7f3#11))

private abbrev iLdQuot  : instruction := .Make_instruction_L (.LOAD (0x0a0#12, .Regidx 11#5, .Regidx 6#5, false, 8))
private abbrev iDivu    : instruction := .Make_instruction_D (.DIV (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, true))
private abbrev iLdMin   : instruction := .Make_instruction_L (.LOAD (0x098#12, .Regidx 11#5, .Regidx 6#5, false, 8))
private abbrev iBgeuTl  : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 6#5, .Regidx 5#5, .BGEU))
private abbrev iCmv     : instruction := .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 6#5))
private abbrev iSd      : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8))
private abbrev iCli10   : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iRet     : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

private theorem dec_cldSlot (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7914#16).run m = .ok iCldSlot m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldSlot
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_csrli5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8295#16).run m = .ok iCsrli5 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsrli5
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_csrli3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x828d#16).run m = .ok iCsrli3 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsrli3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lui80 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x000808b7#32).run m = .ok iLui80 m := by
  unfold ext_decode encdec_backwards iLui80
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_clui1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6885#16).run m = .ok iClui1 m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iClui1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_130 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x13088893#32).run m = .ok (iAddi17 0x130#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_128 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x12888893#32).run m = .ok (iAddi17 0x128#12) m := by
  unfold ext_decode encdec_backwards iAddi17
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd17 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok iCadd17 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd17
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b783#32).run m = .ok iLd15 m := by
  unfold ext_decode encdec_backwards iLd15
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0008b703#32).run m = .ok iLd14 m := by
  unfold ext_decode encdec_backwards iLd14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cadd14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x972a#16).run m = .ok iCadd14 m := by
  have hne : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCadd14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cli5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4281#16).run m = .ok iCli5 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_beqz (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xcf91#16).run m = .ok iBeqz m := by
  unfold ext_decode_compressed encdec_compressed_backwards iBeqz
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldAct (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x06873303#32).run m = .ok iLdAct m := by
  unfold ext_decode encdec_backwards iLdAct
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldExit (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x07073383#32).run m = .ok iLdExit m := by
  unfold ext_decode encdec_backwards iLdExit
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0066e563#32).run m = .ok iBltu m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeuLp (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0076f363#32).run m = .ok iBgeuLp m := by
  unfold ext_decode encdec_backwards iBgeuLp
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_caddi5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0285#16).run m = .ok iCaddi5 m := by
  have hne : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x08070713#32).run m = .ok iAddi14 m := by
  unfold ext_decode encdec_backwards iAddi14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_caddi15 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x17fd#16).run m = .ok iCaddi15 m := by
  have hne : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi15
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_cj (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xb7dd#16).run m = .ok iCj m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCj
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldQuot (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0a05b303#32).run m = .ok iLdQuot m := by
  unfold ext_decode encdec_backwards iLdQuot
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_divu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0262d2b3#32).run m = .ok iDivu m := by
  unfold ext_decode encdec_backwards iDivu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_extM_ok m b, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ldMin (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0985b303#32).run m = .ok iLdMin m := by
  unfold ext_decode encdec_backwards iLdMin
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeuTl (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0062f363#32).run m = .ok iBgeuTl m := by
  unfold ext_decode encdec_backwards iBgeuTl
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cmv (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x829a#16).run m = .ok iCmv m := by
  have hne : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00563023#32).run m = .ok iSd m := by
  unfold ext_decode encdec_backwards iSd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok iCli10 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ret (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iRet m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iRet
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]


private theorem cpuStep_cldSlot (s : CPU) :
    cCpuStep s iCldSlot = cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5 + 0x30#64)) := rfl
private theorem cpuStep_csrli5 (s : CPU) :
    cCpuStep s iCsrli5 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 >>> 5) := rfl
private theorem cpuStep_csrli3 (s : CPU) :
    cCpuStep s iCsrli3 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 >>> 3) := rfl
private theorem cpuStep_lui80 (s : CPU) : cCpuStep s iLui80 = cpuPut (cpuAdvance s 4) 17#5 0x80000#64 := rfl
private theorem cpuStep_clui1 (s : CPU) : cCpuStep s iClui1 = cpuPut (cpuAdvance s 2) 17#5 0x1000#64 := rfl
private theorem cpuStep_addi17 (s : CPU) (imm12 : BitVec 12) :
    cCpuStep s (iAddi17 imm12) = cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + imm12.signExtend 64) := rfl
private theorem cpuStep_cadd17 (s : CPU) :
    cCpuStep s iCadd17 = cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5) := rfl
private theorem cpuStep_ld15 (s : CPU) :
    cCpuStep s iLd15 = cpuPut (cpuAdvance s 4) 15#5 (read64Mem s.mem (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_ld14 (s : CPU) :
    cCpuStep s iLd14 = cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_cadd14 (s : CPU) :
    cCpuStep s iCadd14 = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + s.reg 10#5) := rfl
private theorem cpuStep_cli5 (s : CPU) :
    cCpuStep s iCli5 = cpuPut (cpuAdvance s 2) 5#5 ((0#6 : BitVec 6).signExtend 64) := rfl
private theorem cpuStep_beqz (s : CPU) :
    cCpuStep s iBeqz = { s with pc := if s.reg 15#5 = 0#64 then s.pc + 28#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_ldAct (s : CPU) :
    cCpuStep s iLdAct = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 14#5 + (0x068#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_ldExit (s : CPU) :
    cCpuStep s iLdExit = cpuPut (cpuAdvance s 4) 7#5 (read64Mem s.mem (s.reg 14#5 + (0x070#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_bltu (s : CPU) :
    cCpuStep s iBltu = { s with pc := if (s.reg 13#5).toNat < (s.reg 6#5).toNat then s.pc + 10#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_bgeuLp (s : CPU) :
    cCpuStep s iBgeuLp = { s with pc := if (s.reg 7#5).toNat ≤ (s.reg 13#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_caddi5 (s : CPU) :
    cCpuStep s iCaddi5 = cpuPut (cpuAdvance s 2) 5#5 (s.reg 5#5 + (1#6 : BitVec 6).signExtend 64) := rfl
private theorem cpuStep_addi14 (s : CPU) :
    cCpuStep s iAddi14 = cpuPut (cpuAdvance s 4) 14#5 (s.reg 14#5 + (0x080#12 : BitVec 12).signExtend 64) := rfl
private theorem cpuStep_caddi15 (s : CPU) :
    cCpuStep s iCaddi15 = cpuPut (cpuAdvance s 2) 15#5 (s.reg 15#5 + (0x3f#6 : BitVec 6).signExtend 64) := rfl
private theorem cpuStep_cj (s : CPU) :
    cCpuStep s iCj = { s with pc := s.pc + (-26#64 : Addr) } := rfl
private theorem cpuStep_ldQuot (s : CPU) :
    cCpuStep s iLdQuot = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 11#5 + (0x0a0#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_divu (s : CPU) :
    cCpuStep s iDivu = cpuPut (cpuAdvance s 4) 5#5 (BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 6#5).toNat)) := rfl
private theorem cpuStep_ldMin (s : CPU) :
    cCpuStep s iLdMin = cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 11#5 + (0x098#12 : BitVec 12).signExtend 64)) := rfl
private theorem cpuStep_bgeuTl (s : CPU) :
    cCpuStep s iBgeuTl = { s with pc := if (s.reg 6#5).toNat ≤ (s.reg 5#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_cmv (s : CPU) :
    cCpuStep s iCmv = cpuPut (cpuAdvance s 2) 5#5 (s.reg 6#5) := rfl
private theorem cpuStep_sd (s : CPU) :
    cCpuStep s iSd = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 5#5) } := rfl
private theorem cpuStep_cli10 (s : CPU) :
    cCpuStep s iCli10 = cpuPut (cpuAdvance s 2) 10#5 ((0#6 : BitVec 6).signExtend 64) := rfl
private theorem cpuStep_ret (s : CPU) :
    cCpuStep s iRet = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl


private theorem pc_step (base : Addr) (off delta : Nat) :
    base + BitVec.ofNat 64 off + BitVec.ofNat 64 delta = base + BitVec.ofNat 64 (off + delta) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧
    BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 7#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧
    BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem mask1_eq_of_even (a : Addr) (heven : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : a[0] = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
    simp [h0]
  · simp [hi0, hi]

private theorem calls_append (e : Env) (xs ys : List Event) :
    Contract.calls e (xs ++ ys) = Contract.calls e xs ++ Contract.calls e ys := by
  simp [Contract.calls, List.filterMap_append]

private theorem ramWindow_8_of_pointwise {canRead : Addr → Nat → Bool}
    (hram : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (a : Nat) (hfit : Fits a 8)
    (hall : ∀ j < 8, canRead (addr a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr a) 8 := by
  have h0 := hram _ (hall 0 (by omega))
  have h7 := hram _ (hall 7 (by omega))
  rw [BitVec.add_zero] at h0
  have ha7 : (addr a + BitVec.ofNat 64 7).toNat = (addr a).toNat + 7 := by
    rw [addr_add_nat a 7 (by unfold Fits at hfit; omega)]
    simp [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a + 7 < 2 ^ 64)]
  have h72 := h7.2
  rw [ha7] at h72
  exact ⟨h0.1, by omega⟩

private theorem canReadSpan_of_all {canRead : Addr → Nat → Bool}
    (a : Addr) (n : Nat) (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (a + 1#64) (fun j hj => ?_)⟩
    have hj' := h (j + 1) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact hj'

private theorem code_readValue_2 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p base mem) {off : Nat} (hoff : off + 2 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf p off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]
  rfl

private theorem code_readValue_4 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p base mem) {off : Nat} (hoff : off + 4 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord p off := by
  rw [readValue_four, read32Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have h2 := hpl.2.2 (off + 2) (by omega)
  have h3 := hpl.2.2 (off + 3) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, ha2, ha3, h0, h1, h2, h3]
  rfl

private theorem code_canReadSpan {p : Preset} {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hwin : RAMWindow base (fetchTextBytes p))
    {off n : Nat} (hoff : off + n ≤ fetchTextBytes p) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of_all
  intro j hj
  apply him
  have hno := hwin.noWrap
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : j < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  have hsum2 : base.toNat + off + j < 2 ^ 64 := by omega
  have hadd : ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).toNat = base.toNat + off + j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  unfold Within
  rw [hadd]
  omega

private theorem pc_mod2_zero {p : Preset} {base : Addr} (hba : base.toNat % 4 = 0)
    {off : Nat} (hev : off % 2 = 0) (hwin : RAMWindow base (fetchTextBytes p)) (hoff : off < fetchTextBytes p) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

private theorem base_pre {p : Preset} {base : Addr} {s : CPU} {canRead : Addr → Nat → Bool}
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true) := by
  have hle := presetText_le_fetchText p
  refine ⟨hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by omega),
    hpc ▸ hpl.1.offset (k := off) (size := 4) (by omega),
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun _ => ?_⟩
  rw [hpc, pc_step]
  exact code_canReadSpan him hpl.1 (by omega)

private theorem rvc_pre {p : Preset} {base : Addr} {s : CPU} {canRead : Addr → Nat → Bool}
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) := by
  have hfetch4 : off + 4 ≤ fetchTextBytes p := by
    cases p <;> simp [presetTextBytes, fetchTextBytes] at hoff ⊢ <;> omega
  refine ⟨hpc ▸ pc_mod2_zero hpl.2.1 hev hpl.1 (by omega),
    hpc ▸ hpl.1.offset (k := off) (size := 2) (by omega),
    fun _ => hpc ▸ hpl.1.offset hfetch4,
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun _ => hpc ▸ code_canReadSpan him hpl.1 hfetch4⟩

/-! ## Footprint & Alignment Helpers -/

private theorem state_slot_fits (p : Preset) : beaconStateSlotOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_offset_fits (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_count_offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem config_min_churn_fits :
    minPerEpochChurnLimitOffset + 8 ≤ configSize := by decide

private theorem config_churn_quotient_fits :
    churnLimitQuotientOffset + 8 ≤ configSize := by decide

private theorem fits_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) :
    Fits (a.state + off) 8 := by
  unfold Fits at *; omega

theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  exact addr_within_sub hfit hoff hj

private theorem fits_config_field (a : Args) (hfit : Fits a.config configSize)
    (off : Nat) (hoff : off + 8 ≤ configSize) :
    Fits (a.config + off) 8 := by
  unfold Fits at *; omega

theorem within_config_field (a : Args) (hfit : Fits a.config configSize)
    (off : Nat) (hoff : off + 8 ≤ configSize) (j : Nat) (hj : j < 8) :
    Within a.config configSize (addr (a.config + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  exact addr_within_sub hfit hoff hj

private theorem fits_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {k : Nat} (hk : k < validatorsCount m a) (off : Nat) (hoff : off + 8 ≤ validatorMemBytes) :
    Fits (validatorAddr m a k + off) 8 := by
  unfold Fits at hfit ⊢
  unfold validatorAddr validatorAddrAt validatorsPartOffset validatorMemBytes at *
  have hmul : 128 * (k + 1) ≤ 128 * validatorsCount m a := Nat.mul_le_mul_left 128 hk
  rw [Nat.mul_succ] at hmul
  omega

theorem within_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {k : Nat} (hk : k < validatorsCount m a) (off : Nat) (hoff : off + 8 ≤ validatorMemBytes)
    (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a k + off) + BitVec.ofNat 64 j) := by
  have hmul : validatorMemBytes * k + off + 8 ≤ validatorMemBytes * validatorsCount m a := by
    have : validatorMemBytes * (k + 1) ≤ validatorMemBytes * validatorsCount m a :=
      Nat.mul_le_mul_left validatorMemBytes hk
    rw [Nat.mul_succ] at this
    omega
  unfold Fits at hfit
  unfold validatorAddr validatorAddrAt validatorsPartOffset
  rw [show a.state + validatorsPartOffsetAt a.preset m a.state + validatorMemBytes * k + off =
      (a.state + validatorsPartOffsetAt a.preset m a.state) + (validatorMemBytes * k + off) from by omega]
  exact addr_within_sub
    (base := a.state + validatorsPartOffsetAt a.preset m a.state)
    (off := validatorMemBytes * k + off)
    (j := j) (len := validatorMemBytes * validatorsCount m a) hfit hmul hj

private theorem within_out (a : Args) (hfit : Fits a.out 8) (j : Nat) (hj : j < 8) :
    Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [show a.out = a.out + 0 from (Nat.add_zero a.out).symm]
  exact addr_within_sub (base := a.out) (off := 0) (j := j) (len := 8) hfit (by omega) hj

theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (b : Nat)
    (h : ∀ j < 8, m₁ (addr b + BitVec.ofNat 64 j) = m₂ (addr b + BitVec.ofNat 64 j)) :
    Lantern.Reference.u64At m₁ b = Lantern.Reference.u64At m₂ b := by
  change readLE m₁ b 8 = readLE m₂ b 8
  have hgen : ∀ w ≤ 8, ∀ off,
      (∀ j < w, m₁ (addr (b + off) + BitVec.ofNat 64 j) = m₂ (addr (b + off) + BitVec.ofNat 64 j)) →
      readLE m₁ (b + off) w = readLE m₂ (b + off) w := by
    intro w; induction w with
    | zero => intro _ _ _; rfl
    | succ w ih =>
      intro hw off hsub
      have h0 := hsub 0 (by omega)
      simp only [BitVec.add_zero] at h0
      have hb : byteAt m₁ (b + off) = byteAt m₂ (b + off) := by
        unfold byteAt; rw [h0]
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hk := hsub (j + 1) (by omega)
        have ha1 : addr (b + off) + BitVec.ofNat 64 (j + 1) =
            addr (b + (off + 1)) + BitVec.ofNat 64 j := by
          simp only [addr]
          rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add]
          bv_omega
        rwa [← ha1])
      have hrest' : readLE m₁ (b + off + 1) w = readLE m₂ (b + off + 1) w := by
        simpa [Nat.add_assoc] using hrest
      simp [readLE, hb, hrest']
  have h0 : ∀ j < 8, m₁ (addr (b + 0) + BitVec.ofNat 64 j) = m₂ (addr (b + 0) + BitVec.ofNat 64 j) := by
    simpa only [Nat.add_zero] using h
  simpa only [Nat.add_zero] using hgen 8 (Nat.le_refl 8) 0 h0

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    (fun p => !decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
      (fun p => !decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
  funext p
  have hr2 : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    simp [Contract.stack, hpub.2.2.2.1, hr2]
  have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by
    simp [Contract.image, hpub.1, hpub.2.1]
  simp [hs, hi]

/-! ## Generic Step Lemmas -/

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem step_cldSlot {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x7914#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg 10#5 + 0x30#64) 8)
    (hal : (s.reg 10#5 + 0x30#64).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg 10#5 + 0x30#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iCldSlot) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s iCldSlot) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x7914#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_L (.LOAD (0x30#12, .Regidx 10#5, .Regidx 13#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCldSlot).run next = .ok (.ExecuteAs exp) next := by
    simp [exp, executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have himm : (0x30#12 : BitVec 12).signExtend 64 = 0x30#64 := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (read64Mem s.mem (s.reg 10#5 + 0x30#64))) := by
    have he := execute_LOAD8_RAM next s 10#5 13#5 0x30#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) (himm ▸ hwin) (himm ▸ hal) (himm ▸ hspan)
    simpa [exp, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iCldSlot exp 13#5 (read64Mem s.mem (s.reg 10#5 + 0x30#64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x7914#16 hread2 (by decide) iCldSlot (dec_cldSlot m hboard) hret, hb', hag'⟩

private theorem step_csrli {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (shamt : BitVec 6) (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_SRLI (shamt, .Cregidx 5#3))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_SRLI (shamt, .Cregidx 5#3))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (shamt, .Regidx 13#5, .Regidx 13#5, .SRLI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    simp [ins, exp, executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 >>> shamt.toNat)) := by
    simpa [exp] using exec_SHIFTIOP next s (hagree.regs.next pc') shamt 13#5 13#5 .SRLI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp 13#5 _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_lui {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm : BitVec 20) (rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd ((imm +++ 0#12).signExtend 64)) :=
    exec_UTYPE_LUI next imm rd
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_clui1 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x6885#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iClui1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s iClui1) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x6885#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm20 : BitVec 20 := (1#6 : BitVec 6).signExtend 20
  let exp : instruction := .Make_instruction_U (.UTYPE (imm20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iClui1).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iClui1, exp, imm20]
    simp [executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have himm : (imm20 +++ 0#12).signExtend 64 = 0x1000#64 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 0x1000#64) := by
    simpa [exp, himm] using exec_UTYPE_LUI next imm20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iClui1 exp 17#5 0x1000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x6885#16 hread2 (by decide) iClui1 (dec_clui1 m hboard) hret, hb', hag'⟩

private theorem step_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 + imm12.signExtend 64)) := by
    simpa [ins] using exec_ITYPE next s (hagree.regs.next pc') imm12 rs1 rd .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_c_add {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (rsd rs2 : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rsd, .Regidx rsd, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rsd (s.reg rsd + s.reg rs2)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') rs2 rsd rsd .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rsd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_i_ld_off {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg rs1 + imm12.signExtend 64) 8)
    (hal : (s.reg rs1 + imm12.signExtend 64).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg rs1 + imm12.signExtend 64) 8 = true) :
    let ins := instruction.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))) := by
    simpa [ins] using execute_LOAD8_RAM next s rs1 rd imm12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) hwin hal hspan
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 ins rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_c_li {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (imm6 : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_LI (imm6, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_LI (imm6, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_I (.ITYPE (imm6.signExtend 12, zreg, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    simp [ins, exp, executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have himm_ext : (imm6.signExtend 12).signExtend 64 = imm6.signExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
    by_cases hi12 : i < 12
    · simp [hi12]
    · simp only [hi12, ↓reduceIte]
      have hnot6 : ¬(i < 6) := by omega
      simp only [hnot6, ↓reduceIte]
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
      simp [show 11 < 12 by omega, show ¬(11 < 6) by omega, BitVec.msb_eq_getLsbD_last]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (imm6.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm6.signExtend 12) 0#5 rd .ADDI
    have hz : s.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he
    rw [hz, BitVec.zero_add, himm_ext] at he
    simpa [exp, h0] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_beqz {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0xcf91#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBeqz) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s iBeqz) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xcf91#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm9 : BitVec 9 := (14#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 15#5, .BEQ))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iBeqz).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iBeqz, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 28#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 15#5 = 0#64) then setNextPC next (s.pc + 28#64) else next) := by
    have he := run_BTYPE_BEQ next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 15#5 0#5 imm13 himm2 hm2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 15#5 = 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch_expanded m s hagree hboard 2 iBeqz exp (decide (s.reg 15#5 = 0#64)) (s.pc + 28#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 15#5 = 0#64) = true then s.pc + 28#64 else pc' } = cCpuStep s iBeqz := by
    rw [cpuStep_beqz]
    by_cases hc : s.reg 15#5 = 0#64 <;> simp [hc, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xcf91#16 hread2 (by decide) iBeqz (dec_beqz m hboard) hret, hb', hag'⟩

private theorem step_bltu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 10 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x0066e563#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iBltu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s iBltu) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc (by omega) hev
  have hread4 : readValue s.mem s.pc 4 = 0x0066e563#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by omega)).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m pc')
  have himm : (10#13 : BitVec 13).signExtend 64 = 10#64 := by decide
  have haligned : Sail.BitVec.access (s.pc + (10#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [himm, hpc, pc_step]
    have hno := hpl.1.noWrap
    have hltF : presetTextBytes p < fetchTextBytes p := by cases p <;> decide
    have hsz : presetTextBytes p ≤ 90 := by cases p <;> decide
    have hft : off + 10 < 2 ^ 64 := by omega
    have hsum : base.toNat + (off + 10) < 2 ^ 64 := by omega
    have hnat : (base + BitVec.ofNat 64 (off + 10)).toNat = base.toNat + (off + 10) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hft, Nat.mod_eq_of_lt hsum]
    have hev0 : (base + BitVec.ofNat 64 (off + 10))[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hnat]
      have h4 := hpl.2.1
      exact decide_eq_false (by omega)
    simp [Sail.BitVec.access, hev0]
  have hexec0 := exec_BLTU next s (hagree.regs.next pc') hboardNext.bare 10#13 6#5 13#5 haligned
  rw [himm] at hexec0
  have hexec : (executeSupported iBltu).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 13#5).toNat < (s.reg 6#5).toNat) = true then
          setNextPC next (s.pc + 10#64)
        else next) := by
    simpa [iBltu, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 iBltu (decide ((s.reg 13#5).toNat < (s.reg 6#5).toNat))
      (s.pc + 10#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 13#5).toNat < (s.reg 6#5).toNat) = true
        then s.pc + 10#64 else pc' } = cCpuStep s iBltu := by
    rw [cpuStep_bltu]
    by_cases hcmp : (s.reg 13#5).toNat < (s.reg 6#5).toNat <;> simp [hcmp, pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0066e563#32 hread4 hnrvc' iBltu (dec_bltu m hboard) hret, hb', hag'⟩

private theorem step_bgeu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 6 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p off = word) (hnrvc : isRVC (lHalf p off) = false)
    (rs2 rs1 : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_B (.BTYPE (6#13, .Regidx rs2, .Regidx rs1, .BGEU))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_B (.BTYPE (6#13, .Regidx rs2, .Regidx rs1, .BGEU))
    let s' : CPU := { s with pc := if (s.reg rs2).toNat ≤ (s.reg rs1).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc }
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧ ScalarBoard m' ∧ StateAgrees canRead m' s' := by
  intro ins s'
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc (by omega) hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl (by omega)).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm_eq : (6#13 : BitVec 13).signExtend 64 = 6#64 := by decide
  have himm2 : ((6#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat) = true then
          setNextPC next (s.pc + 6#64)
        else next) := by
    have he := run_BTYPE_BGEU next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) rs1 rs2 6#13 himm2 hm2
    rw [himm_eq] at he
    by_cases hc : (s.reg rs2).toNat ≤ (s.reg rs1).toNat
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 ins (decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat))
      (s.pc + 6#64) hexec
  have hcpu : { s with pc := if decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat) = true
        then s.pc + 6#64 else pc' } = s' := by
    by_cases hc : (s.reg rs2).toNat ≤ (s.reg rs1).toNat <;> simp [hc, s', pc']
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc' ins hdec hret, hb', hag'⟩

private theorem step_caddi {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p off = half) (hrvc : isRVC half = true)
    (imm6 : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_ADDI (imm6, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_ADDI (imm6, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s ins) := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_I (.ITYPE (imm6.signExtend 12, .Regidx rd, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    simp [ins, exp, executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have himm_ext : (imm6.signExtend 12).signExtend 64 = imm6.signExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
    by_cases hi12 : i < 12
    · simp [hi12]
    · simp only [hi12, ↓reduceIte]
      have hnot6 : ¬(i < 6) := by omega
      simp only [hnot6, ↓reduceIte]
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
      simp [show 11 < 12 by omega, show ¬(11 < 6) by omega, BitVec.msb_eq_getLsbD_last]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rd + imm6.signExtend 64)) := by
    simpa [exp, himm_ext] using exec_ITYPE next s (hagree.regs.next pc') (imm6.signExtend 12) rd rd .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 ins exp rd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag'⟩

private theorem step_cj {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0xb7dd#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCj) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s iCj) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0xb7dd#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm21 : BitVec 21 := ((0x7f3#11 : BitVec 11) +++ 0#1).signExtend 21
  let exp : instruction := .Make_instruction_J (.JAL (imm21, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCj).run next = .ok (.ExecuteAs exp) next := rfl
  have himm : imm21.signExtend 64 = (-26#64 : Addr) := by decide
  have himm2 : (imm21.signExtend 64).toNat % 2 = 0 := by rw [himm]; decide
  have hexec0 := run_JAL next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 0#5 imm21 pc'
    (lookup_setNextPC m pc') himm2 hm2
  rw [himm] at hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iCj exp _ hexp hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0xb7dd#16 hread2 (by decide) iCj (dec_cj m hboard) hret, hb', hag'⟩

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0
    apply hnz
    apply BitVec.eq_of_toNat_eq
    exact Int.ofNat.inj h0
  have hdiv_lt : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.reg rs1).isLt
  have htrunc : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htdiv : Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tdiv (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tdiv]
    rw [htdiv]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hdiv_int : (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) <
        ((2 ^ (0 + 64 + 1) : Nat) : Int) := by
      exact_mod_cast Nat.lt_trans hdiv_lt (by decide)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hdiv_int, Int.toNat_natCast, Nat.mod_eq_of_lt hdiv_lt]
  simp [executeSupported, executeScalar, execute_DIV, run_map, run_readGpr m s hagree,
    run_writeGpr, hnz_int, Functions.not, htrunc, RETIRE_SUCCESS]

private theorem step_divu {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x0262d2b3#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hnz : s.reg 6#5 ≠ 0#64) :
    ∃ m', stepScalar.run m = .ok (some iDivu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s iDivu) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x0262d2b3#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iDivu).run next =
      .ok (.Retire_Success ())
        (writeGpr next 5#5 (BitVec.ofNat 64 ((s.reg 5#5).toNat / (s.reg 6#5).toNat))) := by
    simpa [iDivu] using exec_DIVU next s (hagree.regs.next pc') 6#5 5#5 5#5 hnz
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iDivu 5#5 _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x0262d2b3#32 hread4 hnrvc' iDivu (dec_divu m hboard) hret, hb', hag'⟩

private theorem step_cmv {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x829a#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iCmv) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s iCmv) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x829a#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, zreg, .Regidx 5#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCmv).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 5#5 (s.reg 6#5)) := by
    have he := exec_RTYPE next s (hagree.regs.next pc') 6#5 0#5 5#5 .ADD
    have hz : s.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he
    rw [hz, BitVec.zero_add] at he
    simpa [exp, h0] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iCmv exp 5#5 (s.reg 6#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x829a#16 hread2 (by decide) iCmv (dec_cmv m hboard) hret, hb', hag'⟩

private theorem step_sd {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (off : Nat) (hoff : off + 4 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lWord p off = 0x00563023#32) (hnrvc : isRVC (lHalf p off) = false)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (ha12 : s.reg 12#5 = addr a.out)
    (hfit : Fits a.out 8) (hal : a.out % 8 = 0)
    (hwin : RAMWindow (addr a.out) 8) :
    ∃ m', stepScalar.run m = .ok (some iSd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s iSd) := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = 0x00563023#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have ha_eq : s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by
    rw [h0, BitVec.add_zero, ha12]
  have hal_a : (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_eq]
    simp [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.out < 2 ^ 64), hal]
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard 5#5 12#5 0#12 (ha_eq ▸ hwin) hal_a
  simp only [h0, BitVec.add_zero] at hag'
  change StateAgrees canRead m' (cCpuStep s iSd) at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    0x00563023#32 hread4 hnrvc' iSd (dec_sd m hboard) hret, hb', hag'⟩

private theorem step_ret {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ presetTextBytes p) (hev : off % 2 = 0)
    (hw : lHalf p off = 0x8082#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cCpuStep s iRet) := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iRet).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 1#5 0#5 pc' (lookup_setNextPC m pc') hra
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iRet exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cCpuStep s iRet := by
    rw [cpuStep_ret, mask1_eq_of_even _ hra]
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) iRet (dec_ret m hboard) hret, hb', hag'⟩

/-! ## Access Trace, Step Count, and Symbolic Execution -/

def preludeAccesses (a : Args) : List DataAccess :=
  [{ write := false, address := addr (a.state + beaconStateSlotOffset), bytes := 8 },
   { write := false, address := addr (a.state + validatorsCountOffset a.preset), bytes := 8 },
   { write := false, address := addr (a.state + validatorsOffset a.preset), bytes := 8 }]

def loopAccesses (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : Nat → List DataAccess
  | 0 => []
  | rem + 1 =>
    { write := false, address := addr (validatorAddr m a idx + validatorActivationEpochOffset), bytes := 8 } ::
    { write := false, address := addr (validatorAddr m a idx + validatorExitEpochOffset), bytes := 8 } ::
    loopAccesses m a (idx + 1) rem

def tailAccesses (a : Args) : List DataAccess :=
  [{ write := false, address := addr (a.config + churnLimitQuotientOffset), bytes := 8 },
   { write := false, address := addr (a.config + minPerEpochChurnLimitOffset), bytes := 8 },
   { write := true, address := addr a.out, bytes := 8 }]

def fullAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  preludeAccesses a ++ loopAccesses m a 0 (validatorsCount m a) ++ tailAccesses a

def loopSteps (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : Nat → Nat
  | 0 => 1
  | rem + 1 =>
    (if currentEpoch m a < validatorActivationEpoch m a idx then 7
     else if validatorExitEpoch m a idx ≤ currentEpoch m a then 8
     else 9) + loopSteps m a (idx + 1) rem

def fullSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  12 + loopSteps m a 0 (validatorsCount m a) +
    (if minPerEpochChurnLimit m a ≤ activeCount m a / churnLimitQuotient m a then 7 else 8)

private theorem loopSteps_bound (m : Lantern.Reference.Memory) (a : Args) (idx rem : Nat) :
    loopSteps m a idx rem ≤ 1 + 9 * rem := by
  induction rem generalizing idx with
  | zero => simp [loopSteps]
  | succ rem ih =>
    simp only [loopSteps]
    have hih := ih (idx + 1)
    split
    · omega
    · split <;> omega

private theorem fullSteps_le_bound (m : Lantern.Reference.Memory) (a : Args) :
    fullSteps m a ≤ stepBound m a := by
  unfold fullSteps stepBound
  have hl := loopSteps_bound m a 0 (validatorsCount m a)
  split <;> omega

private theorem loopAccesses_writes_empty (m : Lantern.Reference.Memory) (a : Args) (rem idx : Nat)
    (acc : DataAccess) (h : acc ∈ loopAccesses m a idx rem) : acc.write = false := by
  induction rem generalizing idx with
  | zero => simp [loopAccesses] at h
  | succ rem ih =>
    simp only [loopAccesses, List.mem_cons] at h
    rcases h with rfl | rfl | hrest
    · rfl
    · rfl
    · exact ih (idx + 1) hrest

private theorem loopAccesses_reads_subset (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (rem idx : Nat) (hsum : idx + rem = validatorsCount m a)
    (acc : DataAccess) (h : acc ∈ loopAccesses m a idx rem) (p : Addr)
    (hp : p ∈ acc.addresses) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p := by
  induction rem generalizing idx with
  | zero => simp [loopAccesses] at h
  | succ rem ih =>
    have hk : idx < validatorsCount m a := by omega
    simp only [loopAccesses, List.mem_cons] at h
    rcases h with rfl | rfl | hrest
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact within_validator_field m a hfit_part hk validatorActivationEpochOffset (by decide) j hj
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact within_validator_field m a hfit_part hk validatorExitEpochOffset (by decide) j hj
    · exact ih (idx + 1) (by omega) hrest

private theorem eval_prelude (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) :
    ∃ mP sP evsP, DualSeg e.canRead e.sail e.cpu mP sP evsP ∧
      evsP.flatMap Event.accesses = preludeAccesses a ∧
      evsP.length = 12 ∧
      Contract.calls e evsP = [] ∧
      (∀ ev ∈ evsP, ev.sp = e.cpu.reg 2#5) ∧
      ScalarBoard mP ∧ StateAgrees e.canRead mP sP ∧
      CodePlaced a.preset e.base sP.mem ∧ (∀ p, sP.mem p = m p) ∧
      sP.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
      sP.reg 1#5 = e.cpu.reg 1#5 ∧
      sP.reg 11#5 = addr a.config ∧
      sP.reg 12#5 = addr a.out ∧
      sP.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) ∧
      sP.reg 14#5 = addr (validatorAddr m a 0) ∧
      sP.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
      sP.reg 5#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, sP.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  have hadm := hAdm.1.2
  obtain ⟨v, _, hpre_eq, hImg⟩ := hAdm.2
  dsimp only [HasImage] at hImg
  rw [hpre_eq] at hImg
  have hBoard0 : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 := by
    rw [← hImg.2.2.2.1]; exact hadm.board
  have hRamAll := hBoard0.2
  have hView0 : StateAgrees e.canRead e.sail e.cpu := by rw [← hImg.2.2.1]; exact hadm.view
  have hPl0 : CodePlaced a.preset e.base e.cpu.mem := by rw [← hImg.2.2.2.2.1]; exact hadm.placed
  have hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    rw [← hImg.2.2.2.2.2.1]; exact hadm.imageRead
  have hMem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    rw [hadm.pc, hImg.2.1]
  have ha0 : e.cpu.reg 10#5 = addr a.state := by
    have h := hadm.argRegs 0 (by simp [argsList, GetValidatorChurnLimit.argsList])
    simpa [argsList, GetValidatorChurnLimit.argsList, addr] using h
  have ha1 : e.cpu.reg 11#5 = addr a.config := by
    have h := hadm.argRegs 1 (by simp [argsList, GetValidatorChurnLimit.argsList])
    simpa [argsList, GetValidatorChurnLimit.argsList, addr] using h
  have ha2 : e.cpu.reg 12#5 = addr a.out := by
    have h := hadm.argRegs 2 (by simp [argsList, GetValidatorChurnLimit.argsList])
    simpa [argsList, GetValidatorChurnLimit.argsList, addr] using h
  have hPres0 : ∀ r ∈ lp64dPreservedRegs, e.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun _ _ => rfl
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hEnt.2.1
  have hast8 : a.state % 8 = 0 := hEnt.1
  have hfit_slot := fits_state_field a hfit_st beaconStateSlotOffset (state_slot_fits a.preset)
  have hal_slot : (e.cpu.reg 10#5 + 0x30#64).toNat % 8 = 0 := by
    rw [ha0, show (0x30#64 : Addr) = BitVec.ofNat 64 beaconStateSlotOffset from rfl,
      addr_add_nat a.state beaconStateSlotOffset (by unfold Fits at hfit_slot; omega)]
    simp only [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_slot; omega : a.state + beaconStateSlotOffset < 2 ^ 64)]
    unfold beaconStateSlotOffset; omega
  have hslot_rd : ∀ j < 8, e.canRead (addr (a.state + beaconStateSlotOffset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inl (within_state_field a hfit_st beaconStateSlotOffset (state_slot_fits a.preset) j hj))
  have hea_slot : e.cpu.reg 10#5 + 0x30#64 = addr (a.state + beaconStateSlotOffset) := by
    rw [ha0, show (0x30#64 : Addr) = BitVec.ofNat 64 beaconStateSlotOffset from rfl,
      addr_add_nat a.state beaconStateSlotOffset (by unfold Fits at hfit_slot; omega)]
  have hwin_slot : RAMWindow (e.cpu.reg 10#5 + 0x30#64) 8 :=
    hea_slot ▸ ramWindow_8_of_pointwise hRamAll _ hfit_slot hslot_rd
  have hspan_slot : canReadSpan e.canRead (e.cpu.reg 10#5 + 0x30#64) 8 = true :=
    hea_slot ▸ canReadSpan_of_all _ 8 hslot_rd
  -- Step 1: c.ld a3, 0x30(a0) at 0
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_cldSlot a.preset e.sail e.cpu e.base 0 (by cases a.preset <;> decide)
      (by decide) (ch_00 a.preset) hBoard0.1 hView0 hPl0 hHim hPc0 hwin_slot hal_slot hspan_slot
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cCpuStep e.cpu iCldSlot := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = cpuPut (cpuAdvance e.cpu 2) 13#5 (read64Mem e.cpu.mem (e.cpu.reg 10#5 + 0x30#64)) := by
    rw [hs1]; exact cpuStep_cldSlot e.cpu
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_cpu]; simp [hPc0]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_cpu]; rfl
  have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hPl0
  have hs1_memM (p : Addr) : s1.mem p = m p := by rw [hs1_mem, hMem0]
  have hs1_10 : s1.reg 10#5 = addr a.state := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha0
  have hs1_11 : s1.reg 11#5 = addr a.config := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha1
  have hs1_12 : s1.reg 12#5 = addr a.out := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha2
  have hs1_13 : s1.reg 13#5 = BitVec.ofNat 64 (stateSlotAt m a.state) := by
    rw [hs1_cpu, cpuPut_reg_eq _ (by decide), hea_slot]
    have hrm : read64Mem e.cpu.mem = read64Mem m := by congr 1; funext p; exact hMem0 p
    rw [hrm]; unfold stateSlotAt
    exact read64Mem_eq_ofNat_u64At m (a.state + beaconStateSlotOffset) hfit_slot
  have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs1_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]
  -- Shared helpers for steps 3..12 parameterized by state after step 2
  have restFrom2 : ∀ (m2 : SailMachine) (s2 : CPU),
      ScalarBoard m2 → StateAgrees e.canRead m2 s2 →
      CodePlaced a.preset e.base s2.mem → (∀ p, s2.mem p = m p) →
      s2.pc = e.base + BitVec.ofNat 64 4 →
      s2.reg 1#5 = e.cpu.reg 1#5 →
      s2.reg 10#5 = addr a.state →
      s2.reg 11#5 = addr a.config →
      s2.reg 12#5 = addr a.out →
      s2.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) →
      (∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mP sP evs, DualSeg e.canRead m2 s2 mP sP evs ∧
        evs.flatMap Event.accesses =
          [{ write := false, address := addr (a.state + validatorsCountOffset a.preset), bytes := 8 },
           { write := false, address := addr (a.state + validatorsOffset a.preset), bytes := 8 }] ∧
        evs.length = 10 ∧
        Contract.calls e evs = [] ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        ScalarBoard mP ∧ StateAgrees e.canRead mP sP ∧
        CodePlaced a.preset e.base sP.mem ∧ (∀ p, sP.mem p = m p) ∧
        sP.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
        sP.reg 1#5 = e.cpu.reg 1#5 ∧
        sP.reg 11#5 = addr a.config ∧
        sP.reg 12#5 = addr a.out ∧
        sP.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) ∧
        sP.reg 14#5 = addr (validatorAddr m a 0) ∧
        sP.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
        sP.reg 5#5 = 0#64 ∧
        (∀ r ∈ lp64dPreservedRegs, sP.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
    intro m2 s2 hb2 hag2 hs2_pl hs2_memM hs2_pc hs2_ra hs2_10 hs2_11 hs2_12 hs2_13 hs2_pres
    have hfit_vc := fits_state_field a hfit_st (validatorsCountOffset a.preset) (validators_count_offset_fits a.preset)
    have hfit_vo := fits_state_field a hfit_st (validatorsOffset a.preset) (validators_offset_fits a.preset)
    have hvc_rd : ∀ j < 8, e.canRead (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hadm.readPerm _ (Or.inl (within_state_field a hfit_st (validatorsCountOffset a.preset) (validators_count_offset_fits a.preset) j hj))
    have hvo_rd : ∀ j < 8, e.canRead (addr (a.state + validatorsOffset a.preset) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hadm.readPerm _ (Or.inl (within_state_field a hfit_st (validatorsOffset a.preset) (validators_offset_fits a.preset) j hj))
    -- Steps 6..12
    have from6 : ∀ (off6 : Nat) (hoff6 : off6 + 4 ≤ presetTextBytes a.preset) (hev6 : off6 % 2 = 0)
        (hw6 : lWord a.preset off6 = 0x0008b783#32)
        (hnrvc6 : isRVC (lHalf a.preset off6) = false)
        (hoff6_add : off6 + 4 = match a.preset with | .mainnet => 18 | .minimal => 16)
        (m6 : SailMachine) (s6 : CPU),
        ScalarBoard m6 → StateAgrees e.canRead m6 s6 →
        CodePlaced a.preset e.base s6.mem → (∀ p, s6.mem p = m p) →
        s6.pc = e.base + BitVec.ofNat 64 off6 →
        s6.reg 1#5 = e.cpu.reg 1#5 →
        s6.reg 10#5 = addr a.state →
        s6.reg 11#5 = addr a.config →
        s6.reg 12#5 = addr a.out →
        s6.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) →
        s6.reg 17#5 = addr (a.state + validatorsCountOffset a.preset) →
        (∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
        ∃ mP sP evs, DualSeg e.canRead m6 s6 mP sP evs ∧
          evs.flatMap Event.accesses =
            [{ write := false, address := addr (a.state + validatorsCountOffset a.preset), bytes := 8 },
             { write := false, address := addr (a.state + validatorsOffset a.preset), bytes := 8 }] ∧
          evs.length = 7 ∧
          Contract.calls e evs = [] ∧
          (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
          ScalarBoard mP ∧ StateAgrees e.canRead mP sP ∧
          CodePlaced a.preset e.base sP.mem ∧ (∀ p, sP.mem p = m p) ∧
          sP.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
          sP.reg 1#5 = e.cpu.reg 1#5 ∧
          sP.reg 11#5 = addr a.config ∧
          sP.reg 12#5 = addr a.out ∧
          sP.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) ∧
          sP.reg 14#5 = addr (validatorAddr m a 0) ∧
          sP.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
          sP.reg 5#5 = 0#64 ∧
          (∀ r ∈ lp64dPreservedRegs, sP.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
      intro off6 hoff6 hev6 hw6 hnrvc6 hoff6_add m6 s6 hb6 hag6 hs6_pl hs6_memM hs6_pc hs6_ra hs6_10 hs6_11 hs6_12 hs6_13 hs6_17 hs6_pres
      have hea_vc : s6.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsCountOffset a.preset) := by
        rw [hs6_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
      have hal_vc : (s6.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
        rw [hea_vc]
        simp only [addr, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold Fits at hfit_vc; omega : a.state + validatorsCountOffset a.preset < 2 ^ 64)]
        cases hp : a.preset <;> simp only [validatorsCountOffset, validatorsOffset] <;> omega
      have hwin_vc : RAMWindow (s6.reg 17#5 + (0#12 : BitVec 12).signExtend 64) 8 :=
        hea_vc ▸ ramWindow_8_of_pointwise hRamAll _ hfit_vc hvc_rd
      have hspan_vc : canReadSpan e.canRead (s6.reg 17#5 + (0#12 : BitVec 12).signExtend 64) 8 = true :=
        hea_vc ▸ canReadSpan_of_all _ 8 hvc_rd
      -- Step 6: ld a5, 0(a7)
      obtain ⟨m7, hstep7, hb7, hag7⟩ :=
        step_i_ld_off a.preset m6 s6 e.base off6 hoff6 hev6 0x0008b783#32 hw6 hnrvc6
          0#12 17#5 15#5 (dec_ld15 m6 hb6) hb6 hag6 hs6_pl hHim hs6_pc hwin_vc hal_vc hspan_vc
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cCpuStep s6 iLd15 := ⟨_, rfl⟩
      rw [← hs7] at hag7
      have hs7_cpu : s7 = cpuPut (cpuAdvance s6 4) 15#5 (read64Mem s6.mem (s6.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
        rw [hs7]; exact cpuStep_ld15 s6
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (off6 + 4) := by
        rw [hs7_cpu]; simp [hs6_pc, pc_step]
      have hs7_mem : s7.mem = s6.mem := by rw [hs7_cpu]; rfl
      have hs7_pl : CodePlaced a.preset e.base s7.mem := hs7_mem ▸ hs6_pl
      have hs7_memM (p : Addr) : s7.mem p = m p := by rw [hs7_mem, hs6_memM]
      have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_ra
      have hs7_10 : s7.reg 10#5 = addr a.state := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_10
      have hs7_11 : s7.reg 11#5 = addr a.config := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_11
      have hs7_12 : s7.reg 12#5 = addr a.out := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_12
      have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs7_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs6_13
      have hs7_15 : s7.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
        rw [hs7_cpu, cpuPut_reg_eq _ (by decide), hea_vc]
        have hrm : read64Mem s6.mem = read64Mem m := by congr 1; funext p; exact hs6_memM p
        rw [hrm]
        exact read64Mem_eq_ofNat_u64At m _ hfit_vc
      have hs7_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs7_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs6_pres r hr
      -- Steps 10..12
      have from10 : ∀ (off10 : Nat) (hoff10 : off10 + 10 ≤ presetTextBytes a.preset) (hev10 : off10 % 2 = 0)
          (hw10 : lWord a.preset off10 = 0x0008b703#32)
          (hnrvc10 : isRVC (lHalf a.preset off10) = false)
          (hw10_4 : lHalf a.preset (off10 + 4) = 0x972a#16)
          (hw10_6 : lHalf a.preset (off10 + 6) = 0x4281#16)
          (hoff10_end : off10 + 8 = loopOff a.preset)
          (m10 : SailMachine) (s10 : CPU),
          ScalarBoard m10 → StateAgrees e.canRead m10 s10 →
          CodePlaced a.preset e.base s10.mem → (∀ p, s10.mem p = m p) →
          s10.pc = e.base + BitVec.ofNat 64 off10 →
          s10.reg 1#5 = e.cpu.reg 1#5 →
          s10.reg 10#5 = addr a.state →
          s10.reg 11#5 = addr a.config →
          s10.reg 12#5 = addr a.out →
          s10.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) →
          s10.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) →
          s10.reg 17#5 = addr (a.state + validatorsOffset a.preset) →
          (∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
          ∃ mP sP evs, DualSeg e.canRead m10 s10 mP sP evs ∧
            evs.flatMap Event.accesses =
              [{ write := false, address := addr (a.state + validatorsOffset a.preset), bytes := 8 }] ∧
            evs.length = 3 ∧
            Contract.calls e evs = [] ∧
            (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
            ScalarBoard mP ∧ StateAgrees e.canRead mP sP ∧
            CodePlaced a.preset e.base sP.mem ∧ (∀ p, sP.mem p = m p) ∧
            sP.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
            sP.reg 1#5 = e.cpu.reg 1#5 ∧
            sP.reg 11#5 = addr a.config ∧
            sP.reg 12#5 = addr a.out ∧
            sP.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) ∧
            sP.reg 14#5 = addr (validatorAddr m a 0) ∧
            sP.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
            sP.reg 5#5 = 0#64 ∧
            (∀ r ∈ lp64dPreservedRegs, sP.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
        intro off10 hoff10 hev10 hw10 hnrvc10 hw10_4 hw10_6 hoff10_end m10 s10 hb10 hag10 hs10_pl hs10_memM hs10_pc hs10_ra hs10_10 hs10_11 hs10_12 hs10_13 hs10_15 hs10_17 hs10_pres
        have hea_vo : s10.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsOffset a.preset) := by
          rw [hs10_17, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
        have hal_vo : (s10.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
          rw [hea_vo]
          simp only [addr, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold Fits at hfit_vo; omega : a.state + validatorsOffset a.preset < 2 ^ 64)]
          cases hp : a.preset <;> simp only [validatorsOffset] <;> omega
        have hwin_vo : RAMWindow (s10.reg 17#5 + (0#12 : BitVec 12).signExtend 64) 8 :=
          hea_vo ▸ ramWindow_8_of_pointwise hRamAll _ hfit_vo hvo_rd
        have hspan_vo : canReadSpan e.canRead (s10.reg 17#5 + (0#12 : BitVec 12).signExtend 64) 8 = true :=
          hea_vo ▸ canReadSpan_of_all _ 8 hvo_rd
        -- Step 10: ld a4, 0(a7)
        obtain ⟨m11, hstep11, hb11, hag11⟩ :=
          step_i_ld_off a.preset m10 s10 e.base off10 (by omega) hev10 0x0008b703#32 hw10 hnrvc10
            0#12 17#5 14#5 (dec_ld14 m10 hb10) hb10 hag10 hs10_pl hHim hs10_pc hwin_vo hal_vo hspan_vo
        obtain ⟨s11, hs11⟩ : ∃ s11, s11 = cCpuStep s10 iLd14 := ⟨_, rfl⟩
        rw [← hs11] at hag11
        have hs11_cpu : s11 = cpuPut (cpuAdvance s10 4) 14#5 (read64Mem s10.mem (s10.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := by
          rw [hs11]; exact cpuStep_ld14 s10
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (off10 + 4) := by
          rw [hs11_cpu]; simp [hs10_pc, pc_step]
        have hs11_mem : s11.mem = s10.mem := by rw [hs11_cpu]; rfl
        have hs11_pl : CodePlaced a.preset e.base s11.mem := hs11_mem ▸ hs10_pl
        have hs11_memM (p : Addr) : s11.mem p = m p := by rw [hs11_mem, hs10_memM]
        have hs11_ra : s11.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_ra
        have hs11_10 : s11.reg 10#5 = addr a.state := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_10
        have hs11_11 : s11.reg 11#5 = addr a.config := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_11
        have hs11_12 : s11.reg 12#5 = addr a.out := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_12
        have hs11_13 : s11.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_13
        have hs11_14 : s11.reg 14#5 = BitVec.ofNat 64 (validatorsPartOffset m a) := by
          rw [hs11_cpu, cpuPut_reg_eq _ (by decide), hea_vo]
          have hrm : read64Mem s10.mem = read64Mem m := by congr 1; funext p; exact hs10_memM p
          rw [hrm]
          exact read64Mem_eq_ofNat_u64At m _ hfit_vo
        have hs11_15 : s11.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs11_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs10_15
        have hs11_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs11_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs10_pres r hr
        -- Step 11: c.add a4, a0
        obtain ⟨m12, hstep12, hb12, hag12⟩ :=
          step_c_add a.preset m11 s11 e.base (off10 + 4) (by omega) (by omega)
            0x972a#16 hw10_4 (by decide) 14#5 10#5 (dec_cadd14 m11 hb11) hb11 hag11 hs11_pl hHim hs11_pc
        obtain ⟨s12, hs12⟩ : ∃ s12, s12 = cCpuStep s11 iCadd14 := ⟨_, rfl⟩
        rw [← hs12] at hag12
        have hs12_cpu : s12 = cpuPut (cpuAdvance s11 2) 14#5 (s11.reg 14#5 + s11.reg 10#5) := by
          rw [hs12]; exact cpuStep_cadd14 s11
        have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (off10 + 6) := by
          rw [hs12_cpu]; simp [hs11_pc, pc_step]
        have hs12_mem : s12.mem = s11.mem := by rw [hs12_cpu]; rfl
        have hs12_pl : CodePlaced a.preset e.base s12.mem := hs12_mem ▸ hs11_pl
        have hs12_memM (p : Addr) : s12.mem p = m p := by rw [hs12_mem, hs11_memM]
        have hs12_ra : s12.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_ra
        have hs12_11 : s12.reg 11#5 = addr a.config := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_11
        have hs12_12 : s12.reg 12#5 = addr a.out := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_12
        have hs12_13 : s12.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_13
        have hs12_14 : s12.reg 14#5 = addr (validatorAddr m a 0) := by
          rw [hs12_cpu, cpuPut_reg_eq _ (by decide), hs11_14, hs11_10]
          have hva0 : validatorAddr m a 0 = a.state + validatorsPartOffset m a := by
            unfold validatorAddr validatorAddrAt validatorsPartOffset; simp
          rw [hva0, BitVec.add_comm]
          exact (BitVec.ofNat_add a.state (validatorsPartOffset m a)).symm
        have hs12_15 : s12.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs12_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs11_15
        have hs12_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs12_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs11_pres r hr
        -- Step 12: c.li t0, 0
        obtain ⟨mP, hstep13, hbP, hagP⟩ :=
          step_c_li a.preset m12 s12 e.base (off10 + 6) (by omega) (by omega)
            0x4281#16 hw10_6 (by decide) 0#6 5#5 (dec_cli5 m12 hb12) hb12 hag12 hs12_pl hHim hs12_pc
        obtain ⟨sP, hsP⟩ : ∃ sP, sP = cCpuStep s12 iCli5 := ⟨_, rfl⟩
        rw [← hsP] at hagP
        have hsP_cpu : sP = cpuPut (cpuAdvance s12 2) 5#5 ((0#6 : BitVec 6).signExtend 64) := by
          rw [hsP]; exact cpuStep_cli5 s12
        have hsP_pc : sP.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
          rw [hsP_cpu]; simp [hs12_pc, pc_step, hoff10_end]
        have hsP_mem : sP.mem = s12.mem := by rw [hsP_cpu]; rfl
        have hsP_pl : CodePlaced a.preset e.base sP.mem := hsP_mem ▸ hs12_pl
        have hsP_memM (p : Addr) : sP.mem p = m p := by rw [hsP_mem, hs12_memM]
        have hsP_ra : sP.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hsP_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_ra
        have hsP_11 : sP.reg 11#5 = addr a.config := by
          rw [hsP_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_11
        have hsP_12 : sP.reg 12#5 = addr a.out := by
          rw [hsP_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_12
        have hsP_13 : sP.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hsP_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_13
        have hsP_14 : sP.reg 14#5 = addr (validatorAddr m a 0) := by
          rw [hsP_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_14
        have hsP_15 : sP.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hsP_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs12_15
        have hsP_5 : sP.reg 5#5 = 0#64 := by
          rw [hsP_cpu, cpuPut_reg_eq _ (by decide)]; rfl
        have hsP_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : sP.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hsP_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]; exact hs12_pres r hr
        refine ⟨mP, sP,
          [⟨s10.pc, s10.reg 2#5, cDataAccessesAt s10 iLd14, none⟩,
           ⟨s11.pc, s11.reg 2#5, cDataAccessesAt s11 iCadd14, none⟩,
           ⟨s12.pc, s12.reg 2#5, cDataAccessesAt s12 iCli5, none⟩],
          dual_step rfl hstep11 hs11 hag11 (dual_step rfl hstep12 hs12 hag12 (dual_step rfl hstep13 hsP hagP (.nil mP sP))),
          ?_, rfl, ?_, ?_, hbP, hagP, hsP_pl, hsP_memM, hsP_pc,
          hsP_ra, hsP_11, hsP_12, hsP_13, hsP_14, hsP_15, hsP_5, hsP_pres⟩
        · simp [Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt, hs10_17]
        · simp [Contract.calls]
        · intro ev hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl
          · exact hs10_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs11_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs12_pres 2 (by simp [lp64dPreservedRegs])
      cases hp : a.preset
      · -- mainnet: off6 = 14, off7 = 18
        rw [hp] at hoff6 hoff6_add hw6 hnrvc6 hs7_pl
        have hoff7 : off6 + 4 = 18 := hoff6_add
        rw [hoff7] at hs7_pc
        -- Step 7 (mainnet): lui a7, 0x80 at 18
        obtain ⟨m8, hstep8, hb8, hag8⟩ :=
          step_lui .mainnet m7 s7 e.base 18 (by decide) (by decide) 0x000808b7#32 cw_m_12 (by decide)
            0x00080#20 17#5 (dec_lui80 m7 hb7) hb7 hag7 hs7_pl (hp ▸ hHim) hs7_pc
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cCpuStep s7 iLui80 := ⟨_, rfl⟩
        rw [← hs8] at hag8
        have hs8_cpu : s8 = cpuPut (cpuAdvance s7 4) 17#5 0x80000#64 := by rw [hs8]; exact cpuStep_lui80 s7
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 22 := by rw [hs8_cpu]; simp [hs7_pc, pc_step]
        have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu]; rfl
        have hs8_pl : CodePlaced .mainnet e.base s8.mem := hs8_mem ▸ hs7_pl
        have hs8_memM (p : Addr) : s8.mem p = m p := by rw [hs8_mem, hs7_memM]
        have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_ra
        have hs8_10 : s8.reg 10#5 = addr a.state := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_10
        have hs8_11 : s8.reg 11#5 = addr a.config := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_11
        have hs8_12 : s8.reg 12#5 = addr a.out := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_12
        have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_13
        have hs8_15 : s8.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_15
        have hs8_17 : s8.reg 17#5 = 0x80000#64 := by rw [hs8_cpu, cpuPut_reg_eq _ (by decide)]
        have hs8_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs8_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs7_pres r hr
        -- Step 8 (mainnet): addi a7, a7, 0x128 at 22
        obtain ⟨m9, hstep9, hb9, hag9⟩ :=
          step_addi .mainnet m8 s8 e.base 22 (by decide) (by decide) 0x12888893#32 cw_m_16 (by decide)
            0x128#12 17#5 17#5 (dec_addi_128 m8 hb8) hb8 hag8 hs8_pl (hp ▸ hHim) hs8_pc
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cCpuStep s8 (iAddi17 0x128#12) := ⟨_, rfl⟩
        rw [← hs9] at hag9
        have hs9_cpu : s9 = cpuPut (cpuAdvance s8 4) 17#5 (s8.reg 17#5 + (0x128#12 : BitVec 12).signExtend 64) := by
          rw [hs9]; exact cpuStep_addi17 s8 0x128#12
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 26 := by rw [hs9_cpu]; simp [hs8_pc, pc_step]
        have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu]; rfl
        have hs9_pl : CodePlaced .mainnet e.base s9.mem := hs9_mem ▸ hs8_pl
        have hs9_memM (p : Addr) : s9.mem p = m p := by rw [hs9_mem, hs8_memM]
        have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_ra
        have hs9_10 : s9.reg 10#5 = addr a.state := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_10
        have hs9_11 : s9.reg 11#5 = addr a.config := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_11
        have hs9_12 : s9.reg 12#5 = addr a.out := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_12
        have hs9_13 : s9.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_13
        have hs9_15 : s9.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_15
        have hs9_17 : s9.reg 17#5 = BitVec.ofNat 64 (validatorsOffset .mainnet) := by
          rw [hs9_cpu, cpuPut_reg_eq _ (by decide), hs8_17]; decide
        have hs9_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs9_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs8_pres r hr
        -- Step 9 (mainnet): c.add a7, a0 at 26
        obtain ⟨m10, hstep10, hb10, hag10⟩ :=
          step_c_add .mainnet m9 s9 e.base 26 (by decide) (by decide)
            0x98aa#16 ch_m_1a (by decide) 17#5 10#5 (dec_cadd17 m9 hb9) hb9 hag9 hs9_pl (hp ▸ hHim) hs9_pc
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cCpuStep s9 iCadd17 := ⟨_, rfl⟩
        rw [← hs10] at hag10
        have hs10_cpu : s10 = cpuPut (cpuAdvance s9 2) 17#5 (s9.reg 17#5 + s9.reg 10#5) := by
          rw [hs10]; exact cpuStep_cadd17 s9
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 28 := by rw [hs10_cpu]; simp [hs9_pc, pc_step]
        have hs10_mem : s10.mem = s9.mem := by rw [hs10_cpu]; rfl
        have hs10_pl : CodePlaced .mainnet e.base s10.mem := hs10_mem ▸ hs9_pl
        have hs10_memM (p : Addr) : s10.mem p = m p := by rw [hs10_mem, hs9_memM]
        have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_ra
        have hs10_10 : s10.reg 10#5 = addr a.state := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_10
        have hs10_11 : s10.reg 11#5 = addr a.config := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_11
        have hs10_12 : s10.reg 12#5 = addr a.out := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_12
        have hs10_13 : s10.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_13
        have hs10_15 : s10.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_15
        have hs10_17 : s10.reg 17#5 = addr (a.state + validatorsOffset .mainnet) := by
          rw [hs10_cpu, cpuPut_reg_eq _ (by decide), hs9_17, hs9_10, BitVec.add_comm]
          have hfit_vo' : Fits (a.state + validatorsOffset .mainnet) 8 := hp ▸ hfit_vo
          exact addr_add_nat a.state (validatorsOffset .mainnet) (by unfold Fits at hfit_vo'; omega)
        have hs10_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs10_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs9_pres r hr
        obtain ⟨mP, sP, evs, hseg, hacc, hlen, hcalls, hsp, hbP, hagP, hplP, hmemP, hpcP,
            hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
          from10 28 (by rw [hp]; decide) (by decide) (hp ▸ cw_m_1c) (by rw [hp]; decide) (hp ▸ ch_m_20) (hp ▸ ch_m_22) (by rw [hp]; decide)
            m10 s10 hb10 hag10 (hp.symm ▸ hs10_pl) hs10_memM hs10_pc hs10_ra hs10_10 hs10_11 hs10_12 hs10_13 hs10_15
            (hp.symm ▸ hs10_17) hs10_pres
        refine ⟨mP, sP,
          ⟨s6.pc, s6.reg 2#5, cDataAccessesAt s6 iLd15, none⟩ ::
          ⟨s7.pc, s7.reg 2#5, cDataAccessesAt s7 iLui80, none⟩ ::
          ⟨s8.pc, s8.reg 2#5, cDataAccessesAt s8 (iAddi17 0x128#12), none⟩ ::
          ⟨s9.pc, s9.reg 2#5, cDataAccessesAt s9 iCadd17, none⟩ :: evs,
          dual_step rfl hstep7 hs7 hag7 (dual_step rfl hstep8 hs8 hag8 (dual_step rfl hstep9 hs9 hag9 (dual_step rfl hstep10 hs10 hag10 hseg))),
          ?_, ?_, ?_, ?_, hbP, hagP, (hp ▸ hplP), hmemP, (hp ▸ hpcP), hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩
        · simp [Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt, hs6_17, hacc, hp]
        · simp [hlen]
        · simp [Contract.calls] at hcalls ⊢; exact hcalls
        · intro ev hev
          simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | hev'
          · exact hs6_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs7_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs8_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs9_pres 2 (by simp [lp64dPreservedRegs])
          · exact hsp ev hev'
      · -- minimal: off6 = 12, off7 = 16
        rw [hp] at hoff6 hoff6_add hw6 hnrvc6 hs7_pl
        have hoff7 : off6 + 4 = 16 := hoff6_add
        rw [hoff7] at hs7_pc
        -- Step 7 (minimal): c.lui a7, 1 at 16
        obtain ⟨m8, hstep8, hb8, hag8⟩ :=
          step_clui1 .minimal m7 s7 e.base 16 (by decide) (by decide) ch_n_10 hb7 hag7 hs7_pl (hp ▸ hHim) hs7_pc
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cCpuStep s7 iClui1 := ⟨_, rfl⟩
        rw [← hs8] at hag8
        have hs8_cpu : s8 = cpuPut (cpuAdvance s7 2) 17#5 0x1000#64 := by rw [hs8]; exact cpuStep_clui1 s7
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 18 := by rw [hs8_cpu]; simp [hs7_pc, pc_step]
        have hs8_mem : s8.mem = s7.mem := by rw [hs8_cpu]; rfl
        have hs8_pl : CodePlaced .minimal e.base s8.mem := hs8_mem ▸ hs7_pl
        have hs8_memM (p : Addr) : s8.mem p = m p := by rw [hs8_mem, hs7_memM]
        have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_ra
        have hs8_10 : s8.reg 10#5 = addr a.state := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_10
        have hs8_11 : s8.reg 11#5 = addr a.config := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_11
        have hs8_12 : s8.reg 12#5 = addr a.out := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_12
        have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_13
        have hs8_15 : s8.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs8_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs7_15
        have hs8_17 : s8.reg 17#5 = 0x1000#64 := by rw [hs8_cpu, cpuPut_reg_eq _ (by decide)]
        have hs8_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs8_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs7_pres r hr
        -- Step 8 (minimal): addi a7, a7, 0x128 at 18
        obtain ⟨m9, hstep9, hb9, hag9⟩ :=
          step_addi .minimal m8 s8 e.base 18 (by decide) (by decide) 0x12888893#32 cw_n_12 (by decide)
            0x128#12 17#5 17#5 (dec_addi_128 m8 hb8) hb8 hag8 hs8_pl (hp ▸ hHim) hs8_pc
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cCpuStep s8 (iAddi17 0x128#12) := ⟨_, rfl⟩
        rw [← hs9] at hag9
        have hs9_cpu : s9 = cpuPut (cpuAdvance s8 4) 17#5 (s8.reg 17#5 + (0x128#12 : BitVec 12).signExtend 64) := by
          rw [hs9]; exact cpuStep_addi17 s8 0x128#12
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 22 := by rw [hs9_cpu]; simp [hs8_pc, pc_step]
        have hs9_mem : s9.mem = s8.mem := by rw [hs9_cpu]; rfl
        have hs9_pl : CodePlaced .minimal e.base s9.mem := hs9_mem ▸ hs8_pl
        have hs9_memM (p : Addr) : s9.mem p = m p := by rw [hs9_mem, hs8_memM]
        have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_ra
        have hs9_10 : s9.reg 10#5 = addr a.state := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_10
        have hs9_11 : s9.reg 11#5 = addr a.config := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_11
        have hs9_12 : s9.reg 12#5 = addr a.out := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_12
        have hs9_13 : s9.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_13
        have hs9_15 : s9.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs9_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs8_15
        have hs9_17 : s9.reg 17#5 = BitVec.ofNat 64 (validatorsOffset .minimal) := by
          rw [hs9_cpu, cpuPut_reg_eq _ (by decide), hs8_17]; decide
        have hs9_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs9_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs8_pres r hr
        -- Step 9 (minimal): c.add a7, a0 at 22
        obtain ⟨m10, hstep10, hb10, hag10⟩ :=
          step_c_add .minimal m9 s9 e.base 22 (by decide) (by decide)
            0x98aa#16 ch_n_16 (by decide) 17#5 10#5 (dec_cadd17 m9 hb9) hb9 hag9 hs9_pl (hp ▸ hHim) hs9_pc
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cCpuStep s9 iCadd17 := ⟨_, rfl⟩
        rw [← hs10] at hag10
        have hs10_cpu : s10 = cpuPut (cpuAdvance s9 2) 17#5 (s9.reg 17#5 + s9.reg 10#5) := by
          rw [hs10]; exact cpuStep_cadd17 s9
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 24 := by rw [hs10_cpu]; simp [hs9_pc, pc_step]
        have hs10_mem : s10.mem = s9.mem := by rw [hs10_cpu]; rfl
        have hs10_pl : CodePlaced .minimal e.base s10.mem := hs10_mem ▸ hs9_pl
        have hs10_memM (p : Addr) : s10.mem p = m p := by rw [hs10_mem, hs9_memM]
        have hs10_ra : s10.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_ra
        have hs10_10 : s10.reg 10#5 = addr a.state := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_10
        have hs10_11 : s10.reg 11#5 = addr a.config := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_11
        have hs10_12 : s10.reg 12#5 = addr a.out := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_12
        have hs10_13 : s10.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_13
        have hs10_15 : s10.reg 15#5 = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs10_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs9_15
        have hs10_17 : s10.reg 17#5 = addr (a.state + validatorsOffset .minimal) := by
          rw [hs10_cpu, cpuPut_reg_eq _ (by decide), hs9_17, hs9_10, BitVec.add_comm]
          have hfit_vo' : Fits (a.state + validatorsOffset .minimal) 8 := hp ▸ hfit_vo
          exact addr_add_nat a.state (validatorsOffset .minimal) (by unfold Fits at hfit_vo'; omega)
        have hs10_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs10_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs9_pres r hr
        obtain ⟨mP, sP, evs, hseg, hacc, hlen, hcalls, hsp, hbP, hagP, hplP, hmemP, hpcP,
            hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
          from10 24 (by rw [hp]; decide) (by decide) (hp ▸ cw_n_18) (by rw [hp]; decide) (hp ▸ ch_n_1c) (hp ▸ ch_n_1e) (by rw [hp]; decide)
            m10 s10 hb10 hag10 (hp.symm ▸ hs10_pl) hs10_memM hs10_pc hs10_ra hs10_10 hs10_11 hs10_12 hs10_13 hs10_15
            (hp.symm ▸ hs10_17) hs10_pres
        refine ⟨mP, sP,
          ⟨s6.pc, s6.reg 2#5, cDataAccessesAt s6 iLd15, none⟩ ::
          ⟨s7.pc, s7.reg 2#5, cDataAccessesAt s7 iClui1, none⟩ ::
          ⟨s8.pc, s8.reg 2#5, cDataAccessesAt s8 (iAddi17 0x128#12), none⟩ ::
          ⟨s9.pc, s9.reg 2#5, cDataAccessesAt s9 iCadd17, none⟩ :: evs,
          dual_step rfl hstep7 hs7 hag7 (dual_step rfl hstep8 hs8 hag8 (dual_step rfl hstep9 hs9 hag9 (dual_step rfl hstep10 hs10 hag10 hseg))),
          ?_, ?_, ?_, ?_, hbP, hagP, (hp ▸ hplP), hmemP, (hp ▸ hpcP), hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩
        · simp [Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt, hs6_17, hacc, hp]
        · simp [hlen]
        · simp [Contract.calls] at hcalls ⊢; exact hcalls
        · intro ev hev
          simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | hev'
          · exact hs6_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs7_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs8_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs9_pres 2 (by simp [lp64dPreservedRegs])
          · exact hsp ev hev'
    -- Steps 3..5: compute a.state + validatorsCountOffset
    cases hp : a.preset
    · -- mainnet: step 3 lui 0x80 at 4, step 4 addi 0x130 at 8, step 5 c.add at 12, then from6 14
      have hpc2' : s2.pc = e.base + BitVec.ofNat 64 4 := hs2_pc
      obtain ⟨m3, hstep3, hb3, hag3⟩ :=
        step_lui .mainnet m2 s2 e.base 4 (by decide) (by decide) 0x000808b7#32 cw_m_04 (by decide)
          0x00080#20 17#5 (dec_lui80 m2 hb2) hb2 hag2 (hp ▸ hs2_pl) (hp ▸ hHim) hpc2'
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cCpuStep s2 iLui80 := ⟨_, rfl⟩
      rw [← hs3] at hag3
      have hs3_cpu : s3 = cpuPut (cpuAdvance s2 4) 17#5 0x80000#64 := by rw [hs3]; exact cpuStep_lui80 s2
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 8 := by rw [hs3_cpu]; simp [hpc2', pc_step]
      have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
      have hs3_pl : CodePlaced .mainnet e.base s3.mem := hs3_mem ▸ (hp ▸ hs2_pl)
      have hs3_memM (p : Addr) : s3.mem p = m p := by rw [hs3_mem, hs2_memM]
      have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_ra
      have hs3_10 : s3.reg 10#5 = addr a.state := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_10
      have hs3_11 : s3.reg 11#5 = addr a.config := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_11
      have hs3_12 : s3.reg 12#5 = addr a.out := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_12
      have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_13
      have hs3_17 : s3.reg 17#5 = 0x80000#64 := by rw [hs3_cpu, cpuPut_reg_eq _ (by decide)]
      have hs3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs2_pres r hr
      -- Step 4 (mainnet): addi a7, a7, 0x130 at 8
      obtain ⟨m4, hstep4, hb4, hag4⟩ :=
        step_addi .mainnet m3 s3 e.base 8 (by decide) (by decide) 0x13088893#32 cw_m_08 (by decide)
          0x130#12 17#5 17#5 (dec_addi_130 m3 hb3) hb3 hag3 hs3_pl (hp ▸ hHim) hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cCpuStep s3 (iAddi17 0x130#12) := ⟨_, rfl⟩
      rw [← hs4] at hag4
      have hs4_cpu : s4 = cpuPut (cpuAdvance s3 4) 17#5 (s3.reg 17#5 + (0x130#12 : BitVec 12).signExtend 64) := by
        rw [hs4]; exact cpuStep_addi17 s3 0x130#12
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 12 := by rw [hs4_cpu]; simp [hs3_pc, pc_step]
      have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]; rfl
      have hs4_pl : CodePlaced .mainnet e.base s4.mem := hs4_mem ▸ hs3_pl
      have hs4_memM (p : Addr) : s4.mem p = m p := by rw [hs4_mem, hs3_memM]
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_ra
      have hs4_10 : s4.reg 10#5 = addr a.state := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_10
      have hs4_11 : s4.reg 11#5 = addr a.config := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_11
      have hs4_12 : s4.reg 12#5 = addr a.out := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_12
      have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_13
      have hs4_17 : s4.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset .mainnet) := by
        rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_17]; decide
      have hs4_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs3_pres r hr
      -- Step 5 (mainnet): c.add a7, a0 at 12
      obtain ⟨m5, hstep5, hb5, hag5⟩ :=
        step_c_add .mainnet m4 s4 e.base 12 (by decide) (by decide)
          0x98aa#16 ch_m_0c (by decide) 17#5 10#5 (dec_cadd17 m4 hb4) hb4 hag4 hs4_pl (hp ▸ hHim) hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cCpuStep s4 iCadd17 := ⟨_, rfl⟩
      rw [← hs5] at hag5
      have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 17#5 (s4.reg 17#5 + s4.reg 10#5) := by
        rw [hs5]; exact cpuStep_cadd17 s4
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 14 := by rw [hs5_cpu]; simp [hs4_pc, pc_step]
      have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
      have hs5_pl : CodePlaced a.preset e.base s5.mem := by rw [hp]; exact hs5_mem ▸ hs4_pl
      have hs5_memM (p : Addr) : s5.mem p = m p := by rw [hs5_mem, hs4_memM]
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_ra
      have hs5_10 : s5.reg 10#5 = addr a.state := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_10
      have hs5_11 : s5.reg 11#5 = addr a.config := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_11
      have hs5_12 : s5.reg 12#5 = addr a.out := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_12
      have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_13
      have hs5_17 : s5.reg 17#5 = addr (a.state + validatorsCountOffset a.preset) := by
        rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hs4_17, hs4_10, BitVec.add_comm, hp]
        have hfit_vc' : Fits (a.state + validatorsCountOffset .mainnet) 8 := hp ▸ hfit_vc
        exact addr_add_nat a.state (validatorsCountOffset .mainnet) (by unfold Fits at hfit_vc'; omega)
      have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs4_pres r hr
      obtain ⟨mP, sP, evs, hseg, hacc, hlen, hcalls, hsp, hbP, hagP, hplP, hmemP, hpcP,
          hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
        from6 14 (by rw [hp]; decide) (by decide) (hp ▸ cw_m_0e) (by rw [hp]; decide) (by rw [hp])
          m5 s5 hb5 hag5 hs5_pl hs5_memM hs5_pc hs5_ra hs5_10 hs5_11 hs5_12 hs5_13 hs5_17 hs5_pres
      refine ⟨mP, sP,
        ⟨s2.pc, s2.reg 2#5, cDataAccessesAt s2 iLui80, none⟩ ::
        ⟨s3.pc, s3.reg 2#5, cDataAccessesAt s3 (iAddi17 0x130#12), none⟩ ::
        ⟨s4.pc, s4.reg 2#5, cDataAccessesAt s4 iCadd17, none⟩ :: evs,
        dual_step rfl hstep3 hs3 hag3 (dual_step rfl hstep4 hs4 hag4 (dual_step rfl hstep5 hs5 hag5 hseg)),
        ?_, ?_, ?_, ?_, hbP, hagP, (hp ▸ hplP), hmemP, (hp ▸ hpcP), hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩
      · simp [Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt, hacc, hp]
      · simp [hlen]
      · simp [Contract.calls] at hcalls ⊢; exact hcalls
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | hev'
        · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
        · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
        · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
        · exact hsp ev hev'
    · -- minimal: step 3 c.lui 1 at 4, step 4 addi 0x130 at 6, step 5 c.add at 10, then from6 12
      have hpc2' : s2.pc = e.base + BitVec.ofNat 64 4 := hs2_pc
      obtain ⟨m3, hstep3, hb3, hag3⟩ :=
        step_clui1 .minimal m2 s2 e.base 4 (by decide) (by decide) ch_n_04 hb2 hag2 (hp ▸ hs2_pl) (hp ▸ hHim) hpc2'
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cCpuStep s2 iClui1 := ⟨_, rfl⟩
      rw [← hs3] at hag3
      have hs3_cpu : s3 = cpuPut (cpuAdvance s2 2) 17#5 0x1000#64 := by rw [hs3]; exact cpuStep_clui1 s2
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by rw [hs3_cpu]; simp [hpc2', pc_step]
      have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
      have hs3_pl : CodePlaced .minimal e.base s3.mem := hs3_mem ▸ (hp ▸ hs2_pl)
      have hs3_memM (p : Addr) : s3.mem p = m p := by rw [hs3_mem, hs2_memM]
      have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_ra
      have hs3_10 : s3.reg 10#5 = addr a.state := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_10
      have hs3_11 : s3.reg 11#5 = addr a.config := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_11
      have hs3_12 : s3.reg 12#5 = addr a.out := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_12
      have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_13
      have hs3_17 : s3.reg 17#5 = 0x1000#64 := by rw [hs3_cpu, cpuPut_reg_eq _ (by decide)]
      have hs3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs2_pres r hr
      -- Step 4 (minimal): addi a7, a7, 0x130 at 6
      obtain ⟨m4, hstep4, hb4, hag4⟩ :=
        step_addi .minimal m3 s3 e.base 6 (by decide) (by decide) 0x13088893#32 cw_n_06 (by decide)
          0x130#12 17#5 17#5 (dec_addi_130 m3 hb3) hb3 hag3 hs3_pl (hp ▸ hHim) hs3_pc
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cCpuStep s3 (iAddi17 0x130#12) := ⟨_, rfl⟩
      rw [← hs4] at hag4
      have hs4_cpu : s4 = cpuPut (cpuAdvance s3 4) 17#5 (s3.reg 17#5 + (0x130#12 : BitVec 12).signExtend 64) := by
        rw [hs4]; exact cpuStep_addi17 s3 0x130#12
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 10 := by rw [hs4_cpu]; simp [hs3_pc, pc_step]
      have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]; rfl
      have hs4_pl : CodePlaced .minimal e.base s4.mem := hs4_mem ▸ hs3_pl
      have hs4_memM (p : Addr) : s4.mem p = m p := by rw [hs4_mem, hs3_memM]
      have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_ra
      have hs4_10 : s4.reg 10#5 = addr a.state := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_10
      have hs4_11 : s4.reg 11#5 = addr a.config := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_11
      have hs4_12 : s4.reg 12#5 = addr a.out := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_12
      have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs4_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs3_13
      have hs4_17 : s4.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset .minimal) := by
        rw [hs4_cpu, cpuPut_reg_eq _ (by decide), hs3_17]; decide
      have hs4_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs4_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs3_pres r hr
      -- Step 5 (minimal): c.add a7, a0 at 10
      obtain ⟨m5, hstep5, hb5, hag5⟩ :=
        step_c_add .minimal m4 s4 e.base 10 (by decide) (by decide)
          0x98aa#16 ch_n_0a (by decide) 17#5 10#5 (dec_cadd17 m4 hb4) hb4 hag4 hs4_pl (hp ▸ hHim) hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cCpuStep s4 iCadd17 := ⟨_, rfl⟩
      rw [← hs5] at hag5
      have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 17#5 (s4.reg 17#5 + s4.reg 10#5) := by
        rw [hs5]; exact cpuStep_cadd17 s4
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 12 := by rw [hs5_cpu]; simp [hs4_pc, pc_step]
      have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
      have hs5_pl : CodePlaced a.preset e.base s5.mem := by rw [hp]; exact hs5_mem ▸ hs4_pl
      have hs5_memM (p : Addr) : s5.mem p = m p := by rw [hs5_mem, hs4_memM]
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_ra
      have hs5_10 : s5.reg 10#5 = addr a.state := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_10
      have hs5_11 : s5.reg 11#5 = addr a.config := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_11
      have hs5_12 : s5.reg 12#5 = addr a.out := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_12
      have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs4_13
      have hs5_17 : s5.reg 17#5 = addr (a.state + validatorsCountOffset a.preset) := by
        rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hs4_17, hs4_10, BitVec.add_comm, hp]
        have hfit_vc' : Fits (a.state + validatorsCountOffset .minimal) 8 := hp ▸ hfit_vc
        exact addr_add_nat a.state (validatorsCountOffset .minimal) (by unfold Fits at hfit_vc'; omega)
      have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        have hne := lp64d_preserved_ne hr
        rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.2, cpuAdvance_reg]; exact hs4_pres r hr
      obtain ⟨mP, sP, evs, hseg, hacc, hlen, hcalls, hsp, hbP, hagP, hplP, hmemP, hpcP,
          hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
        from6 12 (by rw [hp]; decide) (by decide) (hp ▸ cw_n_0c) (by rw [hp]; decide) (by rw [hp])
          m5 s5 hb5 hag5 hs5_pl hs5_memM hs5_pc hs5_ra hs5_10 hs5_11 hs5_12 hs5_13 hs5_17 hs5_pres
      refine ⟨mP, sP,
        ⟨s2.pc, s2.reg 2#5, cDataAccessesAt s2 iClui1, none⟩ ::
        ⟨s3.pc, s3.reg 2#5, cDataAccessesAt s3 (iAddi17 0x130#12), none⟩ ::
        ⟨s4.pc, s4.reg 2#5, cDataAccessesAt s4 iCadd17, none⟩ :: evs,
        dual_step rfl hstep3 hs3 hag3 (dual_step rfl hstep4 hs4 hag4 (dual_step rfl hstep5 hs5 hag5 hseg)),
        ?_, ?_, ?_, ?_, hbP, hagP, (hp ▸ hplP), hmemP, (hp ▸ hpcP), hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩
      · simp [Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt, hacc, hp]
      · simp [hlen]
      · simp [Contract.calls] at hcalls ⊢; exact hcalls
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | hev'
        · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
        · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
        · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
        · exact hsp ev hev'
  -- Step 2: c.srli a3, log2SlotsPerEpoch at 2 (mainnet vs minimal)
  cases hp : a.preset
  · -- mainnet: c.srli a3, 5 at 2
    rw [hp] at hs1_pl hHim
    obtain ⟨m2, hstep2, hb2, hag2⟩ :=
      step_csrli .mainnet m1 s1 e.base 2 (by decide) (by decide) 5#6 0x8295#16 ch_m_02 (by decide)
        (dec_csrli5 m1 hb1) hb1 hag1 hs1_pl (hp ▸ hHim) hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cCpuStep s1 iCsrli5 := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_cpu : s2 = cpuPut (cpuAdvance s1 2) 13#5 (s1.reg 13#5 >>> 5) := by rw [hs2]; exact cpuStep_csrli5 s1
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by rw [hs2_cpu]; simp [hs1_pc, pc_step]
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
    have hs2_pl : CodePlaced a.preset e.base s2.mem := by rw [hp]; exact hs2_mem ▸ hs1_pl
    have hs2_memM (p : Addr) : s2.mem p = m p := by rw [hs2_mem, hs1_memM]
    have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs2_ra' : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_ra
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_10
    have hs2_11 : s2.reg 11#5 = addr a.config := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_11
    have hs2_12 : s2.reg 12#5 = addr a.out := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_12
    have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hs1_13]
      apply BitVec.eq_of_toNat_eq
      have hslt : stateSlotAt m a.state < 2 ^ 64 := SailData.Mem.u64At_lt m _
      have heplt : currentEpoch m a < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hslt
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hslt, Nat.mod_eq_of_lt heplt, Nat.shiftRight_eq_div_pow]
      change stateSlotAt m a.state / 2 ^ 5 = currentEpoch m a
      unfold currentEpoch currentEpochAt stateSlotAt slotsPerEpoch
      rw [hp]
    have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs1_pres r hr
    obtain ⟨mP, sP, evs, hseg, hacc, hlen, hcalls, hsp, hbP, hagP, hplP, hmemP, hpcP,
        hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
      restFrom2 m2 s2 hb2 hag2 hs2_pl hs2_memM hs2_pc hs2_ra' hs2_10 hs2_11 hs2_12 hs2_13 hs2_pres
    refine ⟨mP, sP,
      ⟨e.cpu.pc, e.cpu.reg 2#5, cDataAccessesAt e.cpu iCldSlot, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, cDataAccessesAt s1 iCsrli5, none⟩ :: evs,
      dual_step rfl hstep1 hs1 hag1 (dual_step rfl hstep2 hs2 hag2 hseg),
      ?_, ?_, ?_, ?_, hbP, hagP, (hp ▸ hplP), hmemP, (hp ▸ hpcP), hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩
    · simp [preludeAccesses, Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt, hea_slot, hacc, hp]
    · simp [hlen]
    · simp [Contract.calls] at hcalls ⊢; exact hcalls
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | hev'
      · rfl
      · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
      · exact hsp ev hev'
  · -- minimal: c.srli a3, 3 at 2
    rw [hp] at hs1_pl hHim
    obtain ⟨m2, hstep2, hb2, hag2⟩ :=
      step_csrli .minimal m1 s1 e.base 2 (by decide) (by decide) 3#6 0x828d#16 ch_n_02 (by decide)
        (dec_csrli3 m1 hb1) hb1 hag1 hs1_pl (hp ▸ hHim) hs1_pc
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cCpuStep s1 iCsrli3 := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_cpu : s2 = cpuPut (cpuAdvance s1 2) 13#5 (s1.reg 13#5 >>> 3) := by rw [hs2]; exact cpuStep_csrli3 s1
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by rw [hs2_cpu]; simp [hs1_pc, pc_step]
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
    have hs2_pl : CodePlaced a.preset e.base s2.mem := by rw [hp]; exact hs2_mem ▸ hs1_pl
    have hs2_memM (p : Addr) : s2.mem p = m p := by rw [hs2_mem, hs1_memM]
    have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hs2_ra' : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_ra
    have hs2_10 : s2.reg 10#5 = addr a.state := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_10
    have hs2_11 : s2.reg 11#5 = addr a.config := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_11
    have hs2_12 : s2.reg 12#5 = addr a.out := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_12
    have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hs1_13]
      apply BitVec.eq_of_toNat_eq
      have hslt : stateSlotAt m a.state < 2 ^ 64 := SailData.Mem.u64At_lt m _
      have heplt : currentEpoch m a < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hslt
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hslt, Nat.mod_eq_of_lt heplt, Nat.shiftRight_eq_div_pow]
      change stateSlotAt m a.state / 2 ^ 3 = currentEpoch m a
      unfold currentEpoch currentEpochAt stateSlotAt slotsPerEpoch
      rw [hp]
    have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hs1_pres r hr
    obtain ⟨mP, sP, evs, hseg, hacc, hlen, hcalls, hsp, hbP, hagP, hplP, hmemP, hpcP,
        hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
      restFrom2 m2 s2 hb2 hag2 hs2_pl hs2_memM hs2_pc hs2_ra' hs2_10 hs2_11 hs2_12 hs2_13 hs2_pres
    refine ⟨mP, sP,
      ⟨e.cpu.pc, e.cpu.reg 2#5, cDataAccessesAt e.cpu iCldSlot, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, cDataAccessesAt s1 iCsrli3, none⟩ :: evs,
      dual_step rfl hstep1 hs1 hag1 (dual_step rfl hstep2 hs2 hag2 hseg),
      ?_, ?_, ?_, ?_, hbP, hagP, (hp ▸ hplP), hmemP, (hp ▸ hpcP), hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩
    · simp [preludeAccesses, Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt, hea_slot, hacc, hp]
    · simp [hlen]
    · simp [Contract.calls] at hcalls ⊢; exact hcalls
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | hev'
      · rfl
      · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
      · exact hsp ev hev'

private theorem eval_tail_store (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) (tot : Nat)
    (mS : SailMachine) (sS : CPU)
    (hbS : ScalarBoard mS) (hagS : StateAgrees e.canRead mS sS)
    (hplS : CodePlaced a.preset e.base sS.mem) (hmemS : ∀ p, sS.mem p = m p)
    (hpcS : sS.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 18))
    (hraS : sS.reg 1#5 = e.cpu.reg 1#5)
    (ht0S : sS.reg 5#5 = BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a)))
    (ha12S : sS.reg 12#5 = addr a.out)
    (hpresS : ∀ r ∈ lp64dPreservedRegs, sS.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf sf evs, DualWalk e.canRead mS sS mf sf evs ∧
      evs.flatMap Event.accesses = [{ write := true, address := addr a.out, bytes := 8 }] ∧
      evs.length = 3 ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sf.reg 10#5 = BitVec.ofNat 64 Status.OK ∧
      (∀ p, sf.mem p = store64Mem m (addr a.out)
        (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a))) p) ∧
      ScalarBoard mf ∧ StateAgrees e.canRead mf sf := by
  have hadm := hAdm.1.2
  obtain ⟨v, _, hpre_eq, hImg⟩ := hAdm.2
  dsimp only [HasImage] at hImg
  rw [hpre_eq] at hImg
  have hRamAll := (show ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 by
    rw [← hImg.2.2.2.1]; exact hadm.board).2
  have hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    rw [← hImg.2.2.2.2.2.1]; exact hadm.imageRead
  have hra_mod : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.2.1
  have haout8 : a.out % 8 = 0 := hEnt.2.2.2.2.2.2.2.2.1
  have hout_rd : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => (hadm.writePerm _ (within_out a hfit_out j hj)).1
  have hwin_out : RAMWindow (addr a.out) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hfit_out hout_rd
  -- tail+18: sd t0, 0(a2)
  obtain ⟨m5, hstep5, hb5, hag5⟩ :=
    step_sd a.preset mS sS e.base a (tailOff a.preset + 18) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (cw_tl_12 a.preset) (by cases a.preset <;> decide)
      hbS hagS hplS hHim hpcS ha12S hfit_out haout8 hwin_out
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cCpuStep sS iSd := ⟨_, rfl⟩
  rw [← hs5] at hag5
  have hs5_cpu : s5 = { cpuAdvance sS 4 with mem := store64Mem sS.mem (sS.reg 12#5) (sS.reg 5#5) } := by
    rw [hs5]; exact cpuStep_sd sS
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 22) := by
    rw [hs5_cpu]; simp [hpcS, pc_step]
  have hs5_mem (p : Addr) : s5.mem p = store64Mem m (addr a.out)
      (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a))) p := by
    rw [hs5_cpu, ha12S, ht0S]
    have hm' : sS.mem = m := funext hmemS
    rw [hm']
  have hs5_pl : CodePlaced a.preset e.base s5.mem := by
    refine ⟨hplS.1, hplS.2.1, fun i hi => ?_⟩
    rw [hs5_mem]
    have hnot : ¬ Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
      intro hwi
      have hda := hadm.dataApart _ hwi
      apply hda
      unfold Contract.image Within
      have hno := hplS.1.noWrap
      have hle := presetText_le_fetchText a.preset
      have hsz : presetTextBytes a.preset ≤ 90 := by cases a.preset <;> decide
      have hlt : i < 2 ^ 64 := by omega
      have hsum : e.base.toNat + i < 2 ^ 64 := by omega
      rw [hImg.1, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsum]
      exact ⟨by omega, by omega⟩
    have houtside := store64Mem_outside m a.out
      (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a)))
      hfit_out _ hnot
    exact houtside.trans (hmemS _ ▸ hplS.2.2 i hi)
  have hs5_regs : s5.regs = sS.regs := by rw [hs5_cpu]; rfl
  have hs5_reg (r : Reg) : s5.reg r = sS.reg r := by simp only [CPU.reg, hs5_regs]
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := (hs5_reg _).trans hraS
  have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    (hs5_reg _).trans (hpresS r hr)
  -- tail+22: c.li a0, 0
  obtain ⟨m6, hstep6, hb6, hag6⟩ :=
    step_c_li a.preset m5 s5 e.base (tailOff a.preset + 22) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x4501#16 (ch_tl_16 a.preset) (by decide) 0#6 10#5
      (dec_cli10 m5 hb5) hb5 hag5 hs5_pl hHim hs5_pc
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cCpuStep s5 iCli10 := ⟨_, rfl⟩
  rw [← hs6] at hag6
  have hs6_cpu : s6 = cpuPut (cpuAdvance s5 2) 10#5 ((0#6 : BitVec 6).signExtend 64) := by
    rw [hs6]; exact cpuStep_cli10 s5
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 24) := by
    rw [hs6_cpu]; simp [hs5_pc, pc_step]
  have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu]; rfl
  have hs6_pl : CodePlaced a.preset e.base s6.mem := hs6_mem ▸ hs5_pl
  have hs6_mem' (p : Addr) : s6.mem p = store64Mem m (addr a.out)
      (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a))) p := by
    rw [hs6_mem, hs5_mem]
  have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs5_ra
  have hs6_10 : s6.reg 10#5 = 0#64 := by
    rw [hs6_cpu, cpuPut_reg_eq _ (by decide)]; rfl
  have hs6_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs6_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.1, cpuAdvance_reg]; exact hs5_pres r hr
  -- tail+24: c.jr ra
  have hs6_ra_mod : (s6.reg 1#5).toNat % 2 = 0 := hs6_ra ▸ hra_mod
  obtain ⟨m7, hstep7, hb7, hag7⟩ :=
    step_ret a.preset m6 s6 e.base (tailOff a.preset + 24) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (ch_tl_18 a.preset) hb6 hag6 hs6_pl hHim hs6_pc hs6_ra_mod
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cCpuStep s6 iRet := ⟨_, rfl⟩
  rw [← hs7] at hag7
  have hs7_cpu : s7 = { s6 with pc := s6.reg 1#5 &&& ~~~(1 : Addr) } := by
    rw [hs7]; exact cpuStep_ret s6
  have hs7_pc : s7.pc = e.cpu.reg 1#5 := by
    rw [hs7_cpu, hs6_ra, mask1_eq_of_even _ hra_mod]
  have hs7_regs : s7.regs = s6.regs := by rw [hs7_cpu]
  have hs7_reg (r : Reg) : s7.reg r = s6.reg r := by simp only [CPU.reg, hs7_regs]
  have hs7_mem (p : Addr) : s7.mem p = store64Mem m (addr a.out)
      (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a))) p := by
    rw [hs7_cpu]; exact hs6_mem' p
  refine ⟨m7, s7,
    [⟨sS.pc, sS.reg 2#5, cDataAccessesAt sS iSd, none⟩,
     ⟨s5.pc, s5.reg 2#5, cDataAccessesAt s5 iCli10, none⟩,
     ⟨s6.pc, s6.reg 2#5, cDataAccessesAt s6 iRet, none⟩],
    dual_walk_step rfl hstep5 hs5 hag5 (dual_walk_step rfl hstep6 hs6 hag6 (dual_last rfl hstep7 hs7 hag7)),
    ?_, rfl, ?_, ?_, hs7_pc, fun r hr => (hs7_reg _).trans (hs6_pres r hr), ?_, hs7_mem, hb7, hag7⟩
  · simp [Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt, ha12S]
  · simp [Contract.calls]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact hpresS 2 (by simp [lp64dPreservedRegs])
    · exact hs5_pres 2 (by simp [lp64dPreservedRegs])
    · exact hs6_pres 2 (by simp [lp64dPreservedRegs])
  · rw [hs7_reg, hs6_10]; simp [Status.OK]

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) (tot : Nat) (htot_lt : tot < 2 ^ 64)
    (mT : SailMachine) (sT : CPU)
    (hbT : ScalarBoard mT) (hagT : StateAgrees e.canRead mT sT)
    (hplT : CodePlaced a.preset e.base sT.mem) (hmemT : ∀ p, sT.mem p = m p)
    (hpcT : sT.pc = e.base + BitVec.ofNat 64 (tailOff a.preset))
    (hraT : sT.reg 1#5 = e.cpu.reg 1#5)
    (ha11T : sT.reg 11#5 = addr a.config)
    (ha12T : sT.reg 12#5 = addr a.out)
    (ht0T : sT.reg 5#5 = BitVec.ofNat 64 tot)
    (hpresT : ∀ r ∈ lp64dPreservedRegs, sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf sf evs, DualWalk e.canRead mT sT mf sf evs ∧
      evs.flatMap Event.accesses = tailAccesses a ∧
      evs.length = (if minPerEpochChurnLimit m a ≤ tot / churnLimitQuotient m a then 7 else 8) ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sf.reg 10#5 = BitVec.ofNat 64 Status.OK ∧
      (∀ p, sf.mem p = store64Mem m (addr a.out)
        (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a))) p) ∧
      ScalarBoard mf ∧ StateAgrees e.canRead mf sf := by
  have hadm := hAdm.1.2
  obtain ⟨v, _, hpre_eq, hImg⟩ := hAdm.2
  dsimp only [HasImage] at hImg
  rw [hpre_eq] at hImg
  have hRamAll := (show ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 by
    rw [← hImg.2.2.2.1]; exact hadm.board).2
  have hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    rw [← hImg.2.2.2.2.2.1]; exact hadm.imageRead
  have hfit_cfg : Fits a.config configSize := hEnt.2.2.2.2.2.2.1
  have hacfg8 : a.config % 8 = 0 := hEnt.2.2.2.2.2.1
  have hq_pos : 0 < churnLimitQuotient m a := hEnt.2.2.2.2.2.2.2.1
  have hfit_q := fits_config_field a hfit_cfg churnLimitQuotientOffset config_churn_quotient_fits
  have hea_q : sT.reg 11#5 + (0x0a0#12 : BitVec 12).signExtend 64 = addr (a.config + churnLimitQuotientOffset) := by
    rw [ha11T, show (0x0a0#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 churnLimitQuotientOffset from rfl,
      ← addr_add_nat a.config churnLimitQuotientOffset (by unfold Fits at hfit_q; omega)]
  have hal_q : (sT.reg 11#5 + (0x0a0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea_q]
    simp only [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_q; omega : a.config + churnLimitQuotientOffset < 2 ^ 64)]
    unfold churnLimitQuotientOffset; omega
  have hq_rd : ∀ j < 8, e.canRead (addr (a.config + churnLimitQuotientOffset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inr (Or.inr (within_config_field a hfit_cfg churnLimitQuotientOffset config_churn_quotient_fits j hj)))
  have hwin_q : RAMWindow (sT.reg 11#5 + (0x0a0#12 : BitVec 12).signExtend 64) 8 :=
    hea_q ▸ ramWindow_8_of_pointwise hRamAll _ hfit_q hq_rd
  have hspan_q : canReadSpan e.canRead (sT.reg 11#5 + (0x0a0#12 : BitVec 12).signExtend 64) 8 = true :=
    hea_q ▸ canReadSpan_of_all _ 8 hq_rd
  -- tail+0: ld t1, 0xa0(a1)
  obtain ⟨m1, hstep1, hb1, hag1⟩ :=
    step_i_ld_off a.preset mT sT e.base (tailOff a.preset) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x0a05b303#32 (cw_tl_00 a.preset) (by cases a.preset <;> decide)
      0x0a0#12 11#5 6#5 (dec_ldQuot mT hbT) hbT hagT hplT hHim hpcT hwin_q hal_q hspan_q
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cCpuStep sT iLdQuot := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_cpu : s1 = cpuPut (cpuAdvance sT 4) 6#5 (read64Mem sT.mem (sT.reg 11#5 + (0x0a0#12 : BitVec 12).signExtend 64)) := by
    rw [hs1]; exact cpuStep_ldQuot sT
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 4) := by
    rw [hs1_cpu]; simp [hpcT, pc_step]
  have hs1_mem : s1.mem = sT.mem := by rw [hs1_cpu]; rfl
  have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hplT
  have hs1_memM (p : Addr) : s1.mem p = m p := by rw [hs1_mem, hmemT]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hraT
  have hs1_11 : s1.reg 11#5 = addr a.config := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha11T
  have hs1_12 : s1.reg 12#5 = addr a.out := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha12T
  have hs1_5 : s1.reg 5#5 = BitVec.ofNat 64 tot := by
    rw [hs1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ht0T
  have hs1_6 : s1.reg 6#5 = BitVec.ofNat 64 (churnLimitQuotient m a) := by
    rw [hs1_cpu, cpuPut_reg_eq _ (by decide), hea_q]
    have hrm : read64Mem sT.mem = read64Mem m := by congr 1; funext p; exact hmemT p
    rw [hrm]
    exact read64Mem_eq_ofNat_u64At m _ hfit_q
  have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs1_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hpresT r hr
  -- tail+4: divu t0, t0, t1
  have hq_lt : churnLimitQuotient m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
  change churnLimitQuotient m a < 2 ^ 64 at hq_lt
  have hnz_6 : s1.reg 6#5 ≠ 0#64 := by
    rw [hs1_6]; intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt, show (0#64 : Addr).toNat = 0 from rfl] at ht
    omega
  obtain ⟨m2, hstep2, hb2, hag2⟩ :=
    step_divu a.preset m1 s1 e.base (tailOff a.preset + 4) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (cw_tl_04 a.preset) (by cases a.preset <;> decide)
      hb1 hag1 hs1_pl hHim hs1_pc hnz_6
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cCpuStep s1 iDivu := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 5#5 (BitVec.ofNat 64 ((s1.reg 5#5).toNat / (s1.reg 6#5).toNat)) := by
    rw [hs2]; exact cpuStep_divu s1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 8) := by
    rw [hs2_cpu]; simp [hs1_pc, pc_step]
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
  have hs2_pl : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hs1_pl
  have hs2_memM (p : Addr) : s2.mem p = m p := by rw [hs2_mem, hs1_memM]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_ra
  have hs2_11 : s2.reg 11#5 = addr a.config := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_11
  have hs2_12 : s2.reg 12#5 = addr a.out := by
    rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs1_12
  have hs2_5 : s2.reg 5#5 = BitVec.ofNat 64 (tot / churnLimitQuotient m a) := by
    rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hs1_5, hs1_6]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot_lt, Nat.mod_eq_of_lt hq_lt]
  have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]; exact hs1_pres r hr
  -- tail+8: ld t1, 0x98(a1)
  have hfit_m := fits_config_field a hfit_cfg minPerEpochChurnLimitOffset config_min_churn_fits
  have hea_m : s2.reg 11#5 + (0x098#12 : BitVec 12).signExtend 64 = addr (a.config + minPerEpochChurnLimitOffset) := by
    rw [hs2_11, show (0x098#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 minPerEpochChurnLimitOffset from rfl,
      ← addr_add_nat a.config minPerEpochChurnLimitOffset (by unfold Fits at hfit_m; omega)]
  have hal_m : (s2.reg 11#5 + (0x098#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea_m]
    simp only [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_m; omega : a.config + minPerEpochChurnLimitOffset < 2 ^ 64)]
    unfold minPerEpochChurnLimitOffset; omega
  have hm_rd : ∀ j < 8, e.canRead (addr (a.config + minPerEpochChurnLimitOffset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inr (Or.inr (within_config_field a hfit_cfg minPerEpochChurnLimitOffset config_min_churn_fits j hj)))
  have hwin_m : RAMWindow (s2.reg 11#5 + (0x098#12 : BitVec 12).signExtend 64) 8 :=
    hea_m ▸ ramWindow_8_of_pointwise hRamAll _ hfit_m hm_rd
  have hspan_m : canReadSpan e.canRead (s2.reg 11#5 + (0x098#12 : BitVec 12).signExtend 64) 8 = true :=
    hea_m ▸ canReadSpan_of_all _ 8 hm_rd
  obtain ⟨m3, hstep3, hb3, hag3⟩ :=
    step_i_ld_off a.preset m2 s2 e.base (tailOff a.preset + 8) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x0985b303#32 (cw_tl_08 a.preset) (by cases a.preset <;> decide)
      0x098#12 11#5 6#5 (dec_ldMin m2 hb2) hb2 hag2 hs2_pl hHim hs2_pc hwin_m hal_m hspan_m
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cCpuStep s2 iLdMin := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_cpu : s3 = cpuPut (cpuAdvance s2 4) 6#5 (read64Mem s2.mem (s2.reg 11#5 + (0x098#12 : BitVec 12).signExtend 64)) := by
    rw [hs3]; exact cpuStep_ldMin s2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 12) := by
    rw [hs3_cpu]; simp [hs2_pc, pc_step]
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
  have hs3_pl : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hs2_pl
  have hs3_memM (p : Addr) : s3.mem p = m p := by rw [hs3_mem, hs2_memM]
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_ra
  have hs3_12 : s3.reg 12#5 = addr a.out := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_12
  have hs3_5 : s3.reg 5#5 = BitVec.ofNat 64 (tot / churnLimitQuotient m a) := by
    rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_5
  have hs3_6 : s3.reg 6#5 = BitVec.ofNat 64 (minPerEpochChurnLimit m a) := by
    rw [hs3_cpu, cpuPut_reg_eq _ (by decide), hea_m]
    have hrm : read64Mem s2.mem = read64Mem m := by congr 1; funext p; exact hs2_memM p
    rw [hrm]
    exact read64Mem_eq_ofNat_u64At m _ hfit_m
  have hs3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hs2_pres r hr
  -- tail+12: bgeu t0, t1, +6
  obtain ⟨m4, hstep4, hb4, hag4⟩ :=
    step_bgeu a.preset m3 s3 e.base (tailOff a.preset + 12) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x0062f363#32 (cw_tl_0c a.preset) (by cases a.preset <;> decide)
      6#5 5#5 (dec_bgeuTl m3 hb3) hb3 hag3 hs3_pl hHim hs3_pc
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cCpuStep s3 iBgeuTl := ⟨_, rfl⟩
  have hs4_cpu : s4 = { s3 with pc := if (s3.reg 6#5).toNat ≤ (s3.reg 5#5).toNat then s3.pc + 6#64 else (cpuAdvance s3 4).pc } := by
    rw [hs4]; exact cpuStep_bgeuTl s3
  have h4_eq : { s3 with pc := if (s3.reg 6#5).toNat ≤ (s3.reg 5#5).toNat then s3.pc + 6#64 else (cpuAdvance s3 4).pc } = s4 :=
    hs4_cpu.symm
  rw [h4_eq] at hag4
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]
  have hs4_pl : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hs3_pl
  have hs4_memM (p : Addr) : s4.mem p = m p := by rw [hs4_mem, hs3_memM]
  have hs4_regs : s4.regs = s3.regs := by rw [hs4_cpu]
  have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by simp only [CPU.reg, hs4_regs]
  have hs4_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    (hs4_reg _).trans (hs3_pres r hr)
  have hdiv_lt : tot / churnLimitQuotient m a < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) htot_lt
  have hmin_lt : minPerEpochChurnLimit m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
  have hcmp_eq : ((s3.reg 6#5).toNat ≤ (s3.reg 5#5).toNat) ↔
      minPerEpochChurnLimit m a ≤ tot / churnLimitQuotient m a := by
    rw [hs3_6, hs3_5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hmin_lt, Nat.mod_eq_of_lt hdiv_lt]
  by_cases hle : minPerEpochChurnLimit m a ≤ tot / churnLimitQuotient m a
  · -- Branch taken: jump directly to tailOff a.preset + 18
    have hcondT : (s3.reg 6#5).toNat ≤ (s3.reg 5#5).toNat := hcmp_eq.mpr hle
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 18) := by
      simp only [hs4_cpu, hcondT, ite_true, hs3_pc, pc_step]
    have hmax_eq : max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a) = tot / churnLimitQuotient m a :=
      Nat.max_eq_right hle
    obtain ⟨mf, sf, evs_s, hw_s, hacc_s, hlen_s, hcalls_s, hsp_s, hpc_f, hpres_f, ha0_f, hmem_f, hb_s, hag_s⟩ :=
      eval_tail_store e m a hEnt hAdm tot m4 s4 hb4 hag4 hs4_pl hs4_memM hs4_pc
        ((hs4_reg _).trans hs3_ra) (by rw [hs4_reg, hs3_5, hmax_eq])
        ((hs4_reg _).trans hs3_12) hs4_pres
    refine ⟨mf, sf,
      ⟨sT.pc, sT.reg 2#5, cDataAccessesAt sT iLdQuot, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, cDataAccessesAt s1 iDivu, none⟩ ::
      ⟨s2.pc, s2.reg 2#5, cDataAccessesAt s2 iLdMin, none⟩ ::
      ⟨s3.pc, s3.reg 2#5, cDataAccessesAt s3 iBgeuTl, none⟩ :: evs_s,
      dual_walk_step rfl hstep1 hs1 hag1 (dual_walk_step rfl hstep2 hs2 hag2 (dual_walk_step rfl hstep3 hs3 hag3 (dual_walk_step rfl hstep4 hs4 hag4 hw_s))),
      ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, hmem_f, hb_s, hag_s⟩
    · simp only [List.flatMap_cons, hacc_s, tailAccesses, Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt,
        List.nil_append, List.cons_append]
      rw [hea_q, hea_m]
    · simp [hlen_s, hle]
    · simp [Contract.calls] at hcalls_s ⊢; exact hcalls_s
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | hev'
      · exact hpresT 2 (by simp [lp64dPreservedRegs])
      · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
      · exact hsp_s ev hev'
  · -- Branch not taken: execute c.mv t0, t1 at tailOff a.preset + 16
    have hlt : tot / churnLimitQuotient m a < minPerEpochChurnLimit m a := by omega
    have hcondF : ¬((s3.reg 6#5).toNat ≤ (s3.reg 5#5).toNat) := mt hcmp_eq.mp hle
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 16) := by
      simp only [hs4_cpu, hcondF, ite_false, cpuAdvance, hs3_pc, pc_step]
    obtain ⟨m5, hstep5, hb5, hag5⟩ :=
      step_cmv a.preset m4 s4 e.base (tailOff a.preset + 16) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (ch_tl_10 a.preset) hb4 hag4 hs4_pl hHim hs4_pc
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cCpuStep s4 iCmv := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_cpu : s5 = cpuPut (cpuAdvance s4 2) 5#5 (s4.reg 6#5) := by rw [hs5]; exact cpuStep_cmv s4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 18) := by
      rw [hs5_cpu]; simp [hs4_pc, pc_step]
    have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]; rfl
    have hs5_pl : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hs4_pl
    have hs5_memM (p : Addr) : s5.mem p = m p := by rw [hs5_mem, hs4_memM]
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact (hs4_reg _).trans hs3_ra
    have hs5_12 : s5.reg 12#5 = addr a.out := by
      rw [hs5_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact (hs4_reg _).trans hs3_12
    have hs5_5 : s5.reg 5#5 = BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) (tot / churnLimitQuotient m a)) := by
      rw [hs5_cpu, cpuPut_reg_eq _ (by decide), hs4_reg, hs3_6, Nat.max_eq_left (Nat.le_of_lt hlt)]
    have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs5_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]; exact hs4_pres r hr
    obtain ⟨mf, sf, evs_s, hw_s, hacc_s, hlen_s, hcalls_s, hsp_s, hpc_f, hpres_f, ha0_f, hmem_f, hb_s, hag_s⟩ :=
      eval_tail_store e m a hEnt hAdm tot m5 s5 hb5 hag5 hs5_pl hs5_memM hs5_pc hs5_ra hs5_5 hs5_12 hs5_pres
    refine ⟨mf, sf,
      ⟨sT.pc, sT.reg 2#5, cDataAccessesAt sT iLdQuot, none⟩ ::
      ⟨s1.pc, s1.reg 2#5, cDataAccessesAt s1 iDivu, none⟩ ::
      ⟨s2.pc, s2.reg 2#5, cDataAccessesAt s2 iLdMin, none⟩ ::
      ⟨s3.pc, s3.reg 2#5, cDataAccessesAt s3 iBgeuTl, none⟩ ::
      ⟨s4.pc, s4.reg 2#5, cDataAccessesAt s4 iCmv, none⟩ :: evs_s,
      dual_walk_step rfl hstep1 hs1 hag1 (dual_walk_step rfl hstep2 hs2 hag2 (dual_walk_step rfl hstep3 hs3 hag3 (dual_walk_step rfl hstep4 hs4 hag4 (dual_walk_step rfl hstep5 hs5 hag5 hw_s)))),
      ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, hmem_f, hb_s, hag_s⟩
    · simp only [List.flatMap_cons, hacc_s, tailAccesses, Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt,
        List.nil_append, List.cons_append]
      rw [hea_q, hea_m]
    · simp [hlen_s, hle]
    · simp [Contract.calls] at hcalls_s ⊢; exact hcalls_s
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | hev'
      · exact hpresT 2 (by simp [lp64dPreservedRegs])
      · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
      · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
      · exact hsp_s ev hev'

private theorem eval_loop_suffix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a)
    (idx rem accNext : Nat) (_hk : idx < validatorsCount m a)
    (mJ : SailMachine) (sJ : CPU)
    (hbJ : ScalarBoard mJ) (hagJ : StateAgrees e.canRead mJ sJ)
    (hplJ : CodePlaced a.preset e.base sJ.mem) (hmemJ : ∀ p, sJ.mem p = m p)
    (hpcJ : sJ.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 20))
    (hraJ : sJ.reg 1#5 = e.cpu.reg 1#5)
    (ha11J : sJ.reg 11#5 = addr a.config)
    (ha12J : sJ.reg 12#5 = addr a.out)
    (ha13J : sJ.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a))
    (ha14J : sJ.reg 14#5 = addr (validatorAddr m a idx))
    (ha15J : sJ.reg 15#5 = BitVec.ofNat 64 (rem + 1))
    (ht0J : sJ.reg 5#5 = BitVec.ofNat 64 accNext)
    (hpresJ : ∀ r ∈ lp64dPreservedRegs, sJ.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mJ3 sJ3 evs, DualSeg e.canRead mJ sJ mJ3 sJ3 evs ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 3 ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      ScalarBoard mJ3 ∧ StateAgrees e.canRead mJ3 sJ3 ∧
      CodePlaced a.preset e.base sJ3.mem ∧ (∀ p, sJ3.mem p = m p) ∧
      sJ3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
      sJ3.reg 1#5 = e.cpu.reg 1#5 ∧
      sJ3.reg 11#5 = addr a.config ∧
      sJ3.reg 12#5 = addr a.out ∧
      sJ3.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) ∧
      sJ3.reg 14#5 = addr (validatorAddr m a (idx + 1)) ∧
      sJ3.reg 15#5 = BitVec.ofNat 64 rem ∧
      sJ3.reg 5#5 = BitVec.ofNat 64 accNext ∧
      (∀ r ∈ lp64dPreservedRegs, sJ3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  have hadm := hAdm.1.2
  obtain ⟨v, _, hpre_eq, hImg⟩ := hAdm.2
  dsimp only [HasImage] at hImg
  rw [hpre_eq] at hImg
  have hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    rw [← hImg.2.2.2.2.2.1]; exact hadm.imageRead
  have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) :=
    hEnt.2.2.2.2.1
  -- +0x14: addi a4, a4, 128
  obtain ⟨mJ1, hstepJ1, hbJ1, hagJ1⟩ :=
    step_addi a.preset mJ sJ e.base (loopOff a.preset + 20) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x08070713#32 (cw_lp_14 a.preset) (by cases a.preset <;> decide)
      0x080#12 14#5 14#5 (dec_addi14 mJ hbJ) hbJ hagJ hplJ hHim hpcJ
  obtain ⟨sJ1, hsJ1⟩ : ∃ sJ1, sJ1 = cCpuStep sJ iAddi14 := ⟨_, rfl⟩
  rw [← hsJ1] at hagJ1
  have hsJ1_cpu : sJ1 = cpuPut (cpuAdvance sJ 4) 14#5 (sJ.reg 14#5 + (0x080#12 : BitVec 12).signExtend 64) := by
    rw [hsJ1]; exact cpuStep_addi14 sJ
  have hsJ1_pc : sJ1.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 24) := by
    rw [hsJ1_cpu]; simp [hpcJ, pc_step]
  have hsJ1_mem : sJ1.mem = sJ.mem := by rw [hsJ1_cpu]; rfl
  have hsJ1_pl : CodePlaced a.preset e.base sJ1.mem := hsJ1_mem ▸ hplJ
  have hsJ1_memM (p : Addr) : sJ1.mem p = m p := by rw [hsJ1_mem, hmemJ]
  have hsJ1_ra : sJ1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hsJ1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hraJ
  have hsJ1_11 : sJ1.reg 11#5 = addr a.config := by
    rw [hsJ1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha11J
  have hsJ1_12 : sJ1.reg 12#5 = addr a.out := by
    rw [hsJ1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha12J
  have hsJ1_13 : sJ1.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
    rw [hsJ1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha13J
  have hsJ1_14 : sJ1.reg 14#5 = addr (validatorAddr m a (idx + 1)) := by
    rw [hsJ1_cpu, cpuPut_reg_eq _ (by decide), ha14J]
    have hstep_va : validatorAddr m a (idx + 1) = validatorAddr m a idx + 128 := by
      unfold validatorAddr validatorAddrAt validatorMemBytes; omega
    have h128 : (128#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 128 := rfl
    rw [hstep_va, h128]
    exact (BitVec.ofNat_add (validatorAddr m a idx) 128).symm
  have hsJ1_15 : sJ1.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
    rw [hsJ1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha15J
  have hsJ1_5 : sJ1.reg 5#5 = BitVec.ofNat 64 accNext := by
    rw [hsJ1_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ht0J
  have hsJ1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : sJ1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hsJ1_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hpresJ r hr
  -- +0x18: c.addi a5, -1
  obtain ⟨mJ2, hstepJ2, hbJ2, hagJ2⟩ :=
    step_caddi a.preset mJ1 sJ1 e.base (loopOff a.preset + 24) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) 0x17fd#16 (ch_lp_18 a.preset) (by decide)
      0x3f#6 15#5 (dec_caddi15 mJ1 hbJ1) hbJ1 hagJ1 hsJ1_pl hHim hsJ1_pc
  obtain ⟨sJ2, hsJ2⟩ : ∃ sJ2, sJ2 = cCpuStep sJ1 iCaddi15 := ⟨_, rfl⟩
  rw [← hsJ2] at hagJ2
  have hsJ2_cpu : sJ2 = cpuPut (cpuAdvance sJ1 2) 15#5 (sJ1.reg 15#5 + (0x3f#6 : BitVec 6).signExtend 64) := by
    rw [hsJ2]; exact cpuStep_caddi15 sJ1
  have hsJ2_pc : sJ2.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 26) := by
    rw [hsJ2_cpu]; simp [hsJ1_pc, pc_step]
  have hsJ2_mem : sJ2.mem = sJ1.mem := by rw [hsJ2_cpu]; rfl
  have hsJ2_pl : CodePlaced a.preset e.base sJ2.mem := hsJ2_mem ▸ hsJ1_pl
  have hsJ2_memM (p : Addr) : sJ2.mem p = m p := by rw [hsJ2_mem, hsJ1_memM]
  have hsJ2_ra : sJ2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hsJ2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hsJ1_ra
  have hsJ2_11 : sJ2.reg 11#5 = addr a.config := by
    rw [hsJ2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hsJ1_11
  have hsJ2_12 : sJ2.reg 12#5 = addr a.out := by
    rw [hsJ2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hsJ1_12
  have hsJ2_13 : sJ2.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
    rw [hsJ2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hsJ1_13
  have hsJ2_14 : sJ2.reg 14#5 = addr (validatorAddr m a (idx + 1)) := by
    rw [hsJ2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hsJ1_14
  have hsJ2_15 : sJ2.reg 15#5 = BitVec.ofNat 64 rem := by
    rw [hsJ2_cpu, cpuPut_reg_eq _ (by decide), hsJ1_15]
    have hm1 : (0x3f#6 : BitVec 6).signExtend 64 = -1#64 := by decide
    rw [hm1, show (-1#64 : Addr) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  have hsJ2_5 : sJ2.reg 5#5 = BitVec.ofNat 64 accNext := by
    rw [hsJ2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hsJ1_5
  have hsJ2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : sJ2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    have hne := lp64d_preserved_ne hr
    rw [hsJ2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2.2.2.2.2.1, cpuAdvance_reg]; exact hsJ1_pres r hr
  -- +0x1a: c.j -26 (back to loopOff)
  obtain ⟨mJ3, hstepJ3, hbJ3, hagJ3⟩ :=
    step_cj a.preset mJ2 sJ2 e.base (loopOff a.preset + 26) (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (ch_lp_1a a.preset) hbJ2 hagJ2 hsJ2_pl hHim hsJ2_pc
  obtain ⟨sJ3, hsJ3⟩ : ∃ sJ3, sJ3 = cCpuStep sJ2 iCj := ⟨_, rfl⟩
  rw [← hsJ3] at hagJ3
  have hsJ3_cpu : sJ3 = { sJ2 with pc := sJ2.pc + (-26#64 : Addr) } := by rw [hsJ3]; exact cpuStep_cj sJ2
  have hsJ3_pc : sJ3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
    rw [hsJ3_cpu, hsJ2_pc, BitVec.add_assoc]
    have hback : BitVec.ofNat 64 (loopOff a.preset + 26) + (-26#64 : Addr) = BitVec.ofNat 64 (loopOff a.preset) := by
      cases a.preset <;> decide
    rw [hback]
  have hsJ3_mem : sJ3.mem = sJ2.mem := by rw [hsJ3_cpu]
  have hsJ3_pl : CodePlaced a.preset e.base sJ3.mem := hsJ3_mem ▸ hsJ2_pl
  have hsJ3_memM (p : Addr) : sJ3.mem p = m p := by rw [hsJ3_mem, hsJ2_memM]
  have hsJ3_regs : sJ3.regs = sJ2.regs := by rw [hsJ3_cpu]
  have hsJ3_reg (r : Reg) : sJ3.reg r = sJ2.reg r := by simp only [CPU.reg, hsJ3_regs]
  have hsJ3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : sJ3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    (hsJ3_reg _).trans (hsJ2_pres r hr)
  refine ⟨mJ3, sJ3,
    [⟨sJ.pc, sJ.reg 2#5, cDataAccessesAt sJ iAddi14, none⟩,
     ⟨sJ1.pc, sJ1.reg 2#5, cDataAccessesAt sJ1 iCaddi15, none⟩,
     ⟨sJ2.pc, sJ2.reg 2#5, cDataAccessesAt sJ2 iCj, none⟩],
    dual_step rfl hstepJ1 hsJ1 hagJ1 (dual_step rfl hstepJ2 hsJ2 hagJ2 (dual_step rfl hstepJ3 hsJ3 hagJ3 (.nil mJ3 sJ3))),
    by simp [Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt], rfl, by simp [Contract.calls], ?_, hbJ3, hagJ3, hsJ3_pl, hsJ3_memM, hsJ3_pc,
    (hsJ3_reg _).trans hsJ2_ra, (hsJ3_reg _).trans hsJ2_11, (hsJ3_reg _).trans hsJ2_12,
    (hsJ3_reg _).trans hsJ2_13, (hsJ3_reg _).trans hsJ2_14, (hsJ3_reg _).trans hsJ2_15,
    (hsJ3_reg _).trans hsJ2_5, hsJ3_pres⟩
  intro ev hev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl
  · exact hpresJ 2 (by simp [lp64dPreservedRegs])
  · exact hsJ1_pres 2 (by simp [lp64dPreservedRegs])
  · exact hsJ2_pres 2 (by simp [lp64dPreservedRegs])

private theorem eval_loop_and_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) :
    ∀ (rem idx acc : Nat), idx + rem = validatorsCount m a → acc ≤ idx →
      ∀ (mL : SailMachine) (sL : CPU),
      ScalarBoard mL → StateAgrees e.canRead mL sL →
      CodePlaced a.preset e.base sL.mem → (∀ p, sL.mem p = m p) →
      sL.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) →
      sL.reg 1#5 = e.cpu.reg 1#5 →
      sL.reg 11#5 = addr a.config →
      sL.reg 12#5 = addr a.out →
      sL.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) →
      sL.reg 14#5 = addr (validatorAddr m a idx) →
      sL.reg 15#5 = BitVec.ofNat 64 rem →
      sL.reg 5#5 = BitVec.ofNat 64 acc →
      (∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mf sf evs, DualWalk e.canRead mL sL mf sf evs ∧
        evs.flatMap Event.accesses = loopAccesses m a idx rem ++ tailAccesses a ∧
        evs.length = loopSteps m a idx rem +
          (if minPerEpochChurnLimit m a ≤ (acc + activeCountRem a.preset m a.state idx rem 0) / churnLimitQuotient m a then 7 else 8) ∧
        Contract.calls e evs = [] ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        sf.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        sf.reg 10#5 = BitVec.ofNat 64 Status.OK ∧
        (∀ p, sf.mem p =
          store64Mem m (addr a.out)
            (BitVec.ofNat 64 (max (minPerEpochChurnLimit m a) ((acc + activeCountRem a.preset m a.state idx rem 0) / churnLimitQuotient m a))) p) ∧
        ScalarBoard mf ∧ StateAgrees e.canRead mf sf := by
  intro rem
  have hadm := hAdm.1.2
  obtain ⟨v, _, hpre_eq, hImg⟩ := hAdm.2
  dsimp only [HasImage] at hImg
  rw [hpre_eq] at hImg
  have hRamAll := (show ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 by
    rw [← hImg.2.2.2.1]; exact hadm.board).2
  have hHim : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true := by
    rw [← hImg.2.2.2.2.2.1]; exact hadm.imageRead
  induction rem with
  | zero =>
    intro idx acc hidx_sum hacc_le mL sL hbL hagL hplL hmemL hpcL hraL ha11L ha12L ha13L ha14L ha15L ht0L hpresL
    have hz : sL.reg 15#5 = 0#64 := ha15L
    obtain ⟨m1, hstep1, hb1, hag1⟩ :=
      step_beqz a.preset mL sL e.base (loopOff a.preset) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (ch_lp_00 a.preset) hbL hagL hplL hHim hpcL
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cCpuStep sL iBeqz := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_cpu : s1 = { sL with pc := if sL.reg 15#5 = 0#64 then sL.pc + 28#64 else (cpuAdvance sL 2).pc } := by
      rw [hs1]; exact cpuStep_beqz sL
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs1_cpu]; simp only [hz, ite_true]; rw [hpcL, pc_step]; rfl
    have hs1_mem : s1.mem = sL.mem := by rw [hs1_cpu]
    have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hplL
    have hs1_memM (p : Addr) : s1.mem p = m p := by rw [hs1_mem]; exact hmemL p
    have hs1_regs : s1.regs = sL.regs := by rw [hs1_cpu]
    have hs1_reg (r : Reg) : s1.reg r = sL.reg r := by simp only [CPU.reg, hs1_regs]
    have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      (hs1_reg _).trans (hpresL r hr)
    have hacc_lt : acc < 2 ^ 64 := by
      have hvc_lt : validatorsCount m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
      change validatorsCount m a < 2 ^ 64 at hvc_lt
      omega
    obtain ⟨mf, sf, evs_t, hw_t, hacc_t, hlen_t, hcalls_t, hsp_t, hpc_f, hpres_f, ha0_f, hmem_f, hb_f, hag_f⟩ :=
      eval_tail e m a hEnt hAdm acc hacc_lt m1 s1 hb1 hag1 hs1_pl hs1_memM hs1_pc
        ((hs1_reg _).trans hraL) ((hs1_reg _).trans ha11L) ((hs1_reg _).trans ha12L)
        ((hs1_reg _).trans ht0L) hs1_pres
    refine ⟨mf, sf, ⟨sL.pc, sL.reg 2#5, cDataAccessesAt sL iBeqz, none⟩ :: evs_t,
      dual_walk_step rfl hstep1 hs1 hag1 hw_t, ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, hmem_f, hb_f, hag_f⟩
    · simp [loopAccesses, Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt, hacc_t]
    · simp only [loopSteps, activeCountRem, Nat.add_zero, List.length_cons] at hlen_t ⊢
      rw [hlen_t]
      by_cases hle : minPerEpochChurnLimit m a ≤ acc / churnLimitQuotient m a <;> simp [hle]
    · simp [Contract.calls] at hcalls_t ⊢; exact hcalls_t
    · intro ev hev
      rcases List.mem_cons.mp hev with rfl | hev'
      · exact hpresL 2 (by simp [lp64dPreservedRegs])
      · exact hsp_t ev hev'
  | succ rem ih =>
    intro idx acc hidx_sum hacc_le mL sL hbL hagL hplL hmemL hpcL hraL ha11L ha12L ha13L ha14L ha15L ht0L hpresL
    have hk : idx < validatorsCount m a := by omega
    have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) :=
      hEnt.2.2.2.2.1
    have hvpart8 : validatorsPartOffset m a % 8 = 0 := hEnt.2.2.1
    have hast8 : a.state % 8 = 0 := hEnt.1
    have hrem_lt : rem + 1 < 2 ^ 64 := by
      have hvc_lt : validatorsCount m a < 2 ^ 64 := SailData.Mem.u64At_lt m _
      change validatorsCount m a < 2 ^ 64 at hvc_lt
      omega
    have hnz : sL.reg 15#5 ≠ 0#64 := by
      rw [ha15L]; intro h
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt, show (0#64 : Addr).toNat = 0 from rfl] at ht
      omega
    -- +0x00: c.beqz a5, +28 (not taken)
    obtain ⟨m1, hstep1, hb1, hag1⟩ :=
      step_beqz a.preset mL sL e.base (loopOff a.preset) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (ch_lp_00 a.preset) hbL hagL hplL hHim hpcL
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cCpuStep sL iBeqz := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_cpu : s1 = { sL with pc := if sL.reg 15#5 = 0#64 then sL.pc + 28#64 else (cpuAdvance sL 2).pc } := by
      rw [hs1]; exact cpuStep_beqz sL
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 2) := by
      rw [hs1_cpu]; simp only [hnz, ite_false, cpuAdvance]; rw [hpcL, pc_step]
    have hs1_mem : s1.mem = sL.mem := by rw [hs1_cpu]
    have hs1_pl : CodePlaced a.preset e.base s1.mem := hs1_mem ▸ hplL
    have hs1_memM (p : Addr) : s1.mem p = m p := by rw [hs1_mem]; exact hmemL p
    have hs1_regs : s1.regs = sL.regs := by rw [hs1_cpu]
    have hs1_reg (r : Reg) : s1.reg r = sL.reg r := by simp only [CPU.reg, hs1_regs]
    have hs1_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      (hs1_reg _).trans (hpresL r hr)
    -- +0x02: ld t1, 0x68(a4) (activation_epoch)
    have hfit_act := fits_validator_field m a hfit_part hk validatorActivationEpochOffset (by decide)
    have hea_act : s1.reg 14#5 + (0x068#12 : BitVec 12).signExtend 64 =
        addr (validatorAddr m a idx + validatorActivationEpochOffset) := by
      rw [hs1_reg, ha14L, show (0x068#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 validatorActivationEpochOffset from rfl,
        ← addr_add_nat (validatorAddr m a idx) validatorActivationEpochOffset (by unfold Fits at hfit_act; omega)]
    have hal_act : (s1.reg 14#5 + (0x068#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [hea_act]
      simp only [addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hfit_act; omega : validatorAddr m a idx + validatorActivationEpochOffset < 2 ^ 64)]
      unfold validatorAddr validatorAddrAt validatorMemBytes validatorActivationEpochOffset
      change (a.state + validatorsPartOffset m a + 128 * idx + 104) % 8 = 0
      omega
    have hact_rd : ∀ j < 8, e.canRead (addr (validatorAddr m a idx + validatorActivationEpochOffset) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hadm.readPerm _ (Or.inr (Or.inl (within_validator_field m a hfit_part hk validatorActivationEpochOffset (by decide) j hj)))
    have hwin_act : RAMWindow (s1.reg 14#5 + (0x068#12 : BitVec 12).signExtend 64) 8 :=
      hea_act ▸ ramWindow_8_of_pointwise hRamAll _ hfit_act hact_rd
    have hspan_act : canReadSpan e.canRead (s1.reg 14#5 + (0x068#12 : BitVec 12).signExtend 64) 8 = true :=
      hea_act ▸ canReadSpan_of_all _ 8 hact_rd
    obtain ⟨m2, hstep2, hb2, hag2⟩ :=
      step_i_ld_off a.preset m1 s1 e.base (loopOff a.preset + 2) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x06873303#32 (cw_lp_02 a.preset) (by cases a.preset <;> decide)
        0x068#12 14#5 6#5 (dec_ldAct m1 hb1) hb1 hag1 hs1_pl hHim hs1_pc hwin_act hal_act hspan_act
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cCpuStep s1 iLdAct := ⟨_, rfl⟩
    rw [← hs2] at hag2
    have hs2_cpu : s2 = cpuPut (cpuAdvance s1 4) 6#5 (read64Mem s1.mem (s1.reg 14#5 + (0x068#12 : BitVec 12).signExtend 64)) := by
      rw [hs2]; exact cpuStep_ldAct s1
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 6) := by
      rw [hs2_cpu]; simp [hs1_pc, pc_step]
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_cpu]; rfl
    have hs2_pl : CodePlaced a.preset e.base s2.mem := hs2_mem ▸ hs1_pl
    have hs2_memM (p : Addr) : s2.mem p = m p := by rw [hs2_mem, hs1_memM]
    have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact hraL
    have hs2_11 : s2.reg 11#5 = addr a.config := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact ha11L
    have hs2_12 : s2.reg 12#5 = addr a.out := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact ha12L
    have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact ha13L
    have hs2_14 : s2.reg 14#5 = addr (validatorAddr m a idx) := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact ha14L
    have hs2_15 : s2.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact ha15L
    have hs2_5 : s2.reg 5#5 = BitVec.ofNat 64 acc := by
      rw [hs2_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_reg]; exact ht0L
    have hs2_6 : s2.reg 6#5 = BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
      rw [hs2_cpu, cpuPut_reg_eq _ (by decide), hea_act]
      have hrm : read64Mem s1.mem = read64Mem m := by congr 1; funext p; exact hs1_memM p
      rw [hrm]
      exact read64Mem_eq_ofNat_u64At m _ hfit_act
    have hs2_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs2_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]; exact hs1_pres r hr
    -- +0x06: ld t2, 0x70(a4) (exit_epoch)
    have hfit_exit := fits_validator_field m a hfit_part hk validatorExitEpochOffset (by decide)
    have hea_exit : s2.reg 14#5 + (0x070#12 : BitVec 12).signExtend 64 =
        addr (validatorAddr m a idx + validatorExitEpochOffset) := by
      rw [hs2_14, show (0x070#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 validatorExitEpochOffset from rfl,
        ← addr_add_nat (validatorAddr m a idx) validatorExitEpochOffset (by unfold Fits at hfit_exit; omega)]
    have hal_exit : (s2.reg 14#5 + (0x070#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [hea_exit]
      simp only [addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hfit_exit; omega : validatorAddr m a idx + validatorExitEpochOffset < 2 ^ 64)]
      unfold validatorAddr validatorAddrAt validatorMemBytes validatorExitEpochOffset
      change (a.state + validatorsPartOffset m a + 128 * idx + 112) % 8 = 0
      omega
    have hexit_rd : ∀ j < 8, e.canRead (addr (validatorAddr m a idx + validatorExitEpochOffset) + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => hadm.readPerm _ (Or.inr (Or.inl (within_validator_field m a hfit_part hk validatorExitEpochOffset (by decide) j hj)))
    have hwin_exit : RAMWindow (s2.reg 14#5 + (0x070#12 : BitVec 12).signExtend 64) 8 :=
      hea_exit ▸ ramWindow_8_of_pointwise hRamAll _ hfit_exit hexit_rd
    have hspan_exit : canReadSpan e.canRead (s2.reg 14#5 + (0x070#12 : BitVec 12).signExtend 64) 8 = true :=
      hea_exit ▸ canReadSpan_of_all _ 8 hexit_rd
    obtain ⟨m3, hstep3, hb3, hag3⟩ :=
      step_i_ld_off a.preset m2 s2 e.base (loopOff a.preset + 6) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) 0x07073383#32 (cw_lp_06 a.preset) (by cases a.preset <;> decide)
        0x070#12 14#5 7#5 (dec_ldExit m2 hb2) hb2 hag2 hs2_pl hHim hs2_pc hwin_exit hal_exit hspan_exit
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cCpuStep s2 iLdExit := ⟨_, rfl⟩
    rw [← hs3] at hag3
    have hs3_cpu : s3 = cpuPut (cpuAdvance s2 4) 7#5 (read64Mem s2.mem (s2.reg 14#5 + (0x070#12 : BitVec 12).signExtend 64)) := by
      rw [hs3]; exact cpuStep_ldExit s2
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 10) := by
      rw [hs3_cpu]; simp [hs2_pc, pc_step]
    have hs3_mem : s3.mem = s2.mem := by rw [hs3_cpu]; rfl
    have hs3_pl : CodePlaced a.preset e.base s3.mem := hs3_mem ▸ hs2_pl
    have hs3_memM (p : Addr) : s3.mem p = m p := by rw [hs3_mem, hs2_memM]
    have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_ra
    have hs3_11 : s3.reg 11#5 = addr a.config := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_11
    have hs3_12 : s3.reg 12#5 = addr a.out := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_12
    have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_13
    have hs3_14 : s3.reg 14#5 = addr (validatorAddr m a idx) := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_14
    have hs3_15 : s3.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_15
    have hs3_5 : s3.reg 5#5 = BitVec.ofNat 64 acc := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_5
    have hs3_6 : s3.reg 6#5 = BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
      rw [hs3_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hs2_6
    have hs3_7 : s3.reg 7#5 = BitVec.ofNat 64 (validatorExitEpoch m a idx) := by
      rw [hs3_cpu, cpuPut_reg_eq _ (by decide), hea_exit]
      have hrm : read64Mem s2.mem = read64Mem m := by congr 1; funext p; exact hs2_memM p
      rw [hrm]
      exact read64Mem_eq_ofNat_u64At m _ hfit_exit
    have hs3_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hne := lp64d_preserved_ne hr
      rw [hs3_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance_reg]; exact hs2_pres r hr
    -- +0x0a: bltu a3, t1, +10 (to loopOff + 20)
    obtain ⟨m4, hstep4, hb4, hag4⟩ :=
      step_bltu a.preset m3 s3 e.base (loopOff a.preset + 10) (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (cw_lp_0a a.preset) (by cases a.preset <;> decide)
        hb3 hag3 hs3_pl hHim hs3_pc
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cCpuStep s3 iBltu := ⟨_, rfl⟩
    rw [← hs4] at hag4
    have hs4_cpu : s4 = { s3 with pc := if (s3.reg 13#5).toNat < (s3.reg 6#5).toNat then s3.pc + 10#64 else (cpuAdvance s3 4).pc } := by
      rw [hs4]; exact cpuStep_bltu s3
    have hs4_mem : s4.mem = s3.mem := by rw [hs4_cpu]
    have hs4_pl : CodePlaced a.preset e.base s4.mem := hs4_mem ▸ hs3_pl
    have hs4_memM (p : Addr) : s4.mem p = m p := by rw [hs4_mem, hs3_memM]
    have hs4_regs : s4.regs = s3.regs := by rw [hs4_cpu]
    have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by simp only [CPU.reg, hs4_regs]
    have hs4_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      (hs4_reg _).trans (hs3_pres r hr)
    have hcur_lt : currentEpoch m a < 2 ^ 64 := by
      have hslt := SailData.Mem.u64At_lt m (a.state + beaconStateSlotOffset)
      unfold currentEpoch currentEpochAt stateSlotAt slotsPerEpoch
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hslt
    have hact_lt : validatorActivationEpoch m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
    have hexit_lt : validatorExitEpoch m a idx < 2 ^ 64 := SailData.Mem.u64At_lt m _
    have hbltu_iff : (s3.reg 13#5).toNat < (s3.reg 6#5).toNat ↔
        currentEpoch m a < validatorActivationEpoch m a idx := by
      rw [hs3_13, hs3_6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur_lt, Nat.mod_eq_of_lt hact_lt]
    by_cases hnot_act : currentEpoch m a < validatorActivationEpoch m a idx
    · -- Case 1: bltu taken -> jump to loopOff + 20, inactive
      have hcondT : (s3.reg 13#5).toNat < (s3.reg 6#5).toNat := hbltu_iff.mpr hnot_act
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 20) := by
        simp only [hs4_cpu, hcondT, ite_true, hs3_pc, pc_step]
      have hact_f : isActiveAt a.preset m a.state idx = false := by
        unfold isActiveAt
        rw [decide_eq_false_iff_not]
        exact fun ⟨hle, _⟩ => Nat.lt_le_asymm hnot_act hle
      have hrem_eq : acc + activeCountRem a.preset m a.state idx (rem + 1) 0 =
          acc + activeCountRem a.preset m a.state (idx + 1) rem 0 := by
        simp only [activeCountRem, hact_f, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨mJ3, sJ3, evs_s, hseg_s, hacc_s, hlen_s, hcalls_s, hsp_s,
          hbJ3, hagJ3, hplJ3, hmemJ3, hpcJ3, hraJ3, ha11J3, ha12J3, ha13J3, ha14J3, ha15J3, ht0J3, hpresJ3⟩ :=
        eval_loop_suffix e m a hEnt hAdm idx rem acc hk m4 s4 hb4 hag4 hs4_pl hs4_memM hs4_pc
          ((hs4_reg _).trans hs3_ra) ((hs4_reg _).trans hs3_11) ((hs4_reg _).trans hs3_12)
          ((hs4_reg _).trans hs3_13) ((hs4_reg _).trans hs3_14) ((hs4_reg _).trans hs3_15)
          ((hs4_reg _).trans hs3_5) hs4_pres
      obtain ⟨mf, sf, evs_ih, hw_ih, hacc_ih, hlen_ih, hcalls_ih, hsp_ih, hpc_f, hpres_f, ha0_f, hmem_f, hb_f, hag_f⟩ :=
        ih (idx + 1) acc (by omega) (by omega) mJ3 sJ3 hbJ3 hagJ3 hplJ3 hmemJ3 hpcJ3
          hraJ3 ha11J3 ha12J3 ha13J3 ha14J3 ha15J3 ht0J3 hpresJ3
      refine ⟨mf, sf,
        ⟨sL.pc, sL.reg 2#5, cDataAccessesAt sL iBeqz, none⟩ ::
        ⟨s1.pc, s1.reg 2#5, cDataAccessesAt s1 iLdAct, none⟩ ::
        ⟨s2.pc, s2.reg 2#5, cDataAccessesAt s2 iLdExit, none⟩ ::
        ⟨s3.pc, s3.reg 2#5, cDataAccessesAt s3 iBltu, none⟩ :: (evs_s ++ evs_ih),
        dual_walk_step rfl hstep1 hs1 hag1 (dual_walk_step rfl hstep2 hs2 hag2 (dual_walk_step rfl hstep3 hs3 hag3 (dual_walk_step rfl hstep4 hs4 hag4 (hseg_s.toDualWalk hw_ih)))),
        ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, (fun p => by rw [hmem_f p, hrem_eq]), hb_f, hag_f⟩
      · simp only [List.flatMap_cons, List.flatMap_append, hacc_s, hacc_ih, List.nil_append,
          loopAccesses, Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt, List.cons_append]
        rw [hea_act, hea_exit]
      · simp only [List.length_cons, List.length_append, hlen_s, hlen_ih, loopSteps, hnot_act, ↓reduceIte, hrem_eq]
        omega
      · simp only [Contract.calls, List.filterMap_cons, List.filterMap_append] at hcalls_s hcalls_ih ⊢
        simp [hcalls_s, hcalls_ih]
      · intro ev hev
        simp only [List.mem_cons, List.mem_append] at hev
        rcases hev with rfl | rfl | rfl | rfl | hev_s | hev_i
        · exact hpresL 2 (by simp [lp64dPreservedRegs])
        · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
        · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
        · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
        · exact hsp_s ev hev_s
        · exact hsp_ih ev hev_i
    · -- Case 2: bltu not taken -> loopOff + 14: bgeu a3, t2, +6
      have hcondF : ¬((s3.reg 13#5).toNat < (s3.reg 6#5).toNat) := mt hbltu_iff.mp hnot_act
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 14) := by
        simp only [hs4_cpu, hcondF, ite_false, cpuAdvance, hs3_pc, pc_step]
      obtain ⟨m5, hstep5, hb5, hag5⟩ :=
        step_bgeu a.preset m4 s4 e.base (loopOff a.preset + 14) (by cases a.preset <;> decide)
          (by cases a.preset <;> decide) 0x0076f363#32 (cw_lp_0e a.preset) (by cases a.preset <;> decide)
          7#5 13#5 (dec_bgeuLp m4 hb4) hb4 hag4 hs4_pl hHim hs4_pc
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cCpuStep s4 iBgeuLp := ⟨_, rfl⟩
      have hs5_cpu : s5 = { s4 with pc := if (s4.reg 7#5).toNat ≤ (s4.reg 13#5).toNat then s4.pc + 6#64 else (cpuAdvance s4 4).pc } := by
        rw [hs5]; exact cpuStep_bgeuLp s4
      have h5_eq : { s4 with pc := if (s4.reg 7#5).toNat ≤ (s4.reg 13#5).toNat then s4.pc + 6#64 else (cpuAdvance s4 4).pc } = s5 :=
        hs5_cpu.symm
      rw [h5_eq] at hag5
      have hs5_mem : s5.mem = s4.mem := by rw [hs5_cpu]
      have hs5_pl : CodePlaced a.preset e.base s5.mem := hs5_mem ▸ hs4_pl
      have hs5_memM (p : Addr) : s5.mem p = m p := by rw [hs5_mem, hs4_memM]
      have hs5_regs : s5.regs = s4.regs := by rw [hs5_cpu]
      have hs5_reg (r : Reg) : s5.reg r = s4.reg r := by simp only [CPU.reg, hs5_regs]
      have hs5_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
        (hs5_reg _).trans (hs4_pres r hr)
      have hbgeu_iff : (s4.reg 7#5).toNat ≤ (s4.reg 13#5).toNat ↔
          validatorExitEpoch m a idx ≤ currentEpoch m a := by
        rw [hs4_reg, hs4_reg, hs3_7, hs3_13, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hexit_lt, Nat.mod_eq_of_lt hcur_lt]
      by_cases hexited : validatorExitEpoch m a idx ≤ currentEpoch m a
      · -- Case 2a: bgeu taken -> jump to loopOff + 20, inactive
        have hcondT2 : (s4.reg 7#5).toNat ≤ (s4.reg 13#5).toNat := hbgeu_iff.mpr hexited
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 20) := by
          simp only [hs5_cpu, hcondT2, ite_true, hs4_pc, pc_step]
        have hact_f : isActiveAt a.preset m a.state idx = false := by
          unfold isActiveAt
          rw [decide_eq_false_iff_not]
          exact fun ⟨_, hlt⟩ => Nat.not_lt.mpr hexited hlt
        have hrem_eq : acc + activeCountRem a.preset m a.state idx (rem + 1) 0 =
            acc + activeCountRem a.preset m a.state (idx + 1) rem 0 := by
          simp only [activeCountRem, hact_f, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨mJ3, sJ3, evs_s, hseg_s, hacc_s, hlen_s, hcalls_s, hsp_s,
            hbJ3, hagJ3, hplJ3, hmemJ3, hpcJ3, hraJ3, ha11J3, ha12J3, ha13J3, ha14J3, ha15J3, ht0J3, hpresJ3⟩ :=
          eval_loop_suffix e m a hEnt hAdm idx rem acc hk m5 s5 hb5 hag5 hs5_pl hs5_memM hs5_pc
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_ra))
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_11))
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_12))
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_13))
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_14))
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_15))
            ((hs5_reg _).trans ((hs4_reg _).trans hs3_5)) hs5_pres
        obtain ⟨mf, sf, evs_ih, hw_ih, hacc_ih, hlen_ih, hcalls_ih, hsp_ih, hpc_f, hpres_f, ha0_f, hmem_f, hb_f, hag_f⟩ :=
          ih (idx + 1) acc (by omega) (by omega) mJ3 sJ3 hbJ3 hagJ3 hplJ3 hmemJ3 hpcJ3
            hraJ3 ha11J3 ha12J3 ha13J3 ha14J3 ha15J3 ht0J3 hpresJ3
        refine ⟨mf, sf,
          ⟨sL.pc, sL.reg 2#5, cDataAccessesAt sL iBeqz, none⟩ ::
          ⟨s1.pc, s1.reg 2#5, cDataAccessesAt s1 iLdAct, none⟩ ::
          ⟨s2.pc, s2.reg 2#5, cDataAccessesAt s2 iLdExit, none⟩ ::
          ⟨s3.pc, s3.reg 2#5, cDataAccessesAt s3 iBltu, none⟩ ::
          ⟨s4.pc, s4.reg 2#5, cDataAccessesAt s4 iBgeuLp, none⟩ :: (evs_s ++ evs_ih),
          dual_walk_step rfl hstep1 hs1 hag1 (dual_walk_step rfl hstep2 hs2 hag2 (dual_walk_step rfl hstep3 hs3 hag3 (dual_walk_step rfl hstep4 hs4 hag4 (dual_walk_step rfl hstep5 hs5 hag5 (hseg_s.toDualWalk hw_ih))))),
          ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, (fun p => by rw [hmem_f p, hrem_eq]), hb_f, hag_f⟩
        · simp only [List.flatMap_cons, List.flatMap_append, hacc_s, hacc_ih, List.nil_append,
            loopAccesses, Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt, List.cons_append]
          rw [hea_act, hea_exit]
        · simp only [List.length_cons, List.length_append, hlen_s, hlen_ih, loopSteps, hnot_act, hexited, ↓reduceIte, hrem_eq]
          omega
        · simp only [Contract.calls, List.filterMap_cons, List.filterMap_append] at hcalls_s hcalls_ih ⊢
          simp [hcalls_s, hcalls_ih]
        · intro ev hev
          simp only [List.mem_cons, List.mem_append] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | hev_s | hev_i
          · exact hpresL 2 (by simp [lp64dPreservedRegs])
          · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
          · exact hsp_s ev hev_s
          · exact hsp_ih ev hev_i
      · -- Case 2b: active! execute c.addi t0, 1 at loopOff + 18
        have hcondF2 : ¬((s4.reg 7#5).toNat ≤ (s4.reg 13#5).toNat) := mt hbgeu_iff.mp hexited
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 18) := by
          simp only [hs5_cpu, hcondF2, ite_false, cpuAdvance, hs4_pc, pc_step]
        obtain ⟨m6, hstep6, hb6, hag6⟩ :=
          step_caddi a.preset m5 s5 e.base (loopOff a.preset + 18) (by cases a.preset <;> decide)
            (by cases a.preset <;> decide) 0x0285#16 (ch_lp_12 a.preset) (by decide)
            1#6 5#5 (dec_caddi5 m5 hb5) hb5 hag5 hs5_pl hHim hs5_pc
        obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cCpuStep s5 iCaddi5 := ⟨_, rfl⟩
        rw [← hs6] at hag6
        have hs6_cpu : s6 = cpuPut (cpuAdvance s5 2) 5#5 (s5.reg 5#5 + (1#6 : BitVec 6).signExtend 64) := by
          rw [hs6]; exact cpuStep_caddi5 s5
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 20) := by
          rw [hs6_cpu]; simp [hs5_pc, pc_step]
        have hs6_mem : s6.mem = s5.mem := by rw [hs6_cpu]; rfl
        have hs6_pl : CodePlaced a.preset e.base s6.mem := hs6_mem ▸ hs5_pl
        have hs6_memM (p : Addr) : s6.mem p = m p := by rw [hs6_mem, hs5_memM]
        have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_reg]; exact hs3_ra
        have hs6_11 : s6.reg 11#5 = addr a.config := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_reg]; exact hs3_11
        have hs6_12 : s6.reg 12#5 = addr a.out := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_reg]; exact hs3_12
        have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_reg]; exact hs3_13
        have hs6_14 : s6.reg 14#5 = addr (validatorAddr m a idx) := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_reg]; exact hs3_14
        have hs6_15 : s6.reg 15#5 = BitVec.ofNat 64 (rem + 1) := by
          rw [hs6_cpu, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_reg, hs4_reg]; exact hs3_15
        have hs6_5 : s6.reg 5#5 = BitVec.ofNat 64 (acc + 1) := by
          rw [hs6_cpu, cpuPut_reg_eq _ (by decide), hs5_reg, hs4_reg, hs3_5]
          have h1 : (1#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 1 := rfl
          rw [h1, ← BitVec.ofNat_add]
        have hs6_pres (r : Nat) (hr : r ∈ lp64dPreservedRegs) : s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
          have hne := lp64d_preserved_ne hr
          rw [hs6_cpu, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]; exact hs5_pres r hr
        have hact_t : isActiveAt a.preset m a.state idx = true := by
          change decide (validatorActivationEpoch m a idx ≤ currentEpoch m a ∧
            currentEpoch m a < validatorExitEpoch m a idx) = true
          rw [decide_eq_true_eq]; constructor <;> omega
        have hrem_eq : acc + activeCountRem a.preset m a.state idx (rem + 1) 0 =
            (acc + 1) + activeCountRem a.preset m a.state (idx + 1) rem 0 := by
          simp only [activeCountRem, hact_t, ↓reduceIte]
          rw [activeCountRem_acc a.preset m a.state rem (idx + 1) 1]
          omega
        obtain ⟨mJ3, sJ3, evs_s, hseg_s, hacc_s, hlen_s, hcalls_s, hsp_s,
            hbJ3, hagJ3, hplJ3, hmemJ3, hpcJ3, hraJ3, ha11J3, ha12J3, ha13J3, ha14J3, ha15J3, ht0J3, hpresJ3⟩ :=
          eval_loop_suffix e m a hEnt hAdm idx rem (acc + 1) hk m6 s6 hb6 hag6 hs6_pl hs6_memM hs6_pc
            hs6_ra hs6_11 hs6_12 hs6_13 hs6_14 hs6_15 hs6_5 hs6_pres
        obtain ⟨mf, sf, evs_ih, hw_ih, hacc_ih, hlen_ih, hcalls_ih, hsp_ih, hpc_f, hpres_f, ha0_f, hmem_f, hb_f, hag_f⟩ :=
          ih (idx + 1) (acc + 1) (by omega) (by omega) mJ3 sJ3 hbJ3 hagJ3 hplJ3 hmemJ3 hpcJ3
            hraJ3 ha11J3 ha12J3 ha13J3 ha14J3 ha15J3 ht0J3 hpresJ3
        refine ⟨mf, sf,
          ⟨sL.pc, sL.reg 2#5, cDataAccessesAt sL iBeqz, none⟩ ::
          ⟨s1.pc, s1.reg 2#5, cDataAccessesAt s1 iLdAct, none⟩ ::
          ⟨s2.pc, s2.reg 2#5, cDataAccessesAt s2 iLdExit, none⟩ ::
          ⟨s3.pc, s3.reg 2#5, cDataAccessesAt s3 iBltu, none⟩ ::
          ⟨s4.pc, s4.reg 2#5, cDataAccessesAt s4 iBgeuLp, none⟩ ::
          ⟨s5.pc, s5.reg 2#5, cDataAccessesAt s5 iCaddi5, none⟩ :: (evs_s ++ evs_ih),
          dual_walk_step rfl hstep1 hs1 hag1 (dual_walk_step rfl hstep2 hs2 hag2 (dual_walk_step rfl hstep3 hs3 hag3 (dual_walk_step rfl hstep4 hs4 hag4 (dual_walk_step rfl hstep5 hs5 hag5 (dual_walk_step rfl hstep6 hs6 hag6 (hseg_s.toDualWalk hw_ih)))))),
          ?_, ?_, ?_, ?_, hpc_f, hpres_f, ha0_f, (fun p => by rw [hmem_f p, hrem_eq]), hb_f, hag_f⟩
        · simp only [List.flatMap_cons, List.flatMap_append, hacc_s, hacc_ih, List.nil_append,
            loopAccesses, Lantern.RISCV64.lantern_get_validator_churn_limit.dataAccessesAt, List.cons_append]
          rw [hea_act, hea_exit]
        · simp only [List.length_cons, List.length_append, hlen_s, hlen_ih, loopSteps, hnot_act, hexited, ↓reduceIte, hrem_eq]
          omega
        · simp only [Contract.calls, List.filterMap_cons, List.filterMap_append] at hcalls_s hcalls_ih ⊢
          simp [hcalls_s, hcalls_ih]
        · intro ev hev
          simp only [List.mem_cons, List.mem_append] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev_s | hev_i
          · exact hpresL 2 (by simp [lp64dPreservedRegs])
          · exact hs1_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs2_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs3_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs4_pres 2 (by simp [lp64dPreservedRegs])
          · exact hs5_pres 2 (by simp [lp64dPreservedRegs])
          · exact hsp_s ev hev_s
          · exact hsp_ih ev hev_i

theorem cEval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) :
    ∃ mf sf evs, DualWalk e.canRead e.sail e.cpu mf sf evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = fullSteps m a ∧
      Contract.calls e evs = [] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sf.reg 10#5 = BitVec.ofNat 64 Status.OK ∧
      (∀ p, sf.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (expectedChurnLimit m a)) p) ∧
      ScalarBoard mf ∧ StateAgrees e.canRead mf sf := by
  obtain ⟨mP, sP, evsP, hsegP, haccP, hlenP, hcallsP, hspP, hbP, hagP, hplP, hmemP, hpcP,
      hraP, h11P, h12P, h13P, h14P, h15P, h5P, hpresP⟩ :=
    eval_prelude e m a hEnt hAdm
  obtain ⟨mf, sf, evsL, hwalkL, haccL, hlenL, hcallsL, hspL, hpcF, hpresF, ha0F, hmemF, hbF, hagF⟩ :=
    eval_loop_and_tail e m a hEnt hAdm (validatorsCount m a) 0 0 (Nat.zero_add _) (Nat.zero_le _)
      mP sP hbP hagP hplP hmemP hpcP hraP h11P h12P h13P h14P h15P h5P hpresP
  have hact_eq : 0 + activeCountRem a.preset m a.state 0 (validatorsCount m a) 0 = activeCount m a := by
    unfold activeCount; simp
  have hexp_eq : max (minPerEpochChurnLimit m a)
      ((0 + activeCountRem a.preset m a.state 0 (validatorsCount m a) 0) / churnLimitQuotient m a) =
      expectedChurnLimit m a := by
    dsimp only [expectedChurnLimit]; rw [hact_eq]
  refine ⟨mf, sf, evsP ++ evsL, hsegP.toDualWalk hwalkL, ?_, ?_, ?_, ?_, hpcF, hpresF, ha0F, ?_, ?_⟩
  · dsimp only [fullAccesses]; rw [List.flatMap_append, haccP, haccL, ← List.append_assoc]
  · dsimp only [fullSteps]; rw [List.length_append, hlenP, hlenL, hact_eq, Nat.add_assoc]
  · rw [calls_append, hcallsP, hcallsL]; rfl
  · intro ev hev
    rcases List.mem_append.mp hev with hevP | hevL
    · exact hspP ev hevP
    · exact hspL ev hevL
  · intro p; rw [hmemF p, hexp_eq]
  · exact ⟨hbF, hagF⟩


end CalleeHelper

abbrev spec := Lantern.Reference.GetValidatorActivationChurnLimit.spec
abbrev argsList := Lantern.Reference.GetValidatorActivationChurnLimit.argsList

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| 0x00000097#32

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| 0x000080e7#32

def linkedByte (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : BitVec 8 :=
  if 10 ≤ i ∧ i < 14 then (auipcWord hi).extractLsb' (8 * (i - 10)) 8
  else if 14 ≤ i ∧ i < 18 then (jalrWord lo).extractLsb' (8 * (i - 14)) 8
  else if 26 ≤ i ∧ i < 30 then (0x00537363#32 : BitVec 32).extractLsb' (8 * (i - 26)) 8
  else if h : i < bytes0.size then bytes0[i].toBitVec else 0#8


def HasImage (e : Env) (cPreset : Preset) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = (ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  ∃ cBase : Addr, ∃ hi : BitVec 20, ∃ lo : BitVec 12,
    relocations0 = [
      ⟨0xa, "lantern_get_validator_churn_limit", "R_RISCV_CALL_PLT"⟩,
      ⟨0x1a, ".local+0x20", "R_RISCV_BRANCH"⟩
    ] ∧
    e.calleeName cBase = "lantern_get_validator_churn_limit" ∧
    (e.base + 10#64 + (hi.signExtend 64 <<< 12)) + lo.signExtend 64 = cBase ∧
    e.placed = (RAMWindow e.base (bytes0.size + 2) ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i) ∧
    e.canRead (e.base + 46#64) 1 = true ∧ e.canRead (e.base + 47#64) 1 = true ∧
    Lantern.RISCV64.lantern_get_validator_churn_limit.CodePlaced cPreset cBase e.cpu.mem ∧
    (∀ p, Within cBase.toNat (Lantern.RISCV64.lantern_get_validator_churn_limit.fetchTextBytes cPreset) p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ Lantern.Models.RISCV64.lantern_get_validator_churn_limit.variants, HasImage e v.preset

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ Lantern.Models.RISCV64.lantern_get_validator_churn_limit.variants, v.preset = p ∧ HasImage e v.preset

def machine : Lantern.Contract.Machine GetValidatorActivationChurnLimit.Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

def stepBound (m : Lantern.Reference.Memory) (a : GetValidatorActivationChurnLimit.Args) : Nat :=
  39 + 9 * GetValidatorChurnLimit.validatorsCount m (GetValidatorActivationChurnLimit.toChurnArgs a)

/-! ## Dual-Walk Callee Composition Infrastructure -/


private theorem getLsbD_bvAppend {n m : Nat} (x : BitVec n) (y : BitVec m) (k : Nat) :
    (x.append y).getLsbD k = if k < m then y.getLsbD k else x.getLsbD (k - m) :=
  BitVec.getLsbD_append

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
  · have hmem : (setPC written target).mem = m.mem := by
      dsimp only [written, next]
      simp only [setPC, setNextPC, writeGpr]
      split <;> rfl
    simpa [cpuPut_mem] using agree.ram.of_mem_eq hmem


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

private theorem read64Mem_congr (m₁ m₂ : Lantern.Reference.Memory) (a : Addr)
    (h : ∀ j < 8, m₁ (a + BitVec.ofNat 64 j) = m₂ (a + BitVec.ofNat 64 j)) :
    read64Mem m₁ a = read64Mem m₂ a := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [BitVec.add_zero] at h0
  simp only [read64Mem, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem read64Mem_store64Mem (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    read64Mem (store64Mem m (addr a) v) (addr a) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ a hfit, u64At_store64Mem m a v hfit]

private theorem apart_of_not_both_within {a n b k : Nat}
    (ha : Fits a n) (_hb : Fits b k) (hn : 0 < n) (hk : 0 < k)
    (hdisj : ∀ p : Addr, Within a n p → Within b k p → False) :
    Apart a n b k := by
  unfold Fits at ha
  unfold Apart
  by_cases h1 : a + n ≤ b
  · exact Or.inl h1
  · by_cases h2 : b + k ≤ a
    · exact Or.inr h2
    · exfalso
      have h1' : b < a + n := by omega
      have h2' : a < b + k := by omega
      let m := max a b
      have hm1 : a ≤ m := Nat.le_max_left a b
      have hm2 : b ≤ m := Nat.le_max_right a b
      have hmn : m < a + n := by omega
      have hmk : m < b + k := by omega
      have hm_lt : m < 2 ^ 64 := by omega
      apply hdisj (addr m)
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]; omega
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]; omega

private theorem apart_zero_of_mod8 {a b : Nat} (ha : a % 8 = 0) (hb : b % 8 = 0) :
    Apart a 8 b 0 := by
  unfold Apart; omega

private theorem bv64_sub_sub48_le (sp : Addr) : (sp - (sp - 48#64)).toNat ≤ 48 := by
  have h : sp - (sp - 48#64) = 48#64 := by bv_omega
  rw [h]; decide


open Lantern.Reference.GetValidatorActivationChurnLimit

/-! ## Caller Word Arithmetic, Image Byte Checks, and Instruction Decodes -/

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
    (ext_decode (auipcWord hi20)).run s = .ok (iAuipc hi20) s := by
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
    (ext_decode (jalrWord lo12)).run s = .ok (iJalr lo12) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_ntl, jalr_ne_pause, jalr_ne_lpad,
    jalr_extract_19_15, jalr_extract_14_12, jalr_extract_11_7,
    jalr_extract_6_0, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]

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


private theorem addr_add_nat (a b : Nat) : addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem pc_step (base : Addr) (off delta : Nat) :
    base + BitVec.ofNat 64 off + BitVec.ofNat 64 delta = base + BitVec.ofNat 64 (off + delta) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧
    BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 ∧
    BitVec.ofNat 5 r ≠ 12#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem mask1_eq_of_even (a : Addr) (heven : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : a[0] = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
    simp [h0]
  · simp [hi0, hi]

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

private theorem read16_linked (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 1 < 46)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((linkedByte hi lo (off + 1)).append (linkedByte hi lo off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

private theorem read32_linked (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 3 < 46)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i) :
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

private theorem bytes4_append_extract (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
  by_cases h8 : k < 8
  · simp [hk, h8]
  · by_cases h16 : k < 16
    · have hA : k - 8 < 8 := by omega
      have hK : 8 + (k - 8) = k := by omega
      simp [hk, h8, hA, hK, BitVec.getLsbD_eq_getElem]
    · by_cases h24 : k < 24
      · have hA : ¬(k - 8 < 8) := by omega
        have hB : k - 8 - 8 < 8 := by omega
        have hK : 16 + (k - 8 - 8) = k := by omega
        simp [hk, h8, hA, hB, hK, BitVec.getLsbD_eq_getElem]
      · have hA : ¬(k - 8 < 8) := by omega
        have hB : ¬(k - 8 - 8 < 8) := by omega
        have hC : k - 8 - 8 - 8 < 8 := by omega
        have hK : 24 + (k - 8 - 8 - 8) = k := by omega
        simp [hk, h8, hA, hB, hC, hK, BitVec.getLsbD_eq_getElem]

private theorem read32_linked_auipc (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 10) 4 = auipcWord hi := by
  rw [read32_linked s base hi lo 10 (by decide) hCode]
  dsimp only [linkedByte]
  simp only [show (10 ≤ 10 + 3 ∧ 10 + 3 < 14) from by decide,
    show (10 ≤ 10 + 2 ∧ 10 + 2 < 14) from by decide,
    show (10 ≤ 10 + 1 ∧ 10 + 1 < 14) from by decide,
    show (10 ≤ 10 ∧ 10 < 14) from by decide,
    show 8 * (10 + 3 - 10) = 24 from rfl,
    show 8 * (10 + 2 - 10) = 16 from rfl,
    show 8 * (10 + 1 - 10) = 8 from rfl,
    show 8 * (10 - 10) = 0 from rfl]
  exact bytes4_append_extract (auipcWord hi)

private theorem read32_linked_jalr (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 14) 4 = jalrWord lo := by
  rw [read32_linked s base hi lo 14 (by decide) hCode]
  dsimp only [linkedByte]
  simp only [show ¬(10 ≤ 14 + 3 ∧ 14 + 3 < 14) from by decide,
    show ¬(10 ≤ 14 + 2 ∧ 14 + 2 < 14) from by decide,
    show ¬(10 ≤ 14 + 1 ∧ 14 + 1 < 14) from by decide,
    show ¬(10 ≤ 14 ∧ 14 < 14) from by decide,
    show (14 ≤ 14 + 3 ∧ 14 + 3 < 18) from by decide,
    show (14 ≤ 14 + 2 ∧ 14 + 2 < 18) from by decide,
    show (14 ≤ 14 + 1 ∧ 14 + 1 < 18) from by decide,
    show (14 ≤ 14 ∧ 14 < 18) from by decide,
    ↓reduceIte,
    show 8 * (14 + 3 - 14) = 24 from rfl,
    show 8 * (14 + 2 - 14) = 16 from rfl,
    show 8 * (14 + 1 - 14) = 8 from rfl,
    show 8 * (14 - 14) = 0 from rfl]
  exact bytes4_append_extract (jalrWord lo)

private theorem read32_linked_bgeu (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 26) 4 = 0x00537363#32 := by
  rw [read32_linked s base hi lo 26 (by decide) hCode]
  dsimp only [linkedByte]
  simp only [show ¬(10 ≤ 26 + 3 ∧ 26 + 3 < 14) from by decide,
    show ¬(10 ≤ 26 + 2 ∧ 26 + 2 < 14) from by decide,
    show ¬(10 ≤ 26 + 1 ∧ 26 + 1 < 14) from by decide,
    show ¬(10 ≤ 26 ∧ 26 < 14) from by decide,
    show ¬(14 ≤ 26 + 3 ∧ 26 + 3 < 18) from by decide,
    show ¬(14 ≤ 26 + 2 ∧ 26 + 2 < 18) from by decide,
    show ¬(14 ≤ 26 + 1 ∧ 26 + 1 < 18) from by decide,
    show ¬(14 ≤ 26 ∧ 26 < 18) from by decide,
    show (26 ≤ 26 + 3 ∧ 26 + 3 < 30) from by decide,
    show (26 ≤ 26 + 2 ∧ 26 + 2 < 30) from by decide,
    show (26 ≤ 26 + 1 ∧ 26 + 1 < 30) from by decide,
    show (26 ≤ 26 ∧ 26 < 30) from by decide,
    ↓reduceIte]
  decide

private theorem dec_addi16sp_sub (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7179#16).run m = .ok iAddi16spSub m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi16spSub
  simp (config := {decide := true}) [run_andM, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp4_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xf006#16).run m = .ok iSdsp4_1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp4_1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp0_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe02e#16).run m = .ok iSdsp0_11 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp0_11
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp1_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe432#16).run m = .ok iSdsp1_12 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp1_12
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_addi4spn12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0810#16).run m = .ok iAddi4spn12 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi4spn12
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ldsp0_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6582#16).run m = .ok iLdsp0_11 m := by
  have hne : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp0_11
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_ldsp2_5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x62c2#16).run m = .ok iLdsp2_5 m := by
  have hne : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp2_5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld168 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0a85b303#32).run m = .ok iLd168 m := by
  unfold ext_decode encdec_backwards iLd168
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeuCap (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00537363#32).run m = .ok iBgeuCap m := by
  unfold ext_decode encdec_backwards iBgeuCap
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cmv5_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x829a#16).run m = .ok iCmv5_6 m := by
  have hne : (regidx.Regidx 5#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  have hne2 : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCmv5_6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne2]

private theorem dec_ldsp1_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6322#16).run m = .ok iLdsp1_6 m := by
  have hne : (regidx.Regidx 6#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp1_6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd5_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00533023#32).run m = .ok iSd5_6 m := by
  unfold ext_decode encdec_backwards iSd5_6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cli10_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok iCli10_0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli10_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ldsp4_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7082#16).run m = .ok iLdsp4_1 m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp4_1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_addi16sp_add (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6145#16).run m = .ok iAddi16spAdd m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi16spAdd
  simp (config := {decide := true}) [run_andM, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_jr_ra (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iJrRa m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iJrRa
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

/-! ## Caller Step Proofs (`bytes0`, 46 bytes, 48-byte fetch window) -/

private theorem caller_rvc_pre {canRead : Addr → Nat → Bool}
    {base : Addr} {s : CPU} {off : Nat}
    (hPlaced : RAMWindow base 48) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead48 : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 2 ≤ 46) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧ RAMWindow s.pc 2 ∧ (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) := by
  have hlt := hPlaced.noWrap
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead48
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  exact ⟨hm2, hWin2, hWin4, fun _ => hSpan 2 (by decide), fun _ => hSpan 4 (by decide)⟩

private theorem caller_base_pre {canRead : Addr → Nat → Bool}
    {base : Addr} {s : CPU} {off : Nat}
    (hPlaced : RAMWindow base 48) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead48 : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ 46) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧ RAMWindow s.pc 4 ∧ (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true) := by
  have hlt := hPlaced.noWrap
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead48
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan2b : canReadSpan canRead (s.pc + 2#64) 2 = true := by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply canReadSpan_of; intro j hj; apply hImgRead48
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + 2 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + 2 + j) < 2 ^ 64)]
    omega
  exact ⟨hm2, hWin4, fun _ => hSpan 4 (by decide), fun _ => hSpan 2 (by decide), fun _ => hSpan2b⟩

private theorem step_addi16sp_sub {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some iAddi16spSub) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi16spSub) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0x7179#16 := by
    rw [hPc, read16_linked s base hi lo 0 (by decide) hCode]; simp [linkedByte]; decide
  let exp0 : instruction := .Make_instruction_I (.ITYPE ((61#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported iAddi16spSub).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp0) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((61#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 iAddi16spSub exp0 2#5
      (s.reg 2#5 + (((61#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x7179#16 hw16 (by decide) iAddi16spSub (dec_addi16sp_sub m hBoard) hret, hboard', hagree'⟩

private theorem step_sdsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 46) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (src : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (off12, .Regidx src, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + off12.signExtend 64) (s.reg src) })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src 2#5 off12 hWin hAlign hexpand
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; rfl
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4 hw16val hw16 hrvc inst hdec hret, hboard', hagree''⟩

private theorem step_sdsp4_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 2)
    (hWin : RAMWindow (s.reg 2#5 + 32#64) 8) (hAlign : (s.reg 2#5 + 32#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp4_1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp4_1) := by
  have hw16 : readValue s.mem s.pc 2 = 0xf006#16 := by
    rw [hPc, read16_linked s base hi lo 2 (by decide) hCode]; simp [linkedByte]; decide
  have ha32 : (32#12 : BitVec 12).signExtend 64 = 32#64 := rfl
  exact step_sdsp_gen m s base 2 (by decide) (by decide) 0xf006#16 iSdsp4_1 1#5 32#12
    (dec_sdsp4_1 m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha32])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha32]) (by rwa [ha32])

private theorem step_sdsp0_11 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 4)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp0_11) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp0_11) := by
  have hw16 : readValue s.mem s.pc 2 = 0xe02e#16 := by
    rw [hPc, read16_linked s base hi lo 4 (by decide) hCode]; simp [linkedByte]; decide
  have ha0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  exact step_sdsp_gen m s base 4 (by decide) (by decide) 0xe02e#16 iSdsp0_11 11#5 0#12
    (dec_sdsp0_11 m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha0])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by simpa [ha0] using hWin) (by simpa [ha0] using hAlign)

private theorem step_sdsp1_12 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 6)
    (hWin : RAMWindow (s.reg 2#5 + 8#64) 8) (hAlign : (s.reg 2#5 + 8#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp1_12) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp1_12) := by
  have hw16 : readValue s.mem s.pc 2 = 0xe432#16 := by
    rw [hPc, read16_linked s base hi lo 6 (by decide) hCode]; simp [linkedByte]; decide
  have ha8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  exact step_sdsp_gen m s base 6 (by decide) (by decide) 0xe432#16 iSdsp1_12 12#5 8#12
    (dec_sdsp1_12 m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha8])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha8]) (by rwa [ha8])

private theorem step_addi4spn12 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 8) :
    ∃ m', stepScalar.run m = .ok (some iAddi4spn12) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi4spn12) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0x0810#16 := by
    rw [hPc, read16_linked s base hi lo 8 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE (16#12, .Regidx 2#5, .Regidx 12#5, .ADDI))
  have hexpand : (executeSupported iAddi4spn12).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 16#12 2#5 12#5 .ADDI
  dsimp only at hexec
  have ha16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  rw [ha16] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 iAddi4spn12 exp 12#5 (s.reg 2#5 + 16#64) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x0810#16 hw16 (by decide) iAddi4spn12 (dec_addi4spn12 m hBoard) hret, hboard', hagree'⟩

private theorem step_auipc {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 10) :
    ∃ m', stepScalar.run m = .ok (some (iAuipc hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iAuipc hi)) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = auipcWord hi := by
    rw [hPc]; exact read32_linked_auipc s base hi lo hCode
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 10 (by decide) hCode]
    apply isRVC_of_low3
    dsimp only [linkedByte]
    rw [ite_eq_left ⟨Nat.le_refl 10, by decide⟩]
    exact auipc_low_mod4 hi
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#5 hi
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 (iAuipc hi) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4
    hSpan4 hSpan2 hSpan2b
    (auipcWord hi) hw32 hnrvc (iAuipc hi) (dec_auipc m hBoard hi) hret, hboard', hagree'⟩

private theorem step_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 14)
    (hTargetMod : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (iJalr lo)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iJalr lo)) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = jalrWord lo := by
    rw [hPc]; exact read32_linked_jalr s base hi lo hCode
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 14 (by decide) hCode]
    apply isRVC_of_low3
    dsimp only [linkedByte]
    have hnot1 : ¬(10 ≤ 14 ∧ 14 < 14) := by omega
    have hcond2 : 14 ≤ 14 ∧ 14 < 18 := ⟨Nat.le_refl 14, by decide⟩
    rw [ite_eq_right hnot1, ite_eq_left hcond2]
    exact jalr_low_mod4 lo
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jalr m s hAgree hBoard 4 lo 1#5 1#5 hTargetMod
  have hMask : Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 = s.reg 1#5 + lo.signExtend 64 :=
    sail_update_even _ hTargetMod
  have hagree'' : StateAgrees canRead m' (cpuStep s (iJalr lo)) := by
    simpa [cpuStep, hMask] using hagree'
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4
    hSpan4 hSpan2 hSpan2b
    (jalrWord lo) hw32 hnrvc (iJalr lo) (dec_jalr m hBoard lo) hret, hboard', hagree''⟩

private theorem step_ldsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 46) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (rd : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + off12.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
  let exp : instruction := .Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := next) rfl
  have hex := execute_LOAD8_RAM (canRead := canRead) next s 2#5 rd off12 hboardNext (hAgree.regs.next _) hramNext hWin hAlign hSpanSp
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst exp rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)) hexpand hex
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]; exact hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4 hw16val hw16 hrvc inst hdec hret, hboard', hagree''⟩

private theorem step_ldsp0_11 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 18)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp0_11) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp0_11) := by
  have hw16 : readValue s.mem s.pc 2 = 0x6582#16 := by
    rw [hPc, read16_linked s base hi lo 18 (by decide) hCode]; simp [linkedByte]; decide
  have ha0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  exact step_ldsp_gen m s base 18 (by decide) (by decide) 0x6582#16 iLdsp0_11 11#5 0#12
    (dec_ldsp0_11 m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha0])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by simpa [ha0] using hWin) (by simpa [ha0] using hAlign) (by simpa [ha0] using hSpanSp)

private theorem step_ldsp2_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 20)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 16#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp2_5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp2_5) := by
  have hw16 : readValue s.mem s.pc 2 = 0x62c2#16 := by
    rw [hPc, read16_linked s base hi lo 20 (by decide) hCode]; simp [linkedByte]; decide
  have ha16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  exact step_ldsp_gen m s base 20 (by decide) (by decide) 0x62c2#16 iLdsp2_5 5#5 16#12
    (dec_ldsp2_5 m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha16])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha16]) (by rwa [ha16]) (by rwa [ha16])

private theorem step_ld168 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 22)
    (hWin : RAMWindow (s.reg 11#5 + 168#64) 8) (hAlign : (s.reg 11#5 + 168#64).toNat % 8 = 0)
    (hSpanData : canReadSpan canRead (s.reg 11#5 + 168#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLd168) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLd168) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x0a85b303#32 := by
    rw [hPc, read32_linked s base hi lo 22 (by decide) hCode]; simp [linkedByte]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 22 (by decide) hCode]; simp [linkedByte]; decide
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
  have ha168 : (0x0a8#12 : BitVec 12).signExtend 64 = 168#64 := rfl
  have hex := execute_LOAD8_RAM (canRead := canRead) (setNextPC m (cpuAdvance s 4).pc) s
    11#5 6#5 0x0a8#12 hboardNext (hAgree.regs.next _) hramNext
    (by rwa [ha168]) (by rwa [ha168]) (by rwa [ha168])
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 iLd168 6#5 (read64Mem s.mem (s.reg 11#5 + (0x0a8#12 : BitVec 12).signExtend 64)) hex
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4
    hSpan4 hSpan2 hSpan2b
    0x0a85b303#32 hw32 hnrvc iLd168 (dec_ld168 m hBoard) hret, hboard', hagree'⟩

private theorem step_bgeuCap {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 26) :
    ∃ m', stepScalar.run m = .ok (some iBgeuCap) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBgeuCap) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x00537363#32 := by
    rw [hPc]; exact read32_linked_bgeu s base hi lo hCode
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 26 (by decide) hCode]; simp [linkedByte]; decide
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm_eq : (6#13 : BitVec 13).signExtend 64 = 6#64 := by decide
  have himm2 : ((6#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported iBgeuCap).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 5#5).toNat ≤ (s.reg 6#5).toNat) = true then
          setNextPC next (s.pc + 6#64)
        else next) := by
    have he := run_BTYPE_BGEU next s (hAgree.regs.next pc')
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 6#5 5#5 6#13 himm2 hm2
    rw [himm_eq] at he
    by_cases hc : (s.reg 5#5).toNat ≤ (s.reg 6#5).toNat
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch m s hAgree hBoard 4 iBgeuCap (decide ((s.reg 5#5).toNat ≤ (s.reg 6#5).toNat))
      (s.pc + 6#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 5#5).toNat ≤ (s.reg 6#5).toNat) = true
        then s.pc + 6#64 else pc' } = cpuStep s iBgeuCap := by
    by_cases hc : (s.reg 5#5).toNat ≤ (s.reg 6#5).toNat <;> simp [hc, cpuStep, pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x00537363#32 hw32 hnrvc iBgeuCap (dec_bgeuCap m hBoard) hret, hboard', hagree'⟩

private theorem step_cmv5_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 30) :
    ∃ m', stepScalar.run m = .ok (some iCmv5_6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCmv5_6) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0x829a#16 := by
    rw [hPc, read16_linked s base hi lo 30 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, zreg, .Regidx 5#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCmv5_6).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 5#5 (s.reg 6#5)) := by
    have he := exec_RTYPE next s (hAgree.regs.next pc') 6#5 0#5 5#5 .ADD
    have hz : s.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he; rw [hz, BitVec.zero_add] at he; simpa [exp, h0] using he
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 iCmv5_6 exp 5#5 (s.reg 6#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x829a#16 hw16 (by decide) iCmv5_6 (dec_cmv5_6 m hBoard) hret, hboard', hagree'⟩

private theorem step_ldsp1_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 32)
    (hWin : RAMWindow (s.reg 2#5 + 8#64) 8) (hAlign : (s.reg 2#5 + 8#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 8#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp1_6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp1_6) := by
  have hw16 : readValue s.mem s.pc 2 = 0x6322#16 := by
    rw [hPc, read16_linked s base hi lo 32 (by decide) hCode]; simp [linkedByte]; decide
  have ha8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  exact step_ldsp_gen m s base 32 (by decide) (by decide) 0x6322#16 iLdsp1_6 6#5 8#12
    (dec_ldsp1_6 m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha8])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha8]) (by rwa [ha8]) (by rwa [ha8])

private theorem step_sd5_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 34)
    (hWin : RAMWindow (s.reg 6#5) 8) (hAlign : (s.reg 6#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSd5_6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSd5_6) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x00533023#32 := by
    rw [hPc, read32_linked s base hi lo 34 (by decide) hCode]; simp [linkedByte]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 34 (by decide) hCode]; simp [linkedByte]; decide
  have ha0 : s.reg 6#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 6#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8 m s hAgree hBoard 5#5 6#5 0#12 (by rwa [ha0]) (by rwa [ha0])
  have hagree'' : StateAgrees canRead m' (cpuStep s iSd5_6) := by
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; dsimp only [cpuStep, store64Mem]; rw [ha0]; rfl
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4
    hSpan4 hSpan2 hSpan2b
    0x00533023#32 hw32 hnrvc iSd5_6 (dec_sd5_6 m hBoard) hret, hboard', hagree''⟩

private theorem step_cli10_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 38) :
    ∃ m', stepScalar.run m = .ok (some iCli10_0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCli10_0) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hPc, read16_linked s base hi lo 38 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported iCli10_0).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0#12 0#5 10#5 .ADDI
  have hz : s.reg 0#5 = 0#64 := rfl
  have h0 : zreg = .Regidx 0#5 := rfl
  dsimp only at hexec; rw [hz, BitVec.zero_add, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl] at hexec
  have hexec' : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 10#5 0#64) := by
    simpa [exp, h0] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 iCli10_0 exp 10#5 0#64 hexpand hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x4501#16 hw16 (by decide) iCli10_0 (dec_cli10_0 m hBoard) hret, hboard', hagree'⟩

private theorem step_ldsp4_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 40)
    (hWin : RAMWindow (s.reg 2#5 + 32#64) 8) (hAlign : (s.reg 2#5 + 32#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 32#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp4_1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp4_1) := by
  have hw16 : readValue s.mem s.pc 2 = 0x7082#16 := by
    rw [hPc, read16_linked s base hi lo 40 (by decide) hCode]; simp [linkedByte]; decide
  have ha32 : (32#12 : BitVec 12).signExtend 64 = 32#64 := rfl
  exact step_ldsp_gen m s base 40 (by decide) (by decide) 0x7082#16 iLdsp4_1 1#5 32#12
    (dec_ldsp4_1 m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha32])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha32]) (by rwa [ha32]) (by rwa [ha32])

private theorem step_addi16sp_add {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 42) :
    ∃ m', stepScalar.run m = .ok (some iAddi16spAdd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi16spAdd) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0x6145#16 := by
    rw [hPc, read16_linked s base hi lo 42 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE ((3#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported iAddi16spAdd).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((3#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 iAddi16spAdd exp 2#5
      (s.reg 2#5 + (((3#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x6145#16 hw16 (by decide) iAddi16spAdd (dec_addi16sp_add m hBoard) hret, hboard', hagree'⟩

private theorem step_jr_ra {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 48) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 48 p → canRead p 1 = true)
    (hCode : ∀ i < 46, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 44)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iJrRa) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iJrRa) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_linked s base hi lo 44 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iJrRa).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hAgree.regs.next pc')
    (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 1#5 0#5 pc' (lookup_setNextPC m pc') hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded m s hAgree hBoard 2 iJrRa exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s iJrRa := by
    simp only [cpuStep, mask1_eq_of_even _ hRa2]
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x8082#16 hw16 (by decide) iJrRa (dec_jr_ra m hBoard) hret, hboard', hagree'⟩

/-! ## Full Caller Execution, Callee Composition, `equal`, `publicTrace` -/

private theorem within_state_field (a : Args) (hfit : Fits a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset) {j : Nat} (hj : j < 8) :
    Within a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) (addr (a.state + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [addr_add_nat]
  unfold Within
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.state + off + j < 2 ^ 64)]
  omega

private theorem within_config_field (a : Args) (hfit : Fits a.config GetValidatorChurnLimit.configSize)
    (off : Nat) (hoff : off + 8 ≤ GetValidatorChurnLimit.configSize) {j : Nat} (hj : j < 8) :
    Within a.config GetValidatorChurnLimit.configSize (addr (a.config + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [addr_add_nat]
  unfold Within
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + off + j < 2 ^ 64)]
  omega

private theorem within_out (a : Args) (hfit : Fits a.out 8) {j : Nat} (hj : j < 8) :
    Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [addr_add_nat]
  unfold Within
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
  omega

private theorem stack_within_sub (e : Env) (h48 : 48 ≤ (e.cpu.reg 2#5).toNat)
    (hstackB : e.bound = 48) {off : Nat} (hoff : off + 8 ≤ 48) {j : Nat} (hj : j < 8) :
    stack e (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  unfold stack
  have h48bv : (48#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hnat : (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat =
      (e.cpu.reg 2#5).toNat - 48 + off + j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_sub_of_le h48bv,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega : (e.cpu.reg 2#5).toNat - 48 + (off + j) < 2 ^ 64)]
    omega
  change (e.cpu.reg 2#5).toNat - e.bound ≤ _ ∧ _ < (e.cpu.reg 2#5).toNat
  rw [hnat, hstackB]
  omega

private theorem stack_within_sub' (e : Env) (h48 : 48 ≤ (e.cpu.reg 2#5).toNat)
    (hstackB : e.bound = 48) {off : Nat} (hoff : off + 8 ≤ 48) {j : Nat} (hj : j < 8) :
    stack e ((e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) :=
  stack_within_sub e h48 hstackB hoff hj

private theorem bv64_sub48_add_off_toNat (sp : Addr) (h48 : 48 ≤ sp.toNat) (off : Nat) (hoff : off ≤ 48) :
    (sp - 48#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 48 + off := by
  have h48bv : (48#64 : BitVec 64) ≤ sp := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le h48bv]
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 48 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by have := sp.isLt; omega : sp.toNat - 48 + off < 2 ^ 64)]



set_option maxHeartbeats 800000 in
private theorem caller_pre (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) :
    ∃ (cBase : Addr) (hi : BitVec 20) (lo : BitVec 12) (fCM : SailMachine) (fCCpu : CPU) (evsPre : List Event),
      HasImage e a.preset ∧
      e.calleeName cBase = "lantern_get_validator_churn_limit" ∧
      (e.base + 10#64 + (hi.signExtend 64 <<< 12)) + lo.signExtend 64 = cBase ∧
      RAMWindow e.base 48 ∧ e.base.toNat % 4 = 0 ∧
      (∀ p, Within e.base.toNat 48 p → e.canRead p 1 = true) ∧
      (∀ i < 46, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i) ∧
      0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 ∧
      (e.cpu.reg 2#5).toNat % 16 = 0 ∧
      e.bound = 48 ∧
      (∀ fm fs evsRest, SailDWalk e.canRead 0 fCM fCCpu fm fs evsRest →
        SailDWalk e.canRead 0 e.sail e.cpu fm fs (evsPre ++ evsRest)) ∧
      evsPre.flatMap Event.accesses =
        [⟨true, (e.cpu.reg 2#5 - 48#64) + 32#64, 8⟩,
         ⟨true, e.cpu.reg 2#5 - 48#64, 8⟩,
         ⟨true, (e.cpu.reg 2#5 - 48#64) + 8#64, 8⟩] ++
        CalleeHelper.fullAccesses m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) ∧
      evsPre.length = 7 + CalleeHelper.fullSteps m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) ∧
      Contract.calls e evsPre = ["lantern_get_validator_churn_limit"] ∧
      (∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) ∧
      ScalarBoard fCM ∧ StateAgrees e.canRead fCM fCCpu ∧
      fCCpu.pc = e.base + 18#64 ∧
      fCCpu.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fCCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ p, ¬stack e p → fCCpu.mem p = m p) ∧
      read64Mem fCCpu.mem (e.cpu.reg 2#5 - 48#64) = addr a.config ∧
      read64Mem fCCpu.mem ((e.cpu.reg 2#5 - 48#64) + 8#64) = addr a.out ∧
      read64Mem fCCpu.mem ((e.cpu.reg 2#5 - 48#64) + 32#64) = e.cpu.reg 1#5 ∧
      read64Mem fCCpu.mem ((e.cpu.reg 2#5 - 48#64) + 16#64) = BitVec.ofNat 64 (expectedChurnLimit m a) := by
  have hadm := hAdm.1.2
  obtain ⟨v, hv_mem, hpre_eq, hImg⟩ := hAdm.2
  rw [hpre_eq] at hImg
  have hImg' := hImg
  obtain ⟨hText, hEntOff, hBoardEq, hViewEq, hImgReadEq, _, cBase, hi, lo, _, hCalleeName, hTarget,
    hPlacedEq, hCR46, hCR47, hCPlaced, hCProps⟩ := hImg
  have hBoard0 : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 := hBoardEq ▸ hadm.board
  have hRamAll := hBoard0.2
  have hView0 : StateAgrees e.canRead e.sail e.cpu := hViewEq ▸ hadm.view
  have hPlaced0 : RAMWindow e.base (bytes0.size + 2) ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := hPlacedEq ▸ hadm.placed
  have hWin48 : RAMWindow e.base 48 := hPlaced0.1
  have hBase4 : e.base.toNat % 4 = 0 := hPlaced0.2.1
  have hCode46 : ∀ i < 46, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := hPlaced0.2.2
  have hImgRead0 : ∀ p, Within e.base.toNat 46 p → e.canRead p 1 = true := by
    intro p hp; apply (hImgReadEq ▸ hadm.imageRead) p; unfold image; rwa [hText]
  have hImgRead48 : ∀ p, Within e.base.toNat 48 p → e.canRead p 1 = true := by
    intro p hp
    by_cases hp46 : p.toNat < e.base.toNat + 46
    · exact hImgRead0 p ⟨hp.1, hp46⟩
    · have hno := hWin48.noWrap
      have h46 : e.base + 46#64 = p ∨ e.base + 47#64 = p := by
        have hlt : p.toNat = e.base.toNat + 46 ∨ p.toNat = e.base.toNat + 47 := by
          unfold Within at hp; omega
        rcases hlt with h46 | h47
        · left; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact h46.symm
        · right; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact h47.symm
      rcases h46 with rfl | rfl
      · exact hCR46
      · exact hCR47
  have hMem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hEntOff]
  have ha0 : e.cpu.reg 10#5 = addr a.state :=
    hadm.argRegs 0 (by simp [argsList, GetValidatorActivationChurnLimit.argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.config :=
    hadm.argRegs 1 (by simp [argsList, GetValidatorActivationChurnLimit.argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.out :=
    hadm.argRegs 2 (by simp [argsList, GetValidatorActivationChurnLimit.argsList])
  have hBound48 : e.bound = 48 := hadm.stackBound
  have hSpRAM : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 :=
    hadm.stackRAM
  have hSp48 : 48 ≤ (e.cpu.reg 2#5).toNat := by omega
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  have hSpSub48 : (e.cpu.reg 2#5 - 48#64).toNat = (e.cpu.reg 2#5).toNat - 48 := by
    have h48bv : (48#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [BitVec.toNat_sub_of_le h48bv, show (48#64 : BitVec 64).toNat = 48 from rfl]
  have hStackSubWin : ∀ {off : Nat}, off + 8 ≤ 48 → RAMWindow (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) 8 := by
    intro off hoff
    have hlo : 0x80000000 ≤ (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off).toNat := by
      rw [bv64_sub48_add_off_toNat _ hSp48 off (by omega)]; omega
    have hhi : (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off).toNat + 8 ≤ 0x100000000 := by
      rw [bv64_sub48_add_off_toNat _ hSp48 off (by omega)]; omega
    exact ⟨hlo, hhi⟩
  -- Step 0: c.addi16sp sp, -48
  obtain ⟨m1, hs0, hB1, hA1⟩ :=
    step_addi16sp_sub e.sail e.cpu e.base hi lo hBoard0.1 hView0 hWin48 hBase4 hImgRead48 hCode46 hPc0
  obtain ⟨s1, hs1_opaque⟩ : ∃ s1, s1 = cpuStep e.cpu iAddi16spSub := ⟨_, rfl⟩
  rw [← hs1_opaque] at hA1
  have hs1_def : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (((61#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) := by rw [hs1_opaque]; rfl
  have hPc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPc0]; exact pc_step e.base 0 2
  have hSp1 : s1.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs1_def, cpuPut_reg_eq _ (by decide),
      show (((61#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64) = (-48#64 : BitVec 64) from by decide]
    bv_omega
  have hMem1 : s1.mem = e.cpu.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hRa1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hA0_1 : s1.reg 10#5 = addr a.state := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha0
  have hA1_1 : s1.reg 11#5 = addr a.config := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha1
  have hA2_1 : s1.reg 12#5 = addr a.out := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha2
  have hCode1 : ∀ i < 46, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => hMem1 ▸ hCode46 i hi'
  -- Step 1: c.sdsp ra, 32(sp)
  have hWinS1 : RAMWindow (s1.reg 2#5 + 32#64) 8 := by rw [hSp1]; exact hStackSubWin (off := 32) (by decide)
  have hAlignS1 : (s1.reg 2#5 + 32#64).toNat % 8 = 0 := by
    rw [hSp1, bv64_sub48_add_off_toNat _ hSp48 32 (by decide)]; omega
  obtain ⟨m2, hs1, hB2, hA2⟩ :=
    step_sdsp4_1 m1 s1 e.base hi lo hB1 hA1 hWin48 hBase4 hImgRead48 hCode1 hPc1 hWinS1 hAlignS1
  obtain ⟨s2, hs2_opaque⟩ : ∃ s2, s2 = cpuStep s1 iSdsp4_1 := ⟨_, rfl⟩
  rw [← hs2_opaque] at hA2
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + 32#64) (s1.reg 1#5) } := by rw [hs2_opaque]; rfl
  have hPc2 : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_def]; simp only [cpuAdvance, hPc1]; exact pc_step e.base 2 2
  have hSp2 : s2.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs2_def]; dsimp only [cpuAdvance]; exact hSp1
  have hA0_2 : s2.reg 10#5 = addr a.state := by rw [hs2_def]; dsimp only [cpuAdvance]; exact hA0_1
  have hA1_2 : s2.reg 11#5 = addr a.config := by rw [hs2_def]; dsimp only [cpuAdvance]; exact hA1_1
  have hA2_2 : s2.reg 12#5 = addr a.out := by rw [hs2_def]; dsimp only [cpuAdvance]; exact hA2_1
  have hFitS32 : Fits (e.cpu.reg 2#5 - 48#64 + 32#64).toNat 8 := by
    unfold Fits; rw [bv64_sub48_add_off_toNat _ hSp48 32 (by decide)]; have := (e.cpu.reg 2#5).isLt; omega
  have hMem2_out : ∀ p, ¬Within (e.cpu.reg 2#5 - 48#64 + 32#64).toNat 8 p → s2.mem p = e.cpu.mem p := by
    intro p hnw; rw [hs2_def]; dsimp only
    rw [hSp1, show e.cpu.reg 2#5 - 48#64 + 32#64 = addr (e.cpu.reg 2#5 - 48#64 + 32#64).toNat from by
      apply BitVec.eq_of_toNat_eq; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]]
    rw [store64Mem_outside _ _ _ hFitS32 p hnw, hMem1]
  have hCode2 : ∀ i < 46, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := by
    intro i hi'; rw [hMem2_out]; exact hCode46 i hi'
    intro hw; apply (hadm.stackApart (e.base + BitVec.ofNat 64 i) (by
      unfold Within at hw
      have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        have := hWin48.noWrap; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [bv64_sub48_add_off_toNat _ hSp48 32 (by decide)] at hw
      unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound48]; omega)).1
    unfold image Within; rw [hText]; have hsz : bytes0.size = 46 := rfl; have := hWin48.noWrap; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  -- Step 2: c.sdsp a1, 0(sp)
  have hWinS2 : RAMWindow (s2.reg 2#5) 8 := by rw [hSp2]; simpa using hStackSubWin (off := 0) (by decide)
  have hAlignS2 : (s2.reg 2#5).toNat % 8 = 0 := by rw [hSp2, hSpSub48]; omega
  obtain ⟨m3, hs2, hB3, hA3⟩ :=
    step_sdsp0_11 m2 s2 e.base hi lo hB2 hA2 hWin48 hBase4 hImgRead48 hCode2 hPc2 hWinS2 hAlignS2
  obtain ⟨s3, hs3_opaque⟩ : ∃ s3, s3 = cpuStep s2 iSdsp0_11 := ⟨_, rfl⟩
  rw [← hs3_opaque] at hA3
  have hs3_def : s3 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5) (s2.reg 11#5) } := by rw [hs3_opaque]; rfl
  have hPc3 : s3.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs3_def]; simp only [cpuAdvance, hPc2]; exact pc_step e.base 4 2
  have hSp3 : s3.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs3_def]; dsimp only [cpuAdvance]; exact hSp2
  have hA0_3 : s3.reg 10#5 = addr a.state := by rw [hs3_def]; dsimp only [cpuAdvance]; exact hA0_2
  have hA1_3 : s3.reg 11#5 = addr a.config := by rw [hs3_def]; dsimp only [cpuAdvance]; exact hA1_2
  have hA2_3 : s3.reg 12#5 = addr a.out := by rw [hs3_def]; dsimp only [cpuAdvance]; exact hA2_2
  have hFitS0 : Fits (e.cpu.reg 2#5 - 48#64).toNat 8 := by
    unfold Fits; rw [hSpSub48]; have := (e.cpu.reg 2#5).isLt; omega
  have hMem3_out : ∀ p, ¬Within (e.cpu.reg 2#5 - 48#64).toNat 8 p → s3.mem p = s2.mem p := by
    intro p hnw; rw [hs3_def]; dsimp only
    rw [hSp2, show e.cpu.reg 2#5 - 48#64 = addr (e.cpu.reg 2#5 - 48#64).toNat from by
      apply BitVec.eq_of_toNat_eq; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]]
    exact store64Mem_outside _ _ _ hFitS0 p hnw
  have hCode3 : ∀ i < 46, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := by
    intro i hi'; rw [hMem3_out]; exact hCode2 i hi'
    intro hw; apply (hadm.stackApart (e.base + BitVec.ofNat 64 i) (by
      unfold Within at hw; rw [hSpSub48] at hw; unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound48]; omega)).1
    unfold image Within; rw [hText]; have hsz : bytes0.size = 46 := rfl; have := hWin48.noWrap; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  -- Step 3: c.sdsp a2, 8(sp)
  have hWinS3 : RAMWindow (s3.reg 2#5 + 8#64) 8 := by rw [hSp3]; exact hStackSubWin (off := 8) (by decide)
  have hAlignS3 : (s3.reg 2#5 + 8#64).toNat % 8 = 0 := by
    rw [hSp3, bv64_sub48_add_off_toNat _ hSp48 8 (by decide)]; omega
  obtain ⟨m4, hs3, hB4, hA4⟩ :=
    step_sdsp1_12 m3 s3 e.base hi lo hB3 hA3 hWin48 hBase4 hImgRead48 hCode3 hPc3 hWinS3 hAlignS3
  obtain ⟨s4, hs4_opaque⟩ : ∃ s4, s4 = cpuStep s3 iSdsp1_12 := ⟨_, rfl⟩
  rw [← hs4_opaque] at hA4
  have hs4_def : s4 = { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 12#5) } := by rw [hs4_opaque]; rfl
  have hPc4 : s4.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs4_def]; simp only [cpuAdvance, hPc3]; exact pc_step e.base 6 2
  have hSp4 : s4.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs4_def]; dsimp only [cpuAdvance]; exact hSp3
  have hA0_4 : s4.reg 10#5 = addr a.state := by rw [hs4_def]; dsimp only [cpuAdvance]; exact hA0_3
  have hA1_4 : s4.reg 11#5 = addr a.config := by rw [hs4_def]; dsimp only [cpuAdvance]; exact hA1_3
  have hFitS8 : Fits (e.cpu.reg 2#5 - 48#64 + 8#64).toNat 8 := by
    unfold Fits; rw [bv64_sub48_add_off_toNat _ hSp48 8 (by decide)]; have := (e.cpu.reg 2#5).isLt; omega
  have hMem4_out : ∀ p, ¬Within (e.cpu.reg 2#5 - 48#64 + 8#64).toNat 8 p → s4.mem p = s3.mem p := by
    intro p hnw; rw [hs4_def]; dsimp only
    rw [hSp3, show e.cpu.reg 2#5 - 48#64 + 8#64 = addr (e.cpu.reg 2#5 - 48#64 + 8#64).toNat from by
      apply BitVec.eq_of_toNat_eq; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]]
    exact store64Mem_outside _ _ _ hFitS8 p hnw
  have hCode4 : ∀ i < 46, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := by
    intro i hi'; rw [hMem4_out]; exact hCode3 i hi'
    intro hw; apply (hadm.stackApart (e.base + BitVec.ofNat 64 i) (by
      unfold Within at hw; rw [bv64_sub48_add_off_toNat _ hSp48 8 (by decide)] at hw; unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound48]; omega)).1
    unfold image Within; rw [hText]; have hsz : bytes0.size = 46 := rfl; have := hWin48.noWrap; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  -- Step 4: c.addi4spn a2, sp, 16
  obtain ⟨m5, hs4, hB5, hA5⟩ :=
    step_addi4spn12 m4 s4 e.base hi lo hB4 hA4 hWin48 hBase4 hImgRead48 hCode4 hPc4
  obtain ⟨s5, hs5_opaque⟩ : ∃ s5, s5 = cpuStep s4 iAddi4spn12 := ⟨_, rfl⟩
  rw [← hs5_opaque] at hA5
  have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 12#5 (s4.reg 2#5 + 16#64) := by rw [hs5_opaque]; rfl
  have hPc5 : s5.pc = e.base + BitVec.ofNat 64 10 := by
    rw [hs5_def]; simp only [cpuPut_pc, cpuAdvance_pc, hPc4]; exact pc_step e.base 8 2
  have hSp5 : s5.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp4
  have hMem5 : s5.mem = s4.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem]
  have hA0_5 : s5.reg 10#5 = addr a.state := by
    rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_4
  have hA1_5 : s5.reg 11#5 = addr a.config := by
    rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_4
  have hA2_5 : s5.reg 12#5 = addr (e.cpu.reg 2#5 - 32#64).toNat := by
    rw [hs5_def, cpuPut_reg_eq _ (by decide), hSp4]
    apply BitVec.eq_of_toNat_eq
    have h32bv : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [addr, BitVec.toNat_ofNat, bv64_sub48_add_off_toNat _ hSp48 16 (by decide),
      BitVec.toNat_sub_of_le h32bv, show (32#64 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
    omega
  have hCode5 : ∀ i < 46, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => hMem5 ▸ hCode4 i hi'
  -- Step 5: auipc ra, hi
  obtain ⟨m6, hs5, hB6, hA6⟩ :=
    step_auipc m5 s5 e.base hi lo hB5 hA5 hWin48 hBase4 hImgRead48 hCode5 hPc5
  obtain ⟨s6, hs6_opaque⟩ : ∃ s6, s6 = cpuStep s5 (iAuipc hi) := ⟨_, rfl⟩
  rw [← hs6_opaque] at hA6
  have hs6_def : s6 = cpuPut (cpuAdvance s5 4) 1#5 (s5.pc + (hi +++ 0#12).signExtend 64) := by rw [hs6_opaque]; rfl
  have hPc6 : s6.pc = e.base + BitVec.ofNat 64 14 := by
    rw [hs6_def]; simp only [cpuPut_pc, cpuAdvance_pc, hPc5]; exact pc_step e.base 10 4
  have hSp6 : s6.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp5
  have hMem6 : s6.mem = s4.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hMem5]
  have hA0_6 : s6.reg 10#5 = addr a.state := by
    rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_5
  have hA1_6 : s6.reg 11#5 = addr a.config := by
    rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_5
  have hA2_6 : s6.reg 12#5 = addr (e.cpu.reg 2#5 - 32#64).toNat := by
    rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA2_5
  have hRa6 : s6.reg 1#5 = e.base + 10#64 + (hi.signExtend 64 <<< 12) := by
    rw [hs6_def, cpuPut_reg_eq _ (by decide), hPc5]
    have hsh := signExtend_auipc_shift hi
    rw [hsh]
  have hCode6 : ∀ i < 46, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => hMem6 ▸ hCode4 i hi'
  -- Step 6: jalr ra, lo(ra)
  have hCBase4 : cBase.toNat % 4 = 0 := hCPlaced.2.1
  have hTargetEq : s6.reg 1#5 + lo.signExtend 64 = cBase := by rw [hRa6, hTarget]
  have hTargetEven : (s6.reg 1#5 + lo.signExtend 64).toNat % 2 = 0 := by
    rw [hTargetEq]; omega
  obtain ⟨m7, hs6, hB7, hA7⟩ :=
    step_jalr m6 s6 e.base hi lo hB6 hA6 hWin48 hBase4 hImgRead48 hCode6 hPc6 hTargetEven
  obtain ⟨s7, hs7_opaque⟩ : ∃ s7, s7 = cpuStep s6 (iJalr lo) := ⟨_, rfl⟩
  rw [← hs7_opaque] at hA7
  have hs7_def : s7 = { cpuPut s6 1#5 (cpuAdvance s6 4).pc with
      pc := Sail.BitVec.update (s6.reg 1#5 + lo.signExtend 64) 0 0#1 } := by rw [hs7_opaque]; rfl
  have hPc7 : s7.pc = cBase := by
    rw [hs7_def]; dsimp only
    rw [sail_update_even _ hTargetEven, hTargetEq]
  have hRa7 : s7.reg 1#5 = e.base + 18#64 := by
    rw [hs7_def]
    change (cpuPut s6 1#5 (cpuAdvance s6 4).pc).reg 1#5 = e.base + 18#64
    rw [cpuPut_reg_eq _ (by decide), cpuAdvance_pc, hPc6]
    exact pc_step e.base 14 4
  have hSp7 : s7.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs7_def]
    change (cpuPut s6 1#5 (cpuAdvance s6 4).pc).reg 2#5 = e.cpu.reg 2#5 - 48#64
    rw [cpuPut_reg_ne _ (by decide) (by decide)]; exact hSp6
  have hMem7 : s7.mem = s4.mem := by
    rw [hs7_def]
    change (cpuPut s6 1#5 (cpuAdvance s6 4).pc).mem = s4.mem
    rw [cpuPut_mem, hMem6]
  have hA0_7 : s7.reg 10#5 = addr a.state := by
    rw [hs7_def]
    change (cpuPut s6 1#5 (cpuAdvance s6 4).pc).reg 10#5 = addr a.state
    rw [cpuPut_reg_ne _ (by decide) (by decide)]; exact hA0_6
  have hA1_7 : s7.reg 11#5 = addr a.config := by
    rw [hs7_def]
    change (cpuPut s6 1#5 (cpuAdvance s6 4).pc).reg 11#5 = addr a.config
    rw [cpuPut_reg_ne _ (by decide) (by decide)]; exact hA1_6
  have hA2_7 : s7.reg 12#5 = addr (e.cpu.reg 2#5 - 32#64).toNat := by
    rw [hs7_def]
    change (cpuPut s6 1#5 (cpuAdvance s6 4).pc).reg 12#5 = addr (e.cpu.reg 2#5 - 32#64).toNat
    rw [cpuPut_reg_ne _ (by decide) (by decide)]; exact hA2_6
  have hPres7 : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 48#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    by_cases hr2 : r = 2
    · subst hr2; simp [hSp7]
    · have hne := lp64d_preserved_ne hr
      have hne2 : BitVec.ofNat 5 r ≠ 2#5 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      simp only [hr2, ↓reduceIte]
      rw [hs7_def]
      change (cpuPut s6 1#5 (cpuAdvance s6 4).pc).reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [cpuPut_reg_ne _ hne.1 hne.2.1]
      rw [hs6_def, cpuPut_reg_ne _ hne.1 hne.2.1, cpuAdvance_reg,
          hs5_def, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.2, cpuAdvance_reg]
      change s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [hs4_def]; change s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [hs3_def]; change s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [hs2_def]; change s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [hs1_def, cpuPut_reg_ne _ hne.1 hne2, cpuAdvance_reg]
  have hMem7_outside : ∀ p, ¬stack e p → s7.mem p = m p := by
    intro p hnst
    have hn8 : ¬Within (e.cpu.reg 2#5 - 48#64 + 8#64).toNat 8 p := fun hw => hnst (by
      unfold Within at hw; rw [bv64_sub48_add_off_toNat _ hSp48 8 (by decide)] at hw; unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound48]; omega)
    have hn0 : ¬Within (e.cpu.reg 2#5 - 48#64).toNat 8 p := fun hw => hnst (by
      unfold Within at hw; rw [hSpSub48] at hw; unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound48]; omega)
    have hn32 : ¬Within (e.cpu.reg 2#5 - 48#64 + 32#64).toNat 8 p := fun hw => hnst (by
      unfold Within at hw; rw [bv64_sub48_add_off_toNat _ hSp48 32 (by decide)] at hw; unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound48]; omega)
    rw [hMem7, hMem4_out p hn8, hMem3_out p hn0, hMem2_out p hn32, hMem0 p]
  have hMem7_s0 : read64Mem s7.mem (e.cpu.reg 2#5 - 48#64) = addr a.config := by
    have hagree0 : ∀ j < 8, s7.mem ((e.cpu.reg 2#5 - 48#64) + BitVec.ofNat 64 j) = s3.mem ((e.cpu.reg 2#5 - 48#64) + BitVec.ofNat 64 j) := by
      intro j hj; rw [hMem7, hs4_def]; change store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 12#5) ((e.cpu.reg 2#5 - 48#64) + BitVec.ofNat 64 j) = _
      rw [hSp3, show e.cpu.reg 2#5 - 48#64 + 8#64 = addr (e.cpu.reg 2#5 - 48#64 + 8#64).toNat from by
        apply BitVec.eq_of_toNat_eq; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]]
      exact store64Mem_outside s3.mem _ _ hFitS8 _ (fun hw => by
        unfold Within at hw; rw [bv64_sub48_add_off_toNat _ hSp48 8 (by decide)] at hw
        have hnat : ((e.cpu.reg 2#5 - 48#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 48 + j := by
          rw [BitVec.toNat_add, hSpSub48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hnat] at hw; omega)
    rw [read64Mem_congr _ _ _ hagree0, hs3_def]; change read64Mem (store64Mem s2.mem (s2.reg 2#5) (s2.reg 11#5)) (e.cpu.reg 2#5 - 48#64) = _
    rw [hSp2, show e.cpu.reg 2#5 - 48#64 = addr (e.cpu.reg 2#5 - 48#64).toNat from by
      apply BitVec.eq_of_toNat_eq; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]]
    rw [hA1_2]; exact read64Mem_store64Mem s2.mem (e.cpu.reg 2#5 - 48#64).toNat (addr a.config) hFitS0
  have hMem7_s8 : read64Mem s7.mem ((e.cpu.reg 2#5 - 48#64) + 8#64) = addr a.out := by
    rw [hMem7, hs4_def]; change read64Mem (store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 12#5)) ((e.cpu.reg 2#5 - 48#64) + 8#64) = _
    rw [hSp3, show e.cpu.reg 2#5 - 48#64 + 8#64 = addr (e.cpu.reg 2#5 - 48#64 + 8#64).toNat from by
      apply BitVec.eq_of_toNat_eq; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]]
    rw [hA2_3]; exact read64Mem_store64Mem s3.mem (e.cpu.reg 2#5 - 48#64 + 8#64).toNat (addr a.out) hFitS8
  have hMem7_s32 : read64Mem s7.mem ((e.cpu.reg 2#5 - 48#64) + 32#64) = e.cpu.reg 1#5 := by
    have hagree32 : ∀ j < 8, s7.mem ((e.cpu.reg 2#5 - 48#64 + 32#64) + BitVec.ofNat 64 j) = s2.mem ((e.cpu.reg 2#5 - 48#64 + 32#64) + BitVec.ofNat 64 j) := by
      intro j hj
      have hn8 : ¬Within (e.cpu.reg 2#5 - 48#64 + 8#64).toNat 8 ((e.cpu.reg 2#5 - 48#64 + 32#64) + BitVec.ofNat 64 j) := by
        have h32 := bv64_sub48_add_off_toNat _ hSp48 32 (by decide)
        have h8 := bv64_sub48_add_off_toNat _ hSp48 8 (by decide)
        unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), h32, h8, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 48 + 32 + j < 2 ^ 64)]
        omega
      have hn0 : ¬Within (e.cpu.reg 2#5 - 48#64).toNat 8 ((e.cpu.reg 2#5 - 48#64 + 32#64) + BitVec.ofNat 64 j) := by
        unfold Within; rw [BitVec.toNat_add, bv64_sub48_add_off_toNat _ hSp48 32 (by decide),
          hSpSub48, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 48 + 32 + j < 2 ^ 64)]
        omega
      rw [hMem7, hMem4_out _ hn8, hMem3_out _ hn0]
    rw [read64Mem_congr _ _ _ hagree32, hs2_def]; change read64Mem (store64Mem s1.mem (s1.reg 2#5 + 32#64) (s1.reg 1#5)) ((e.cpu.reg 2#5 - 48#64) + 32#64) = _
    rw [hSp1, show e.cpu.reg 2#5 - 48#64 + 32#64 = addr (e.cpu.reg 2#5 - 48#64 + 32#64).toNat from by
      apply BitVec.eq_of_toNat_eq; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]]
    rw [hRa1]; exact read64Mem_store64Mem s1.mem (e.cpu.reg 2#5 - 48#64 + 32#64).toNat (e.cpu.reg 1#5) hFitS32
  -- Build callee Env at (m7, s7)
  let tmpOut : Nat := (e.cpu.reg 2#5 - 32#64).toNat
  let cArgs : GetValidatorChurnLimit.Args := toChurnArgs a tmpOut
  have hTmpOut_eq : tmpOut = (e.cpu.reg 2#5).toNat - 32 := by
    have h32bv : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    dsimp only [tmpOut]; rw [BitVec.toNat_sub_of_le h32bv]; rfl
  have hTmpOut_fit : Fits tmpOut 8 := by unfold Fits; rw [hTmpOut_eq]; omega
  have hTmpOut_stack : ∀ p, Within tmpOut 8 p → stack e p := by
    intro p hp; unfold Within at hp; rw [hTmpOut_eq] at hp; unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound48]; omega
  have hCPlaced7 : Lantern.RISCV64.lantern_get_validator_churn_limit.CodePlaced a.preset cBase s7.mem := by
    refine ⟨hCPlaced.1, hCPlaced.2.1, fun i hi' => ?_⟩
    rw [hMem7_outside _ (fun hst => (hCProps _ (by
      have hsz_le : Lantern.RISCV64.lantern_get_validator_churn_limit.presetTextBytes a.preset ≤
          Lantern.RISCV64.lantern_get_validator_churn_limit.fetchTextBytes a.preset := by cases a.preset <;> decide
      have hno := hCPlaced.1.noWrap
      unfold Fits at hno
      unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega)).2.1 hst), ← hMem0]
    exact hCPlaced.2.2 i hi'
  let eC : Env :=
    { sail := m7
      cpu := s7
      base := cBase
      textBytes := Lantern.RISCV64.lantern_get_validator_churn_limit.fetchTextBytes a.preset
      entryOffset := 0
      bound := 0
      calleeName := e.calleeName
      view := StateAgrees e.canRead m7 s7
      board := ScalarBoard m7 ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1
      placed := Lantern.RISCV64.lantern_get_validator_churn_limit.CodePlaced a.preset cBase s7.mem
      imageRead := ∀ q, Within cBase.toNat (Lantern.RISCV64.lantern_get_validator_churn_limit.fetchTextBytes a.preset) q → e.canRead q 1 = true
      canRead := e.canRead
      canWrite := e.canWrite
      execRun := cSailWalk e.canRead }
  have hCReadAgree : ∀ p, spec.readable m a p → s7.mem p = m p :=
    fun p hr => hMem7_outside p (fun hst => (hadm.stackApart p hst).2.1 hr)
  have hfit_st : Fits a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) := hEnt.2.1
  have hfit_part : Fits (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a))
      (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) :=
    hEnt.2.2.2.2.1
  have hfit_cfg : Fits a.config GetValidatorChurnLimit.configSize := hEnt.2.2.2.2.2.2.1
  have hC_po_eq : GetValidatorChurnLimit.validatorsPartOffset s7.mem cArgs =
      GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a) := by
    apply CalleeHelper.u64At_eq_of_agree; intro j hj; apply hCReadAgree
    left; exact within_state_field a hfit_st (GetValidatorChurnLimit.validatorsOffset a.preset) (by cases a.preset <;> decide) hj
  have hC_vc_eq : GetValidatorChurnLimit.validatorsCount s7.mem cArgs =
      GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := by
    apply CalleeHelper.u64At_eq_of_agree; intro j hj; apply hCReadAgree
    left; exact within_state_field a hfit_st (GetValidatorChurnLimit.validatorsCountOffset a.preset) (by cases a.preset <;> decide) hj
  have hC_quot_eq : GetValidatorChurnLimit.churnLimitQuotient s7.mem cArgs =
      GetValidatorChurnLimit.churnLimitQuotient m (toChurnArgs a) := by
    apply CalleeHelper.u64At_eq_of_agree; intro j hj; apply hCReadAgree
    right; right; exact within_config_field a hfit_cfg GetValidatorChurnLimit.churnLimitQuotientOffset (by decide) hj
  have hCEnt : GetValidatorChurnLimit.spec.entry s7.mem cArgs := by
    refine ⟨hEnt.1, hfit_st, ?_, ?_, ?_, hEnt.2.2.2.2.2.1, hfit_cfg, ?_, ?_, hTmpOut_fit, ?_, ?_, ?_⟩
    · rw [hC_po_eq]; exact hEnt.2.2.1
    · rw [hC_po_eq]; exact hEnt.2.2.2.1
    · rw [hC_po_eq, hC_vc_eq]; exact hfit_part
    · rw [hC_quot_eq]; exact hEnt.2.2.2.2.2.2.2.1
    · dsimp only [cArgs, toChurnArgs]; rw [hTmpOut_eq]; omega
    · have hpos : 0 < GetValidatorChurnLimit.beaconStateMinBytes a.preset := by cases a.preset <;> decide
      exact apart_of_not_both_within hTmpOut_fit hfit_st (by omega) hpos
        (fun p hp1 hp2 => (hadm.stackApart p (hTmpOut_stack p hp1)).2.1 (Or.inl hp2))
    · rw [hC_po_eq, hC_vc_eq]
      by_cases hcz : GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) = 0
      · rw [hcz, Nat.mul_zero]
        have htmp_al : tmpOut % 8 = 0 := by rw [hTmpOut_eq]; omega
        have hb_al : (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a)) % 8 = 0 := by
          have h1 : a.state % 8 = 0 := hEnt.1
          have h2 : GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a) % 8 = 0 := hEnt.2.2.1
          omega
        change Apart tmpOut 8 (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a)) 0
        exact apart_zero_of_mod8 htmp_al hb_al
      · have hhk : 0 < GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := by
          unfold GetValidatorChurnLimit.validatorMemBytes; omega
        exact apart_of_not_both_within hTmpOut_fit hfit_part (by omega) hhk
          (fun p hp1 hp2 => (hadm.stackApart p (hTmpOut_stack p hp1)).2.1 (Or.inr (Or.inl hp2)))
    · exact apart_of_not_both_within hTmpOut_fit hfit_cfg (by omega) (by decide)
        (fun p hp1 hp2 => (hadm.stackApart p (hTmpOut_stack p hp1)).2.1 (Or.inr (Or.inr hp2)))
  have hCAdm : Lantern.RISCV64.lantern_get_validator_churn_limit.machine.admissible eC s7.mem cArgs := by
    have hCImg : Lantern.RISCV64.lantern_get_validator_churn_limit.HasImage eC v := by
      unfold Lantern.RISCV64.lantern_get_validator_churn_limit.HasImage
      rw [hpre_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨⟨?_, ?_⟩, v, hv_mem, hpre_eq, hCImg⟩
    · refine ⟨v, hv_mem, hCImg⟩
    · refine ⟨⟨hB7, hRamAll⟩, hA7, hCPlaced7, fun q hq => (hCProps q hq).1, fun _ => rfl,
        by rw [hPc7, BitVec.add_zero],
        by simp [Lantern.RISCV64.lantern_get_validator_churn_limit.argsList, GetValidatorChurnLimit.argsList],
        ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi'
        simp [Lantern.RISCV64.lantern_get_validator_churn_limit.argsList, GetValidatorChurnLimit.argsList] at hi'
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact hA0_7
        · exact hA1_7
        · exact hA2_7
      · intro x hx
        simp [Lantern.RISCV64.lantern_get_validator_churn_limit.argsList, GetValidatorChurnLimit.argsList, cArgs, toChurnArgs] at hx
        rcases hx with rfl | rfl | rfl
        · unfold Fits at hfit_st
          have hpos_st : 0 < GetValidatorChurnLimit.beaconStateMinBytes a.preset := by cases a.preset <;> decide
          omega
        · unfold Fits GetValidatorChurnLimit.configSize at hfit_cfg; omega
        · unfold Fits at hTmpOut_fit; omega
      · rw [show (2 : Reg) = 2#5 from rfl, hSp7, hSpSub48]; omega
      · rw [show (2 : Reg) = 2#5 from rfl, hSp7, hSpSub48,
          show Lantern.RISCV64.lantern_get_validator_churn_limit.spec.stackBound Isa.riscv64 s7.mem cArgs = 0 from rfl]
        exact ⟨by omega, by omega⟩
      · rw [show (1 : Reg) = 1#5 from rfl, hRa7]
        have hno := hWin48.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 18 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : e.base.toNat + 18 < 2 ^ 64)]
        omega
      · intro p hp
        unfold stack at hp; dsimp only [eC] at hp; omega
      · intro p hw him
        dsimp only [cArgs, toChurnArgs] at hw
        exact (hCProps p him).2.1 (hTmpOut_stack p hw)
      · intro p hp
        unfold stack at hp; dsimp only [eC] at hp; omega
      · intro p hr
        exact hadm.readPerm p (by
          rcases hr with hr | hr | hr
          · exact Or.inl hr
          · right; left; rwa [hC_po_eq, hC_vc_eq] at hr
          · exact Or.inr (Or.inr hr))
      · intro p hw
        exact hadm.stackPerm p (hTmpOut_stack p hw)
  obtain ⟨fCM, fCCpu, evsC, hDualC, hAccC, hLenC, hCallsC, hSpC, hPcC, hPresC, hA0C, hMemC, hbF, hagF⟩ :=
    CalleeHelper.cEval_fn eC s7.mem cArgs hCEnt hCAdm
  obtain ⟨⟨fC_eq, runC, evsC_eq, hWalkC_eq, hProjC_eq⟩, hUniqueC⟩ :=
    Lantern.RISCV64.lantern_get_validator_churn_limit.equal eC s7.mem cArgs hCEnt hCAdm
  have hWalkC_eq' : cSailWalk e.canRead m7 s7 fC_eq.sail fC_eq.cpu evsC_eq := hWalkC_eq
  obtain ⟨_, hCpuC_eq, hEvsC_eq⟩ := cSailWalk_unique hDualC.1 hWalkC_eq'
  have hExpAgree : GetValidatorChurnLimit.expectedChurnLimit s7.mem cArgs = expectedChurnLimit m a := by
    have hagree' : ∀ p, spec.readable m a p → m p = s7.mem p := fun p hr => (hCReadAgree p hr).symm
    exact (Congruence.expectedChurnLimit_eq_of_agree hfit_st hfit_part hfit_cfg hagree').symm
  have hFullAccAgree : CalleeHelper.fullAccesses s7.mem cArgs =
      CalleeHelper.fullAccesses m (toChurnArgs a tmpOut) := by
    unfold CalleeHelper.fullAccesses CalleeHelper.preludeAccesses CalleeHelper.tailAccesses
    have hloop_eq : ∀ rem idx, CalleeHelper.loopAccesses s7.mem cArgs idx rem =
        CalleeHelper.loopAccesses m (toChurnArgs a tmpOut) idx rem := by
      intro rem; induction rem with
      | zero => intro idx; rfl
      | succ rem ih =>
        intro idx
        have hva : GetValidatorChurnLimit.validatorAddr s7.mem cArgs idx =
            GetValidatorChurnLimit.validatorAddr m (toChurnArgs a tmpOut) idx := by
          unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
          change cArgs.state + GetValidatorChurnLimit.validatorsPartOffset s7.mem cArgs + GetValidatorChurnLimit.validatorMemBytes * idx =
            (toChurnArgs a tmpOut).state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a tmpOut) + GetValidatorChurnLimit.validatorMemBytes * idx
          rw [hC_po_eq]; rfl
        simp only [CalleeHelper.loopAccesses, hva, ih (idx + 1)]
    rw [hC_vc_eq, hloop_eq]; dsimp only [cArgs, toChurnArgs]; rfl
  have hFullStepsAgree : CalleeHelper.fullSteps s7.mem cArgs =
      CalleeHelper.fullSteps m (toChurnArgs a tmpOut) := by
    unfold CalleeHelper.fullSteps
    have hact_eq : GetValidatorChurnLimit.activeCount s7.mem cArgs =
        GetValidatorChurnLimit.activeCount m (toChurnArgs a tmpOut) := by
      have hact_rem : ∀ rem idx acc, idx + rem ≤ GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) →
          GetValidatorChurnLimit.activeCountRem a.preset s7.mem a.state idx rem acc =
            GetValidatorChurnLimit.activeCountRem a.preset m a.state idx rem acc := by
        intro rem; induction rem with
        | zero => intro _ _ _; rfl
        | succ rem ih =>
          intro idx acc hle
          have hk : idx < GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := by omega
          have hva : GetValidatorChurnLimit.validatorAddrAt a.preset s7.mem a.state idx =
              GetValidatorChurnLimit.validatorAddrAt a.preset m a.state idx := by
            unfold GetValidatorChurnLimit.validatorAddrAt
            rw [show GetValidatorChurnLimit.validatorsPartOffsetAt a.preset s7.mem a.state =
                GetValidatorChurnLimit.validatorsPartOffset s7.mem cArgs from rfl, hC_po_eq]; rfl
          have hslot_eq : GetValidatorChurnLimit.currentEpochAt a.preset s7.mem a.state =
              GetValidatorChurnLimit.currentEpochAt a.preset m a.state := by
            have hs_eq : GetValidatorChurnLimit.stateSlotAt s7.mem a.state =
                GetValidatorChurnLimit.stateSlotAt m a.state := by
              apply CalleeHelper.u64At_eq_of_agree; intro j hj
              exact hCReadAgree _ (Or.inl (within_state_field a hfit_st GetValidatorChurnLimit.beaconStateSlotOffset (by cases a.preset <;> decide) hj))
            unfold GetValidatorChurnLimit.currentEpochAt; rw [hs_eq]
          have hae : GetValidatorChurnLimit.validatorActivationEpochAt a.preset s7.mem a.state idx =
              GetValidatorChurnLimit.validatorActivationEpochAt a.preset m a.state idx := by
            unfold GetValidatorChurnLimit.validatorActivationEpochAt; rw [hva]
            apply CalleeHelper.u64At_eq_of_agree; intro j hj; apply hCReadAgree; right; left
            exact CalleeHelper.within_validator_field m (toChurnArgs a) hfit_part hk GetValidatorChurnLimit.validatorActivationEpochOffset (by decide) j hj
          have hee : GetValidatorChurnLimit.validatorExitEpochAt a.preset s7.mem a.state idx =
              GetValidatorChurnLimit.validatorExitEpochAt a.preset m a.state idx := by
            unfold GetValidatorChurnLimit.validatorExitEpochAt; rw [hva]
            apply CalleeHelper.u64At_eq_of_agree; intro j hj; apply hCReadAgree; right; left
            exact CalleeHelper.within_validator_field m (toChurnArgs a) hfit_part hk GetValidatorChurnLimit.validatorExitEpochOffset (by decide) j hj
          unfold GetValidatorChurnLimit.activeCountRem GetValidatorChurnLimit.isActiveAt
          rw [hslot_eq, hae, hee]
          exact ih (idx + 1) _ (by omega)
      change GetValidatorChurnLimit.activeCountRem a.preset s7.mem a.state 0 (GetValidatorChurnLimit.validatorsCount s7.mem cArgs) 0 =
        GetValidatorChurnLimit.activeCountRem a.preset m a.state 0 (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a tmpOut)) 0
      rw [hC_vc_eq, show GetValidatorChurnLimit.validatorsCount m (toChurnArgs a tmpOut) =
          GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) from rfl]
      exact hact_rem (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) 0 0 (Nat.le_of_eq (Nat.zero_add _))
    have hmin_eq : GetValidatorChurnLimit.minPerEpochChurnLimit s7.mem cArgs =
        GetValidatorChurnLimit.minPerEpochChurnLimit m (toChurnArgs a tmpOut) := by
      apply CalleeHelper.u64At_eq_of_agree; intro j hj; apply hCReadAgree; right; right
      exact within_config_field a hfit_cfg GetValidatorChurnLimit.minPerEpochChurnLimitOffset (by decide) hj
    have hls_eq : ∀ rem idx, idx + rem ≤ GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) →
        CalleeHelper.loopSteps s7.mem cArgs idx rem =
          CalleeHelper.loopSteps m (toChurnArgs a tmpOut) idx rem := by
      intro rem; induction rem with
      | zero => intro _ _; rfl
      | succ rem ih =>
        intro idx hle
        have hk : idx < GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := by omega
        have hcur : GetValidatorChurnLimit.currentEpoch s7.mem cArgs =
            GetValidatorChurnLimit.currentEpoch m (toChurnArgs a tmpOut) := by
          have hs_eq : GetValidatorChurnLimit.stateSlotAt s7.mem a.state =
              GetValidatorChurnLimit.stateSlotAt m a.state := by
            apply CalleeHelper.u64At_eq_of_agree; intro j hj
            exact hCReadAgree _ (Or.inl (within_state_field a hfit_st GetValidatorChurnLimit.beaconStateSlotOffset (by cases a.preset <;> decide) hj))
          unfold GetValidatorChurnLimit.currentEpoch GetValidatorChurnLimit.currentEpochAt
          dsimp only [cArgs, toChurnArgs]; rw [hs_eq]
        have hva : GetValidatorChurnLimit.validatorAddr s7.mem cArgs idx =
            GetValidatorChurnLimit.validatorAddr m (toChurnArgs a tmpOut) idx := by
          unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
          change cArgs.state + GetValidatorChurnLimit.validatorsPartOffset s7.mem cArgs + GetValidatorChurnLimit.validatorMemBytes * idx =
            (toChurnArgs a tmpOut).state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a tmpOut) + GetValidatorChurnLimit.validatorMemBytes * idx
          rw [hC_po_eq]; rfl
        have hae : GetValidatorChurnLimit.validatorActivationEpoch s7.mem cArgs idx =
            GetValidatorChurnLimit.validatorActivationEpoch m (toChurnArgs a tmpOut) idx := by
          unfold GetValidatorChurnLimit.validatorActivationEpoch GetValidatorChurnLimit.validatorActivationEpochAt
          change u64At s7.mem (GetValidatorChurnLimit.validatorAddr s7.mem cArgs idx + GetValidatorChurnLimit.validatorActivationEpochOffset) =
            u64At m (GetValidatorChurnLimit.validatorAddr m (toChurnArgs a tmpOut) idx + GetValidatorChurnLimit.validatorActivationEpochOffset)
          rw [hva]
          apply CalleeHelper.u64At_eq_of_agree; intro j hj; apply hCReadAgree; right; left
          exact CalleeHelper.within_validator_field m (toChurnArgs a) hfit_part hk GetValidatorChurnLimit.validatorActivationEpochOffset (by decide) j hj
        have hee : GetValidatorChurnLimit.validatorExitEpoch s7.mem cArgs idx =
            GetValidatorChurnLimit.validatorExitEpoch m (toChurnArgs a tmpOut) idx := by
          unfold GetValidatorChurnLimit.validatorExitEpoch GetValidatorChurnLimit.validatorExitEpochAt
          change u64At s7.mem (GetValidatorChurnLimit.validatorAddr s7.mem cArgs idx + GetValidatorChurnLimit.validatorExitEpochOffset) =
            u64At m (GetValidatorChurnLimit.validatorAddr m (toChurnArgs a tmpOut) idx + GetValidatorChurnLimit.validatorExitEpochOffset)
          rw [hva]
          apply CalleeHelper.u64At_eq_of_agree; intro j hj; apply hCReadAgree; right; left
          exact CalleeHelper.within_validator_field m (toChurnArgs a) hfit_part hk GetValidatorChurnLimit.validatorExitEpochOffset (by decide) j hj
        unfold CalleeHelper.loopSteps
        rw [hcur, hae, hee, ih (idx + 1) (by omega)]
    rw [hC_vc_eq, hls_eq (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) 0 (Nat.le_of_eq (Nat.zero_add _)),
      hmin_eq, hact_eq, hC_quot_eq,
      show GetValidatorChurnLimit.validatorsCount m (toChurnArgs a tmpOut) =
        GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) from rfl,
      show GetValidatorChurnLimit.churnLimitQuotient m (toChurnArgs a tmpOut) =
        GetValidatorChurnLimit.churnLimitQuotient m (toChurnArgs a) from rfl]
  have hEvsPre_walk : ∀ fm fs evsRest, SailDWalk e.canRead 0 fCM fCCpu fm fs evsRest →
      SailDWalk e.canRead 0 e.sail e.cpu fm fs
        (([mkEvent e.cpu iAddi16spSub, mkEvent s1 iSdsp4_1, mkEvent s2 iSdsp0_11,
           mkEvent s3 iSdsp1_12, mkEvent s4 iAddi4spn12, mkEvent s5 (iAuipc hi),
           mkEvent s6 (iJalr lo)] ++ evsC) ++ evsRest) := by
    intro fm fs evsRest hrest
    rw [List.append_assoc]
    exact .step rfl rfl hs0 hs1_opaque hA1
      (.step rfl rfl hs1 hs2_opaque hA2
        (.step rfl rfl hs2 hs3_opaque hA3
          (.step rfl rfl hs3 hs4_opaque hA4
            (.step rfl rfl hs4 hs5_opaque hA5
              (.step rfl rfl hs5 hs6_opaque hA6
                (.call rfl hs6 hs7_opaque hA7 (hDualC.2 fm fs evsRest hrest)))))))
  have hfCCpu_mem_outside : ∀ p, ¬stack e p → fCCpu.mem p = m p := by
    intro p hnst
    rw [hMemC p]; dsimp only [cArgs, toChurnArgs]
    rw [store64Mem_outside _ _ _ hTmpOut_fit p (fun hw => hnst (hTmpOut_stack p hw)), hMem7_outside p hnst]
  have hfCCpu_pres : ∀ r ∈ lp64dPreservedRegs, fCCpu.reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 48#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hPresC r hr, hPres7 r hr]
  have hfCCpu_sp : fCCpu.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    simpa using hfCCpu_pres 2 (by simp [lp64dPreservedRegs])
  have hfCCpu_pres' : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fCCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne; simpa [hne] using hfCCpu_pres r hr
  have hfCCpu_s0 : read64Mem fCCpu.mem (e.cpu.reg 2#5 - 48#64) = addr a.config := by
    have hdisj : ∀ j < 8, fCCpu.mem ((e.cpu.reg 2#5 - 48#64) + BitVec.ofNat 64 j) = s7.mem ((e.cpu.reg 2#5 - 48#64) + BitVec.ofNat 64 j) := by
      intro j hj; rw [hMemC]
      refine store64Mem_outside _ _ _ hTmpOut_fit _ (fun hw => ?_)
      unfold Within at hw; rw [hTmpOut_eq] at hw
      have hnat : ((e.cpu.reg 2#5 - 48#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 48 + j := by
        rw [BitVec.toNat_add, hSpSub48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat] at hw; omega
    rw [read64Mem_congr _ _ _ hdisj, hMem7_s0]
  have hfCCpu_s8 : read64Mem fCCpu.mem ((e.cpu.reg 2#5 - 48#64) + 8#64) = addr a.out := by
    have hdisj : ∀ j < 8, fCCpu.mem ((e.cpu.reg 2#5 - 48#64 + 8#64) + BitVec.ofNat 64 j) = s7.mem ((e.cpu.reg 2#5 - 48#64 + 8#64) + BitVec.ofNat 64 j) := by
      intro j hj; rw [hMemC]
      refine store64Mem_outside _ _ _ hTmpOut_fit _ (fun hw => ?_)
      unfold Within at hw; rw [hTmpOut_eq] at hw
      have hnat : ((e.cpu.reg 2#5 - 48#64 + 8#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 48 + 8 + j := by
        rw [BitVec.toNat_add, bv64_sub48_add_off_toNat _ hSp48 8 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat] at hw; omega
    rw [read64Mem_congr _ _ _ hdisj, hMem7_s8]
  have hfCCpu_s32 : read64Mem fCCpu.mem ((e.cpu.reg 2#5 - 48#64) + 32#64) = e.cpu.reg 1#5 := by
    have hdisj : ∀ j < 8, fCCpu.mem ((e.cpu.reg 2#5 - 48#64 + 32#64) + BitVec.ofNat 64 j) = s7.mem ((e.cpu.reg 2#5 - 48#64 + 32#64) + BitVec.ofNat 64 j) := by
      intro j hj; rw [hMemC]
      refine store64Mem_outside _ _ _ hTmpOut_fit _ (fun hw => ?_)
      unfold Within at hw; rw [hTmpOut_eq] at hw
      have hnat : ((e.cpu.reg 2#5 - 48#64 + 32#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 48 + 32 + j := by
        rw [BitVec.toNat_add, bv64_sub48_add_off_toNat _ hSp48 32 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat] at hw; omega
    rw [read64Mem_congr _ _ _ hdisj, hMem7_s32]
  have hfCCpu_s16 : read64Mem fCCpu.mem ((e.cpu.reg 2#5 - 48#64) + 16#64) = BitVec.ofNat 64 (expectedChurnLimit m a) := by
    have haddr16 : (e.cpu.reg 2#5 - 48#64) + 16#64 = addr tmpOut := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_sub48_add_off_toNat _ hSp48 16 (by decide), hTmpOut_eq, addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hagree16 : ∀ j < 8, fCCpu.mem (addr tmpOut + BitVec.ofNat 64 j) =
        store64Mem s7.mem (addr tmpOut) (BitVec.ofNat 64 (expectedChurnLimit m a)) (addr tmpOut + BitVec.ofNat 64 j) := by
      intro j hj; rw [hMemC, hExpAgree]; rfl
    rw [haddr16, read64Mem_congr _ _ _ hagree16, read64Mem_store64Mem _ _ _ hTmpOut_fit]
  refine ⟨cBase, hi, lo, fCM, fCCpu,
    [mkEvent e.cpu iAddi16spSub, mkEvent s1 iSdsp4_1, mkEvent s2 iSdsp0_11,
     mkEvent s3 iSdsp1_12, mkEvent s4 iAddi4spn12, mkEvent s5 (iAuipc hi),
     mkEvent s6 (iJalr lo)] ++ evsC,
    hImg', hCalleeName, hTarget, hWin48, hBase4, hImgRead48, hCode46,
    hSpRAM.1, hSpRAM.2, hSpAlign, hBound48, hEvsPre_walk, ?_, ?_, ?_, ?_,
    hbF, hagF, by rw [hPcC, hRa7], hfCCpu_sp, hfCCpu_pres', hfCCpu_mem_outside,
    hfCCpu_s0, hfCCpu_s8, hfCCpu_s32, hfCCpu_s16⟩
  · simp only [List.flatMap_cons, mkEvent, dataAccessesAt,
      hSp1, hSp2, hSp3, hAccC, hFullAccAgree, List.nil_append, List.cons_append]
    rfl
  · dsimp only [tmpOut] at hFullStepsAgree
    simp only [List.length_append, List.length_cons, List.length_nil, hLenC, hFullStepsAgree]
  · dsimp only [Contract.calls]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, mkEvent, targetAt, iJalr]
    rw [show Sail.BitVec.update (s6.reg 1#5 + lo.signExtend 64) 0 0#1 = cBase from by
      rw [sail_update_even _ hTargetEven, hTargetEq]]
    have hc_nil : evsC.filterMap (fun ev => ev.target.map e.calleeName) = [] := hCallsC
    simp [hCalleeName, hc_nil]
  · intro ev hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hevC
    · simp [mkEvent]
    · simp [mkEvent, hSp1]; exact bv64_sub_sub48_le _
    · simp [mkEvent, hSp2]; exact bv64_sub_sub48_le _
    · simp [mkEvent, hSp3]; exact bv64_sub_sub48_le _
    · simp [mkEvent, hSp4]; exact bv64_sub_sub48_le _
    · simp [mkEvent, hSp5]; exact bv64_sub_sub48_le _
    · simp [mkEvent, hSp6]; exact bv64_sub_sub48_le _
    · have := hSpC ev hevC; rw [this, hSp7]; exact bv64_sub_sub48_le _


private theorem eval_caller_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hi : BitVec 20) (lo : BitVec 12)
    (hText : e.textBytes = 46)
    (hWin48 : RAMWindow e.base 48) (hBase4 : e.base.toNat % 4 = 0)
    (hImgRead48 : ∀ p, Within e.base.toNat 48 p → e.canRead p 1 = true)
    (hOrigCode : ∀ i < 46, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hSpLo : 0x80000000 + 48 ≤ (e.cpu.reg 2#5).toNat) (hSpHi : (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0) (hBound48 : e.bound = 48)
    (hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (mT : SailMachine) (sT : CPU) (hBT : ScalarBoard mT) (hAT : StateAgrees e.canRead mT sT)
    (hPcT : sT.pc = e.base + BitVec.ofNat 64 32)
    (hSpT : sT.reg 2#5 = e.cpu.reg 2#5 - 48#64)
    (hPresT : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hT0T : sT.reg 5#5 = BitVec.ofNat 64 (expectedActivationChurnLimit m a))
    (hMemOutT : ∀ p, ¬stack e p → sT.mem p = m p)
    (hS8T : read64Mem sT.mem ((e.cpu.reg 2#5 - 48#64) + 8#64) = addr a.out)
    (hS32T : read64Mem sT.mem ((e.cpu.reg 2#5 - 48#64) + 32#64) = e.cpu.reg 1#5) :
    ∃ mf sf evsT, SailDWalk e.canRead 0 mT sT mf sf evsT ∧
      evsT.flatMap Event.accesses =
        [⟨false, (e.cpu.reg 2#5 - 48#64) + 8#64, 8⟩,
         ⟨true, addr a.out, 8⟩,
         ⟨false, (e.cpu.reg 2#5 - 48#64) + 32#64, 8⟩] ∧
      evsT.length = 6 ∧
      Contract.calls e evsT = [] ∧
      (∀ ev ∈ evsT, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sf.reg 10#5 = BitVec.ofNat 64 Status.OK ∧
      (∀ p, sf.mem p = store64Mem sT.mem (addr a.out) (BitVec.ofNat 64 (expectedActivationChurnLimit m a)) p) := by
  have hMem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hSp48 : 48 ≤ (e.cpu.reg 2#5).toNat := by omega
  have hSpSub48 : (e.cpu.reg 2#5 - 48#64).toNat = (e.cpu.reg 2#5).toNat - 48 := by
    have h48bv : (48#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [BitVec.toNat_sub_of_le h48bv, show (48#64 : BitVec 64).toNat = 48 from rfl]
  have hStackSubWin : ∀ {off : Nat}, off + 8 ≤ 48 → RAMWindow (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) 8 := by
    intro off hoff
    have hlo : 0x80000000 ≤ (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off).toNat := by
      rw [bv64_sub48_add_off_toNat _ hSp48 off (by omega)]; omega
    have hhi : (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off).toNat + 8 ≤ 0x100000000 := by
      rw [bv64_sub48_add_off_toNat _ hSp48 off (by omega)]; omega
    exact ⟨hlo, hhi⟩
  have hStackSubSpan : ∀ {off : Nat}, off + 8 ≤ 48 → canReadSpan e.canRead (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff
    apply canReadSpan_of; intro j hj
    apply (hadm.stackPerm _ _).1
    unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound48]
    have hnat : ((e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).toNat =
        (e.cpu.reg 2#5).toNat - 48 + off + j := by
      rw [BitVec.toNat_add, bv64_sub48_add_off_toNat _ hSp48 off (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 48 + off + j < 2 ^ 64)]
    rw [hnat]; omega
  have hCodeT : ∀ i < 46, sT.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := by
    intro i hi'
    have hnst : ¬stack e (e.base + BitVec.ofNat 64 i) := by
      intro hst
      apply (hadm.stackApart _ hst).1
      unfold image Within; rw [hText]
      have hno := hWin48.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hMemOutT _ hnst, ← hMem0 _]
    exact hOrigCode i hi'
  -- +0x20 (32): c.ldsp t1, 8(sp)
  have hWin8 : RAMWindow (sT.reg 2#5 + 8#64) 8 := by rw [hSpT]; exact hStackSubWin (off := 8) (by decide)
  have hAlign8 : (sT.reg 2#5 + 8#64).toNat % 8 = 0 := by
    rw [hSpT, bv64_sub48_add_off_toNat _ hSp48 8 (by decide)]; omega
  have hSpan8 : canReadSpan e.canRead (sT.reg 2#5 + 8#64) 8 = true := by
    rw [hSpT]; exact hStackSubSpan (off := 8) (by decide)
  obtain ⟨mU1, hsU0, hBU1, hAU1⟩ :=
    step_ldsp1_6 mT sT e.base hi lo hBT hAT hWin48 hBase4 hImgRead48 hCodeT hPcT hWin8 hAlign8 hSpan8
  let sU1 := cpuStep sT iLdsp1_6
  have hsU1_def : sU1 = cpuPut (cpuAdvance sT 2) 6#5 (read64Mem sT.mem (sT.reg 2#5 + 8#64)) := rfl
  have hPcU1 : sU1.pc = e.base + BitVec.ofNat 64 34 := by
    rw [hsU1_def, cpuPut_pc, cpuAdvance_pc, hPcT]; exact pc_step e.base 32 2
  have hSpU1 : sU1.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hsU1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSpT
  have hT0U1 : sU1.reg 5#5 = BitVec.ofNat 64 (expectedActivationChurnLimit m a) := by
    rw [hsU1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hT0T
  have hT1U1 : sU1.reg 6#5 = addr a.out := by
    rw [hsU1_def, cpuPut_reg_eq _ (by decide), hSpT]; exact hS8T
  have hMemU1 : sU1.mem = sT.mem := by rw [hsU1_def, cpuPut_mem, cpuAdvance_mem]
  have hPresU1 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sU1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    have hne := lp64d_preserved_ne hr
    rw [hsU1_def, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]
    exact hPresT r hr hne2
  have hCodeU1 : ∀ i < 46, sU1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => hMemU1 ▸ hCodeT i hi'
  -- +0x22 (34): sd t0, 0(t1)
  have hOutFit : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.2.1
  have hOutAlign : a.out % 8 = 0 := hEnt.2.2.2.2.2.2.2.2.1
  have hOutWin : RAMWindow (sU1.reg 6#5) 8 := by
    rw [hT1U1]
    unfold Fits at hOutFit
    have ha0 : (addr a.out).toNat = a.out := by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ha7 : (addr (a.out + 7)).toNat = a.out + 7 := by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hw0 := hRamAll (addr a.out) (hadm.writePerm (addr a.out) (by change Within a.out 8 (addr a.out); unfold Within; rw [ha0]; omega)).1
    have hw7 := hRamAll (addr (a.out + 7)) (hadm.writePerm (addr (a.out + 7)) (by change Within a.out 8 (addr (a.out + 7)); unfold Within; rw [ha7]; omega)).1
    unfold RAMWindow at hw0 hw7 ⊢; rw [ha0] at hw0 ⊢; rw [ha7] at hw7
    omega
  have hOutAlign6 : (sU1.reg 6#5).toNat % 8 = 0 := by
    rw [hT1U1, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out) (b := 2 ^ 64) (by unfold Fits at hOutFit; omega)]
    exact hOutAlign
  obtain ⟨mU2, hsU1, hBU2, hAU2⟩ :=
    step_sd5_6 mU1 sU1 e.base hi lo hBU1 hAU1 hWin48 hBase4 hImgRead48 hCodeU1 hPcU1 hOutWin hOutAlign6
  let sU2 := cpuStep sU1 iSd5_6
  have hsU2_def : sU2 = { cpuAdvance sU1 4 with mem := store64Mem sU1.mem (sU1.reg 6#5) (sU1.reg 5#5) } := rfl
  have hPcU2 : sU2.pc = e.base + BitVec.ofNat 64 38 := by
    rw [hsU2_def]; simp only [cpuAdvance, hPcU1]; exact pc_step e.base 34 4
  have hSpU2 : sU2.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hsU2_def]; exact hSpU1
  have hMemU2 : ∀ p, sU2.mem p = store64Mem sT.mem (addr a.out) (BitVec.ofNat 64 (expectedActivationChurnLimit m a)) p := by
    intro p; rw [hsU2_def]; dsimp only; rw [hMemU1, hT1U1, hT0U1]
  have hPresU2 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sU2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun r hr hne2 => by rw [hsU2_def]; exact hPresU1 r hr hne2
  have hCodeU2 : ∀ i < 46, sU2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := by
    intro i hi'; rw [hMemU2]
    rw [store64Mem_outside _ _ _ hOutFit _ (fun hw => by
      apply hadm.dataApart _ hw
      unfold image Within; rw [hText]; have := hWin48.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
    exact hCodeT i hi'
  -- +0x26 (38): c.li a0, 0
  obtain ⟨mU3, hsU2, hBU3, hAU3⟩ :=
    step_cli10_0 mU2 sU2 e.base hi lo hBU2 hAU2 hWin48 hBase4 hImgRead48 hCodeU2 hPcU2
  let sU3 := cpuStep sU2 iCli10_0
  have hsU3_def : sU3 = cpuPut (cpuAdvance sU2 2) 10#5 ((0#6 : BitVec 6).signExtend 64) := rfl
  have hPcU3 : sU3.pc = e.base + BitVec.ofNat 64 40 := by
    rw [hsU3_def, cpuPut_pc, cpuAdvance_pc, hPcU2]; exact pc_step e.base 38 2
  have hSpU3 : sU3.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hsU3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSpU2
  have hA0U3 : sU3.reg 10#5 = BitVec.ofNat 64 Status.OK := by
    rw [hsU3_def, cpuPut_reg_eq _ (by decide)]; rfl
  have hMemU3 : sU3.mem = sU2.mem := by rw [hsU3_def, cpuPut_mem, cpuAdvance_mem]
  have hPresU3 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sU3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    have hne := lp64d_preserved_ne hr
    rw [hsU3_def, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.1, cpuAdvance_reg]
    exact hPresU2 r hr hne2
  have hCodeU3 : ∀ i < 46, sU3.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => hMemU3 ▸ hCodeU2 i hi'
  -- +0x28 (40): c.ldsp ra, 32(sp)
  have hWin32 : RAMWindow (sU3.reg 2#5 + 32#64) 8 := by rw [hSpU3]; exact hStackSubWin (off := 32) (by decide)
  have hAlign32 : (sU3.reg 2#5 + 32#64).toNat % 8 = 0 := by
    rw [hSpU3, bv64_sub48_add_off_toNat _ hSp48 32 (by decide)]; omega
  have hSpan32 : canReadSpan e.canRead (sU3.reg 2#5 + 32#64) 8 = true := by
    rw [hSpU3]; exact hStackSubSpan (off := 32) (by decide)
  obtain ⟨mU4, hsU3, hBU4, hAU4⟩ :=
    step_ldsp4_1 mU3 sU3 e.base hi lo hBU3 hAU3 hWin48 hBase4 hImgRead48 hCodeU3 hPcU3 hWin32 hAlign32 hSpan32
  let sU4 := cpuStep sU3 iLdsp4_1
  have hsU4_def : sU4 = cpuPut (cpuAdvance sU3 2) 1#5 (read64Mem sU3.mem (sU3.reg 2#5 + 32#64)) := rfl
  have hPcU4 : sU4.pc = e.base + BitVec.ofNat 64 42 := by
    rw [hsU4_def, cpuPut_pc, cpuAdvance_pc, hPcU3]; exact pc_step e.base 40 2
  have hSpU4 : sU4.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hsU4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSpU3
  have hA0U4 : sU4.reg 10#5 = BitVec.ofNat 64 Status.OK := by
    rw [hsU4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0U3
  have hRaU4 : sU4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hsU4_def, cpuPut_reg_eq _ (by decide), hSpU3, hMemU3]
    have hdisj : ∀ j < 8, sU2.mem ((e.cpu.reg 2#5 - 48#64 + 32#64) + BitVec.ofNat 64 j) =
        sT.mem ((e.cpu.reg 2#5 - 48#64 + 32#64) + BitVec.ofNat 64 j) := by
      intro j hj; rw [hMemU2]
      refine store64Mem_outside _ _ _ hOutFit _ (fun hw => ?_)
      apply (hadm.stackApart _ (by
        unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound48]
        have hnat : ((e.cpu.reg 2#5 - 48#64 + 32#64) + BitVec.ofNat 64 j).toNat =
            (e.cpu.reg 2#5).toNat - 48 + 32 + j := by
          rw [BitVec.toNat_add, bv64_sub48_add_off_toNat _ hSp48 32 (by decide), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hnat]; omega)).2.2 hw
    rw [read64Mem_congr _ _ _ hdisj, hS32T]
  have hMemU4 : sU4.mem = sU2.mem := by rw [hsU4_def, cpuPut_mem, cpuAdvance_mem, hMemU3]
  have hPresU4 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sU4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    have hne := lp64d_preserved_ne hr
    rw [hsU4_def, cpuPut_reg_ne _ hne.1 hne.2.1, cpuAdvance_reg]
    exact hPresU3 r hr hne2
  have hCodeU4 : ∀ i < 46, sU4.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => hMemU4 ▸ hCodeU2 i hi'
  -- +0x2a (42): c.addi16sp sp, 48
  obtain ⟨mU5, hsU4, hBU5, hAU5⟩ :=
    step_addi16sp_add mU4 sU4 e.base hi lo hBU4 hAU4 hWin48 hBase4 hImgRead48 hCodeU4 hPcU4
  let sU5 := cpuStep sU4 iAddi16spAdd
  have hsU5_def : sU5 = cpuPut (cpuAdvance sU4 2) 2#5 (sU4.reg 2#5 + (((3#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) := rfl
  have hPcU5 : sU5.pc = e.base + BitVec.ofNat 64 44 := by
    rw [hsU5_def, cpuPut_pc, cpuAdvance_pc, hPcU4]; exact pc_step e.base 42 2
  have hSpU5 : sU5.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hsU5_def, cpuPut_reg_eq _ (by decide), hSpU4]
    have h48 : (((3#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64) = 48#64 := by decide
    rw [h48]; bv_omega
  have hA0U5 : sU5.reg 10#5 = BitVec.ofNat 64 Status.OK := by
    rw [hsU5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0U4
  have hRaU5 : sU5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hsU5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRaU4
  have hMemU5 : sU5.mem = sU2.mem := by rw [hsU5_def, cpuPut_mem, cpuAdvance_mem, hMemU4]
  have hPresU5 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sU5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    have hne := lp64d_preserved_ne hr
    have hne2' : BitVec.ofNat 5 r ≠ 2#5 := by
      intro h; have := congrArg BitVec.toNat h; simp at this
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    rw [hsU5_def, cpuPut_reg_ne _ hne.1 hne2', cpuAdvance_reg]
    exact hPresU4 r hr hne2
  have hCodeU5 : ∀ i < 46, sU5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => hMemU5 ▸ hCodeU2 i hi'
  -- +0x2c (44): c.jr ra
  have hRaU5_2 : (sU5.reg 1#5).toNat % 2 = 0 := by rw [hRaU5]; exact hadm.raEven
  obtain ⟨mU6, hsU5, hBU6, hAU6⟩ :=
    step_jr_ra mU5 sU5 e.base hi lo hBU5 hAU5 hWin48 hBase4 hImgRead48 hCodeU5 hPcU5 hRaU5_2
  let sU6 := cpuStep sU5 iJrRa
  have hsU6_def : sU6 = { sU5 with pc := sU5.reg 1#5 &&& ~~~(1 : Addr) } := rfl
  have hPcU6 : sU6.pc = e.cpu.reg 1#5 := by
    rw [hsU6_def]; dsimp only; rw [hRaU5, mask1_eq_of_even (e.cpu.reg 1#5) hadm.raEven]
  have hPresU6 : ∀ r ∈ lp64dPreservedRegs, sU6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    by_cases hr2 : r = 2
    · subst hr2; rw [hsU6_def]; exact hSpU5
    · rw [hsU6_def]; exact hPresU5 r hr hr2
  have hA0U6 : sU6.reg 10#5 = BitVec.ofNat 64 Status.OK := by rw [hsU6_def]; exact hA0U5
  have hMemU6 : ∀ p, sU6.mem p = store64Mem sT.mem (addr a.out) (BitVec.ofNat 64 (expectedActivationChurnLimit m a)) p :=
    fun p => by rw [hsU6_def]; exact hMemU2 p
  have hWalkT : SailDWalk e.canRead 0 mT sT mU6 sU6
      [mkEvent sT iLdsp1_6, mkEvent sU1 iSd5_6, mkEvent sU2 iCli10_0,
       mkEvent sU3 iLdsp4_1, mkEvent sU4 iAddi16spAdd, mkEvent sU5 iJrRa] :=
    .step rfl rfl hsU0 rfl hAU1
      (.step rfl rfl hsU1 rfl hAU2
        (.step rfl rfl hsU2 rfl hAU3
          (.step rfl rfl hsU3 rfl hAU4
            (.step rfl rfl hsU4 rfl hAU5
              (.done rfl hsU5 rfl hAU6)))))
  refine ⟨mU6, sU6, _, hWalkT, ?_, rfl, ?_, ?_, hPcU6, hPresU6, hA0U6, hMemU6⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, mkEvent, dataAccessesAt, hSpT, hT1U1, hSpU3, List.nil_append, List.cons_append]
  · simp [Contract.calls, mkEvent, targetAt]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [mkEvent, hSpT]; exact bv64_sub_sub48_le _
    · simp [mkEvent, hSpU1]; exact bv64_sub_sub48_le _
    · simp [mkEvent, hSpU2]; exact bv64_sub_sub48_le _
    · simp [mkEvent, hSpU3]; exact bv64_sub_sub48_le _
    · simp [mkEvent, hSpU4]; exact bv64_sub_sub48_le _
    · simp [mkEvent, hSpU5]

def fullReads (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  CalleeHelper.preludeAccesses (toChurnArgs a) ++
  CalleeHelper.loopAccesses m (toChurnArgs a) 0 (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) ++
  [⟨false, addr (a.config + GetValidatorChurnLimit.churnLimitQuotientOffset), 8⟩,
   ⟨false, addr (a.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset), 8⟩,
   ⟨false, addr a.config + 168#64, 8⟩]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hAdm : machine.admissible e m a) :
    ∃ mf sf evs, SailDWalk e.canRead 0 e.sail e.cpu mf sf evs ∧
      dataBytes e false evs = ((fullReads m a).flatMap DataAccess.addresses).filter (fun p => !decide (image e p)) ∧
      dataBytes e true evs = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) ∧
      evs.length = 7 + CalleeHelper.fullSteps m (toChurnArgs a) +
        (if expectedChurnLimit m a ≤ maxPerEpochActivationChurnLimit m a then 10 else 11) ∧
      Contract.calls e evs = ["lantern_get_validator_churn_limit"] ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sf.reg 10#5 = BitVec.ofNat 64 Status.OK ∧
      (∀ p, ¬writable m a p → ¬stack e p → sf.mem p = m p) ∧
      u64At (fun p => sf.mem p) a.out = expectedActivationChurnLimit m a := by
  have hadm := hAdm.1.2
  have hMem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  obtain ⟨cBase, hi, lo, fCM, fCCpu, evsPre, hImg, hCalleeName, hTarget, hWin48, hBase4, hImgRead48, hCode46,
      hSpLo, hSpHi, hSpAlign, hBound48, hPreWalk, hPreAcc, hPreLen, hPreCalls, hPreSp,
      hbF, hagF, hPcF, hSpF, hPresF, hMemOutF, hS0F, hS8F, hS32F, hS16F⟩ :=
    caller_pre e m a hEnt hAdm
  have hText : e.textBytes = 46 := hImg.1
  have hBoard0 : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 := hImg.2.2.1 ▸ hadm.board
  have hRamAll := hBoard0.2
  have hSp48 : 48 ≤ (e.cpu.reg 2#5).toNat := by omega
  have hSpSub48 : (e.cpu.reg 2#5 - 48#64).toNat = (e.cpu.reg 2#5).toNat - 48 := by
    have h48bv : (48#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [BitVec.toNat_sub_of_le h48bv, show (48#64 : BitVec 64).toNat = 48 from rfl]
  have hStackSubWin : ∀ {off : Nat}, off + 8 ≤ 48 → RAMWindow (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) 8 := by
    intro off hoff
    have hlo : 0x80000000 ≤ (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off).toNat := by
      rw [bv64_sub48_add_off_toNat _ hSp48 off (by omega)]; omega
    have hhi : (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off).toNat + 8 ≤ 0x100000000 := by
      rw [bv64_sub48_add_off_toNat _ hSp48 off (by omega)]; omega
    exact ⟨hlo, hhi⟩
  have hStackSubSpan : ∀ {off : Nat}, off + 8 ≤ 48 → canReadSpan e.canRead (e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff
    apply canReadSpan_of; intro j hj
    apply (hadm.stackPerm _ _).1
    unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound48]
    have hnat : ((e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).toNat =
        (e.cpu.reg 2#5).toNat - 48 + off + j := by
      rw [BitVec.toNat_add, bv64_sub48_add_off_toNat _ hSp48 off (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 48 + off + j < 2 ^ 64)]
    rw [hnat]; omega
  have hCodeF : ∀ i < 46, fCCpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := by
    intro i hi'
    have hnst : ¬stack e (e.base + BitVec.ofNat 64 i) := by
      intro hst; apply (hadm.stackApart _ hst).1
      unfold image Within; rw [hText]; have := hWin48.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hMemOutF _ hnst, ← hMem0 _]; exact hCode46 i hi'
  -- +0x12 (18): c.ldsp a1, 0(sp)
  have hWin0 : RAMWindow (fCCpu.reg 2#5) 8 := by rw [hSpF]; simpa using hStackSubWin (off := 0) (by decide)
  have hAlign0 : (fCCpu.reg 2#5).toNat % 8 = 0 := by rw [hSpF, hSpSub48]; omega
  have hSpan0 : canReadSpan e.canRead (fCCpu.reg 2#5) 8 = true := by rw [hSpF]; simpa using hStackSubSpan (off := 0) (by decide)
  obtain ⟨m8, hs7, hB8, hA8⟩ :=
    step_ldsp0_11 fCM fCCpu e.base hi lo hbF hagF hWin48 hBase4 hImgRead48 hCodeF hPcF hWin0 hAlign0 hSpan0
  let s8 := cpuStep fCCpu iLdsp0_11
  have hs8_def : s8 = cpuPut (cpuAdvance fCCpu 2) 11#5 (read64Mem fCCpu.mem (fCCpu.reg 2#5)) := rfl
  have hPc8 : s8.pc = e.base + BitVec.ofNat 64 20 := by
    rw [hs8_def, cpuPut_pc, cpuAdvance_pc, hPcF]; exact pc_step e.base 18 2
  have hSp8 : s8.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSpF
  have hA1_8 : s8.reg 11#5 = addr a.config := by
    rw [hs8_def, cpuPut_reg_eq _ (by decide), hSpF]; exact hS0F
  have hMem8 : s8.mem = fCCpu.mem := by rw [hs8_def, cpuPut_mem, cpuAdvance_mem]
  have hPres8 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    have hne := lp64d_preserved_ne hr
    rw [hs8_def, cpuPut_reg_ne _ hne.1 hne.2.2.2.2.2.1, cpuAdvance_reg]
    exact hPresF r hr hne2
  have hCode8 : ∀ i < 46, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => hMem8 ▸ hCodeF i hi'
  -- +0x14 (20): c.ldsp t0, 16(sp)
  have hWin16 : RAMWindow (s8.reg 2#5 + 16#64) 8 := by rw [hSp8]; exact hStackSubWin (off := 16) (by decide)
  have hAlign16 : (s8.reg 2#5 + 16#64).toNat % 8 = 0 := by
    rw [hSp8, bv64_sub48_add_off_toNat _ hSp48 16 (by decide)]; omega
  have hSpan16 : canReadSpan e.canRead (s8.reg 2#5 + 16#64) 8 = true := by
    rw [hSp8]; exact hStackSubSpan (off := 16) (by decide)
  obtain ⟨m9, hs8, hB9, hA9⟩ :=
    step_ldsp2_5 m8 s8 e.base hi lo hB8 hA8 hWin48 hBase4 hImgRead48 hCode8 hPc8 hWin16 hAlign16 hSpan16
  let s9 := cpuStep s8 iLdsp2_5
  have hs9_def : s9 = cpuPut (cpuAdvance s8 2) 5#5 (read64Mem s8.mem (s8.reg 2#5 + 16#64)) := rfl
  have hPc9 : s9.pc = e.base + BitVec.ofNat 64 22 := by
    rw [hs9_def, cpuPut_pc, cpuAdvance_pc, hPc8]; exact pc_step e.base 20 2
  have hSp9 : s9.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp8
  have hA1_9 : s9.reg 11#5 = addr a.config := by
    rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_8
  have hT0_9 : s9.reg 5#5 = BitVec.ofNat 64 (expectedChurnLimit m a) := by
    rw [hs9_def, cpuPut_reg_eq _ (by decide), hSp8, hMem8]; exact hS16F
  have hMem9 : s9.mem = fCCpu.mem := by rw [hs9_def, cpuPut_mem, cpuAdvance_mem, hMem8]
  have hPres9 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    have hne := lp64d_preserved_ne hr
    rw [hs9_def, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]
    exact hPres8 r hr hne2
  have hCode9 : ∀ i < 46, s9.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => hMem9 ▸ hCodeF i hi'
  -- +0x16 (22): ld t1, 168(a1)
  have hCfgAlign : a.config % 8 = 0 := hEnt.2.2.2.2.2.1
  have hCfgFit : Fits a.config GetValidatorChurnLimit.configSize := hEnt.2.2.2.2.2.2.1
  have h168Fits : maxPerEpochActivationChurnLimitOffset + 8 ≤ GetValidatorChurnLimit.configSize := by decide
  have hA1_168 : s9.reg 11#5 + 168#64 = addr (a.config + 168) := by
    rw [hA1_9, addr_add_nat]
  have hcs : GetValidatorChurnLimit.configSize = 1928 := rfl
  rw [hcs] at hCfgFit
  have hCfg168Read : ∀ j < 8, spec.readable m a (addr (a.config + 168) + BitVec.ofNat 64 j) := by
    intro j hj
    right; right
    unfold Fits at hCfgFit
    have hnat : (addr (a.config + 168) + BitVec.ofNat 64 j).toNat = a.config + 168 + j := by
      rw [addr_add_nat, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change Within a.config GetValidatorChurnLimit.configSize (addr (a.config + 168) + BitVec.ofNat 64 j)
    unfold Within; rw [hnat]; omega
  have hWin168 : RAMWindow (s9.reg 11#5 + 168#64) 8 := by
    rw [hA1_168]
    unfold Fits at hCfgFit
    have ha0 : (addr (a.config + 168)).toNat = a.config + 168 := by
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ha7 : (addr (a.config + 168) + 7#64).toNat = a.config + 175 := by
      rw [addr_add_nat, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hr0 := hRamAll _ (hadm.readPerm _ (hCfg168Read 0 (by decide)))
    have hr7 := hRamAll _ (hadm.readPerm _ (hCfg168Read 7 (by decide)))
    unfold RAMWindow at hr0 hr7 ⊢
    rw [BitVec.add_zero, ha0] at hr0
    rw [ha7] at hr7
    rw [ha0]; omega
  have hCfgAlign : a.config % 8 = 0 := hEnt.2.2.2.2.2.1
  have hAlign168 : (s9.reg 11#5 + 168#64).toNat % 8 = 0 := by
    rw [hA1_168, addr, BitVec.toNat_ofNat]; unfold Fits at hCfgFit
    rw [Nat.mod_eq_of_lt (a := a.config + 168) (b := 2 ^ 64) (by omega)]; omega
  have hSpan168 : canReadSpan e.canRead (s9.reg 11#5 + 168#64) 8 = true := by
    rw [hA1_168]; apply canReadSpan_of; intro j hj; exact hadm.readPerm _ (hCfg168Read j hj)
  obtain ⟨m10, hs9, hB10, hA10⟩ :=
    step_ld168 m9 s9 e.base hi lo hB9 hA9 hWin48 hBase4 hImgRead48 hCode9 hPc9 hWin168 hAlign168 hSpan168
  let s10 := cpuStep s9 iLd168
  have hs10_def : s10 = cpuPut (cpuAdvance s9 4) 6#5 (read64Mem s9.mem (s9.reg 11#5 + (0x0a8#12 : BitVec 12).signExtend 64)) := rfl
  have hPc10 : s10.pc = e.base + BitVec.ofNat 64 26 := by
    rw [hs10_def, cpuPut_pc, cpuAdvance_pc, hPc9]; exact pc_step e.base 22 4
  have hSp10 : s10.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp9
  have hT0_10 : s10.reg 5#5 = BitVec.ofNat 64 (expectedChurnLimit m a) := by
    rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hT0_9
  have hT1_10 : s10.reg 6#5 = BitVec.ofNat 64 (maxPerEpochActivationChurnLimit m a) := by
    rw [hs10_def, cpuPut_reg_eq _ (by decide)]
    have ha168 : (0x0a8#12 : BitVec 12).signExtend 64 = 168#64 := rfl
    rw [ha168, hA1_168]
    have hag168 : ∀ j < 8, s9.mem (addr (a.config + 168) + BitVec.ofNat 64 j) = m (addr (a.config + 168) + BitVec.ofNat 64 j) := by
      intro j hj; rw [hMem9]; exact hMemOutF _ (fun hst => (hadm.stackApart _ hst).2.1 (hCfg168Read j hj))
    rw [read64Mem_congr _ _ _ hag168]
    exact read64Mem_eq_ofNat_u64At m (a.config + 168) (by unfold Fits at hCfgFit ⊢; omega)
  have hMem10 : s10.mem = fCCpu.mem := by rw [hs10_def, cpuPut_mem, cpuAdvance_mem, hMem9]
  have hPres10 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    have hne := lp64d_preserved_ne hr
    rw [hs10_def, cpuPut_reg_ne _ hne.1 hne.2.2.2.1, cpuAdvance_reg]
    exact hPres9 r hr hne2
  have hCode10 : ∀ i < 46, s10.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => hMem10 ▸ hCodeF i hi'
  -- +0x1a (26): bgeu t1, t0, +6
  obtain ⟨m11, hs10, hB11, hA11⟩ :=
    step_bgeuCap m10 s10 e.base hi lo hB10 hA10 hWin48 hBase4 hImgRead48 hCode10 hPc10
  let s11 := cpuStep s10 iBgeuCap
  have hs11_def : s11 = { s10 with pc := if (s10.reg 5#5).toNat ≤ (s10.reg 6#5).toNat then s10.pc + 6#64 else (cpuAdvance s10 4).pc } := rfl
  have hChLt : expectedChurnLimit m a < 2 ^ 64 := GetValidatorChurnLimit.expectedChurnLimit_lt m (toChurnArgs a)
  have hMaxLt : maxPerEpochActivationChurnLimit m a < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
  have hT0ToNat : (s10.reg 5#5).toNat = expectedChurnLimit m a := by
    rw [hT0_10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hChLt]
  have hT1ToNat : (s10.reg 6#5).toNat = maxPerEpochActivationChurnLimit m a := by
    rw [hT1_10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMaxLt]
  have hNonStkRead : ∀ p, spec.readable m a p → !decide (stack e p) = true := fun p hr => by
    have hns : ¬stack e p := fun hst => (hadm.stackApart p hst).2.1 hr
    simp [hns]
  have hNonStkImgWrite : ∀ p, spec.writable m a p → (!decide (stack e p) && !decide (image e p)) = true := by
    intro p hw
    have hns : ¬stack e p := fun hst => (hadm.stackApart p hst).2.2 hw
    have hni : ¬image e p := fun him => hadm.dataApart p hw him
    simp [hns, hni]
  have hStkAddr : ∀ {off : Nat}, off + 8 ≤ 48 → ∀ k < 8,
      (!decide (stack e ((e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 k))) = false := by
    intro off hoff k hk
    have hst : stack e ((e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 k) := by
      unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound48]
      have hnat : ((e.cpu.reg 2#5 - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 k).toNat =
          (e.cpu.reg 2#5).toNat - 48 + off + k := by
        rw [BitVec.toNat_add, bv64_sub48_add_off_toNat _ hSp48 off (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 48 + off + k < 2 ^ 64)]
      rw [hnat]; omega
    simp [hst]
  have hTmpOutStk : ∀ k < 8,
      (!decide (stack e (addr (e.cpu.reg 2#5 - 32#64).toNat + BitVec.ofNat 64 k)) &&
        !decide (image e (addr (e.cpu.reg 2#5 - 32#64).toNat + BitVec.ofNat 64 k))) = false := by
    intro k hk
    have hst : stack e (addr (e.cpu.reg 2#5 - 32#64).toNat + BitVec.ofNat 64 k) := by
      unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound48]
      have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
      have hsub32 : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32 := by
        rw [BitVec.toNat_sub_of_le h32, show (32#64 : BitVec 64).toNat = 32 from rfl]
      rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, hsub32,
        Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 32 < 2 ^ 64),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 32 + k < 2 ^ 64)]
      omega
    simp only [hst, decide_true, Bool.not_true, Bool.false_and]
  have hfit_st : Fits a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) := hEnt.2.1
  have hfit_part : Fits (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a))
      (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) :=
    hEnt.2.2.2.2.1
  have hfit_cfg : Fits a.config GetValidatorChurnLimit.configSize := hEnt.2.2.2.2.2.2.1
  have hpre_ok : ∀ acc ∈ CalleeHelper.preludeAccesses (toChurnArgs a),
      acc.write = false ∧ ∀ p ∈ acc.addresses, spec.readable m a p := by
    intro acc hacc
    simp only [CalleeHelper.preludeAccesses, List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl <;> refine ⟨rfl, fun p hp => ?_⟩ <;>
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp <;>
      rcases hp with ⟨j, hj, rfl⟩
    · left; exact CalleeHelper.within_state_field (toChurnArgs a) hfit_st GetValidatorChurnLimit.beaconStateSlotOffset (by dsimp only [toChurnArgs]; cases a.preset <;> decide) j hj
    · left; exact CalleeHelper.within_state_field (toChurnArgs a) hfit_st (GetValidatorChurnLimit.validatorsCountOffset a.preset) (by dsimp only [toChurnArgs]; cases a.preset <;> decide) j hj
    · left; exact CalleeHelper.within_state_field (toChurnArgs a) hfit_st (GetValidatorChurnLimit.validatorsOffset a.preset) (by dsimp only [toChurnArgs]; cases a.preset <;> decide) j hj
  have hloop_ok : ∀ acc ∈ CalleeHelper.loopAccesses m (toChurnArgs a) 0 (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)),
      acc.write = false ∧ ∀ p ∈ acc.addresses, spec.readable m a p := by
    intro acc hacc
    refine ⟨CalleeHelper.loopAccesses_writes_empty m (toChurnArgs a) _ 0 acc hacc, fun p hp => ?_⟩
    right; left
    exact CalleeHelper.loopAccesses_reads_subset m (toChurnArgs a) hfit_part _ 0 (Nat.zero_add _) acc hacc p hp
  have hq_ok : ∀ p ∈ ({ write := false, address := addr (a.config + GetValidatorChurnLimit.churnLimitQuotientOffset), bytes := 8 } : DataAccess).addresses,
      spec.readable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; right; right
    exact CalleeHelper.within_config_field (toChurnArgs a) hfit_cfg GetValidatorChurnLimit.churnLimitQuotientOffset (by decide) j hj
  have hm_ok : ∀ p ∈ ({ write := false, address := addr (a.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset), bytes := 8 } : DataAccess).addresses,
      spec.readable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; right; right
    exact CalleeHelper.within_config_field (toChurnArgs a) hfit_cfg GetValidatorChurnLimit.minPerEpochChurnLimitOffset (by decide) j hj
  have hCFullReads_ns :
      (((CalleeHelper.fullAccesses m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat)).filter (·.write == false)).flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (image e p)) =
      (((CalleeHelper.preludeAccesses (toChurnArgs a) ++
        CalleeHelper.loopAccesses m (toChurnArgs a) 0 (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a))).flatMap DataAccess.addresses ++
        [⟨false, addr (a.config + GetValidatorChurnLimit.churnLimitQuotientOffset), 8⟩,
         ⟨false, addr (a.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset), 8⟩].flatMap DataAccess.addresses)).filter (fun p => !decide (image e p)) := by
    have hloop_same : CalleeHelper.loopAccesses m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) 0
          (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat)) =
        CalleeHelper.loopAccesses m (toChurnArgs a) 0 (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) := by
      have hvc_s : GetValidatorChurnLimit.validatorsCount m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
          GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := rfl
      rw [hvc_s]
      have hgen : ∀ rem idx, CalleeHelper.loopAccesses m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) idx rem =
          CalleeHelper.loopAccesses m (toChurnArgs a) idx rem := by
        intro rem; induction rem with
        | zero => intro idx; rfl
        | succ rem ih =>
          intro idx
          have hva : GetValidatorChurnLimit.validatorAddr m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) idx =
              GetValidatorChurnLimit.validatorAddr m (toChurnArgs a) idx := rfl
          simp only [CalleeHelper.loopAccesses, hva, ih (idx + 1)]
      exact hgen _ 0
    unfold CalleeHelper.fullAccesses CalleeHelper.tailAccesses
    change _ = _
    rw [hloop_same]
    have hpre_eq : CalleeHelper.preludeAccesses (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
        CalleeHelper.preludeAccesses (toChurnArgs a) := rfl
    rw [hpre_eq]
    simp only [beq_iff_eq, Bool.true_eq_false, ↓reduceIte, List.filter_append, List.filter_cons, List.filter_nil,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hf_pre : (CalleeHelper.preludeAccesses (toChurnArgs a)).filter (·.write == false) =
        CalleeHelper.preludeAccesses (toChurnArgs a) :=
      List.filter_eq_self.mpr (fun acc h => by simp [(hpre_ok acc h).1])
    have hf_loop : (CalleeHelper.loopAccesses m (toChurnArgs a) 0 (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a))).filter (·.write == false) =
        CalleeHelper.loopAccesses m (toChurnArgs a) 0 (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) :=
      List.filter_eq_self.mpr (fun acc h => by simp [(hloop_ok acc h).1])
    rw [hf_pre, hf_loop]
    dsimp only [toChurnArgs]
    have h_split : ∀ (xs : List Addr), (∀ p ∈ xs, !decide (stack e p) = true) →
        xs.filter (fun p => !decide (stack e p) && !decide (image e p)) = xs.filter (fun p => !decide (image e p)) := by
      intro xs hxs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        have hx := hxs x (by simp)
        have hrest := ih (fun p hp => hxs p (by simp [hp]))
        by_cases hst : stack e x
        · simp [hst] at hx
        · by_cases him : image e x <;> simp [hst, him, hrest]
    rw [h_split _ (fun p hp => by rcases List.mem_flatMap.mp hp with ⟨acc, ha, hpa⟩; exact hNonStkRead p ((hpre_ok acc ha).2 p hpa)),
        h_split _ (fun p hp => by rcases List.mem_flatMap.mp hp with ⟨acc, ha, hpa⟩; exact hNonStkRead p ((hloop_ok acc ha).2 p hpa)),
        h_split _ (fun p hp => hNonStkRead p (hq_ok p hp)),
        h_split _ (fun p hp => hNonStkRead p (hm_ok p hp))]
  have hCFullWrites_nil :
      (((CalleeHelper.fullAccesses m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat)).filter (·.write == true)).flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    unfold CalleeHelper.fullAccesses CalleeHelper.tailAccesses
    have hloop_same : CalleeHelper.loopAccesses m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) 0
          (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat)) =
        CalleeHelper.loopAccesses m (toChurnArgs a) 0 (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) := by
      have hvc_s : GetValidatorChurnLimit.validatorsCount m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
          GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := rfl
      rw [hvc_s]
      have hgen : ∀ rem idx, CalleeHelper.loopAccesses m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) idx rem =
          CalleeHelper.loopAccesses m (toChurnArgs a) idx rem := by
        intro rem; induction rem with
        | zero => intro idx; rfl
        | succ rem ih =>
          intro idx
          have hva : GetValidatorChurnLimit.validatorAddr m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) idx =
              GetValidatorChurnLimit.validatorAddr m (toChurnArgs a) idx := rfl
          simp only [CalleeHelper.loopAccesses, hva, ih (idx + 1)]
      exact hgen _ 0
    change _ = []
    rw [hloop_same]
    have hpre_eq : CalleeHelper.preludeAccesses (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
        CalleeHelper.preludeAccesses (toChurnArgs a) := rfl
    rw [hpre_eq]
    simp only [List.filter_append, List.filter_cons, List.filter_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
    have hf_pre : (CalleeHelper.preludeAccesses (toChurnArgs a)).filter (·.write == true) = [] :=
      List.filter_eq_nil_iff.mpr (fun acc h => by simp [(hpre_ok acc h).1])
    have hf_loop : (CalleeHelper.loopAccesses m (toChurnArgs a) 0 (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a))).filter (·.write == true) = [] :=
      List.filter_eq_nil_iff.mpr (fun acc h => by simp [(hloop_ok acc h).1])
    rw [hf_pre, hf_loop]
    dsimp only [toChurnArgs]
    simp only [List.flatMap_nil]
    apply List.filter_eq_nil_iff.mpr; intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    exact Bool.eq_false_iff.mp (hTmpOutStk k hk)
  have hCfg168NonStk : (((⟨false, addr a.config + 168#64, 8⟩ : DataAccess).addresses).filter (fun p => !decide (stack e p) && !decide (image e p))) =
      ((⟨false, addr a.config + 168#64, 8⟩ : DataAccess).addresses).filter (fun p => !decide (image e p)) := by
    have hxs : ∀ p ∈ ({ write := false, address := addr a.config + 168#64, bytes := 8 } : DataAccess).addresses, !decide (stack e p) = true := by
      intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      apply hNonStkRead; rw [addr_add_nat]; exact hCfg168Read j hj
    have h_split' : ∀ (xs : List Addr), (∀ p ∈ xs, !decide (stack e p) = true) →
        xs.filter (fun p => !decide (stack e p) && !decide (image e p)) = xs.filter (fun p => !decide (image e p)) := by
      intro xs hxs'; induction xs with
      | nil => rfl
      | cons x xs ih =>
        have hx := hxs' x (by simp)
        have hrest := ih (fun p hp => hxs' p (by simp [hp]))
        by_cases hst : stack e x
        · simp [hst] at hx
        · by_cases him : image e x <;> simp [hst, him, hrest]
    exact h_split' _ hxs
  have hOutNonStk : (((⟨true, addr a.out, 8⟩ : DataAccess).addresses).filter (fun p => !decide (stack e p) && !decide (image e p))) =
      (⟨true, addr a.out, 8⟩ : DataAccess).addresses := by
    apply List.filter_eq_self.mpr; intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    apply hNonStkImgWrite
    have hof : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.2.1
    unfold Fits at hof
    have ha0 : (addr a.out).toNat = a.out := by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 j); unfold Within
    rw [BitVec.toNat_add, ha0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]; omega
  have hStkFiltZero : (({ write := true, address := e.cpu.reg 2#5 - 48#64, bytes := 8 } : DataAccess).addresses.filter (fun p => !decide (stack e p) && !decide (image e p))) = [] := by
    apply List.filter_eq_nil_iff.mpr; intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    have hz := hStkAddr (off := 0) (by decide) k hk
    simp only [BitVec.add_zero] at hz
    simp [hz]
  have hStkFiltOff : ∀ {off : Nat} {wb : Bool}, off + 8 ≤ 48 →
      (({ write := wb, address := (e.cpu.reg 2#5 - 48#64) + BitVec.ofNat 64 off, bytes := 8 } : DataAccess).addresses.filter (fun p => !decide (stack e p) && !decide (image e p))) = [] := by
    intro off wb hoff
    apply List.filter_eq_nil_iff.mpr; intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    have hz := hStkAddr hoff k hk
    simp [hz]
  have hStkFiltZeroR : (({ write := false, address := e.cpu.reg 2#5 - 48#64, bytes := 8 } : DataAccess).addresses.filter (fun p => !decide (stack e p) && !decide (image e p))) = [] := by
    simpa using hStkFiltOff (off := 0) (wb := false) (by decide)
  by_cases hCmp : expectedChurnLimit m a ≤ maxPerEpochActivationChurnLimit m a
  · -- Branch 1: taken (`bgeu` jumps to +32)
    have hCond : (s10.reg 5#5).toNat ≤ (s10.reg 6#5).toNat := by rw [hT0ToNat, hT1ToNat]; exact hCmp
    have hPc11 : s11.pc = e.base + BitVec.ofNat 64 32 := by
      rw [hs11_def]; dsimp only; rw [ite_eq_left hCond, hPc10]; exact pc_step e.base 26 6
    have hMinEq : expectedActivationChurnLimit m a = expectedChurnLimit m a := by
      unfold expectedActivationChurnLimit; omega
    have hT0_11 : s11.reg 5#5 = BitVec.ofNat 64 (expectedActivationChurnLimit m a) := by
      rw [hs11_def]; change s10.reg 5#5 = BitVec.ofNat 64 (expectedActivationChurnLimit m a); rw [hMinEq]; exact hT0_10
    have hSp11 : s11.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs11_def]; exact hSp10
    have hPres11 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      fun r hr hne2 => by rw [hs11_def]; exact hPres10 r hr hne2
    have hMemOut11 : ∀ p, ¬stack e p → s11.mem p = m p := by
      intro p hnst; rw [hs11_def]; dsimp only; rw [hMem10]; exact hMemOutF p hnst
    have hS8_11 : read64Mem s11.mem ((e.cpu.reg 2#5 - 48#64) + 8#64) = addr a.out := by
      rw [hs11_def]; dsimp only; rw [hMem10]; exact hS8F
    have hS32_11 : read64Mem s11.mem ((e.cpu.reg 2#5 - 48#64) + 32#64) = e.cpu.reg 1#5 := by
      rw [hs11_def]; dsimp only; rw [hMem10]; exact hS32F
    obtain ⟨mf, sf, evsT, hWalkT, hAccT, hLenT, hCallsT, hSpT, hPcEnd, hPresEnd, hA0End, hMemEnd⟩ :=
      eval_caller_tail e m a hEnt hadm hi lo hText hWin48 hBase4 hImgRead48 hCode46 hSpLo hSpHi hSpAlign hBound48 hRamAll
        m11 s11 hB11 hA11 hPc11 hSp11 hPres11 hT0_11 hMemOut11 hS8_11 hS32_11
    let evsMid := [mkEvent fCCpu iLdsp0_11, mkEvent s8 iLdsp2_5, mkEvent s9 iLd168, mkEvent s10 iBgeuCap]
    have hWalkAll : SailDWalk e.canRead 0 e.sail e.cpu mf sf (evsPre ++ (evsMid ++ evsT)) :=
      hPreWalk mf sf (evsMid ++ evsT)
        (.step rfl rfl hs7 rfl hA8 (.step rfl rfl hs8 rfl hA9 (.step rfl rfl hs9 rfl hA10 (.step rfl rfl hs10 rfl hA11 hWalkT))))
    have hAccAll : (evsPre ++ (evsMid ++ evsT)).flatMap Event.accesses =
        [⟨true, (e.cpu.reg 2#5 - 48#64) + 32#64, 8⟩,
         ⟨true, e.cpu.reg 2#5 - 48#64, 8⟩,
         ⟨true, (e.cpu.reg 2#5 - 48#64) + 8#64, 8⟩] ++
        CalleeHelper.fullAccesses m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) ++
        [⟨false, e.cpu.reg 2#5 - 48#64, 8⟩,
         ⟨false, (e.cpu.reg 2#5 - 48#64) + 16#64, 8⟩,
         ⟨false, addr a.config + 168#64, 8⟩,
         ⟨false, (e.cpu.reg 2#5 - 48#64) + 8#64, 8⟩,
         ⟨true, addr a.out, 8⟩,
         ⟨false, (e.cpu.reg 2#5 - 48#64) + 32#64, 8⟩] := by
      have ha168 : (0x0a8#12 : BitVec 12).signExtend 64 = 168#64 := rfl
      rw [List.flatMap_append, List.flatMap_append, hPreAcc, hAccT]
      dsimp only [evsMid]
      simp only [List.flatMap_cons, List.flatMap_nil, mkEvent, dataAccessesAt, hSpF, hSp8, hA1_9, ha168, List.append_nil, List.cons_append, List.nil_append]
    refine ⟨mf, sf, evsPre ++ (evsMid ++ evsT), hWalkAll, ?_, ?_, ?_, ?_, ?_, hPcEnd, hPresEnd, hA0End, ?_, ?_⟩
    · dsimp only [dataBytes]; rw [hAccAll]
      simp only [List.filter_append, List.filter_cons, List.filter_nil, List.flatMap_append, List.flatMap_cons,
        beq_iff_eq, Bool.true_eq_false, ↓reduceIte]
      rw [hCFullReads_ns, hStkFiltZeroR, hStkFiltOff (off := 16) (wb := false) (by decide),
        hCfg168NonStk, hStkFiltOff (off := 8) (wb := false) (by decide), hStkFiltOff (off := 32) (wb := false) (by decide)]
      simp only [fullReads, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.filter_append, List.filter_nil, List.append_assoc]
    · dsimp only [dataBytes]; rw [hAccAll]
      simp only [List.filter_append, List.filter_cons, List.filter_nil, List.flatMap_append, List.flatMap_cons,
        beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
      rw [hStkFiltOff (off := 32) (wb := true) (by decide), hStkFiltZero,
        hStkFiltOff (off := 8) (wb := true) (by decide), hCFullWrites_nil, hOutNonStk]
      simp [DataAccess.addresses]
    · have hfs_same : CalleeHelper.fullSteps m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
          CalleeHelper.fullSteps m (toChurnArgs a) := by
        unfold CalleeHelper.fullSteps
        have hvc_s : GetValidatorChurnLimit.validatorsCount m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
            GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := rfl
        have hact_s : GetValidatorChurnLimit.activeCount m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
            GetValidatorChurnLimit.activeCount m (toChurnArgs a) := rfl
        have hq_s : GetValidatorChurnLimit.churnLimitQuotient m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
            GetValidatorChurnLimit.churnLimitQuotient m (toChurnArgs a) := rfl
        have hm_s : GetValidatorChurnLimit.minPerEpochChurnLimit m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
            GetValidatorChurnLimit.minPerEpochChurnLimit m (toChurnArgs a) := rfl
        have hls_s : ∀ rem idx, CalleeHelper.loopSteps m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) idx rem =
            CalleeHelper.loopSteps m (toChurnArgs a) idx rem := by
          intro rem; induction rem with
          | zero => intro idx; rfl
          | succ rem ih =>
            intro idx
            have hcur_s : GetValidatorChurnLimit.currentEpoch m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
                GetValidatorChurnLimit.currentEpoch m (toChurnArgs a) := rfl
            have hae_s : GetValidatorChurnLimit.validatorActivationEpoch m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) idx =
                GetValidatorChurnLimit.validatorActivationEpoch m (toChurnArgs a) idx := rfl
            have hee_s : GetValidatorChurnLimit.validatorExitEpoch m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) idx =
                GetValidatorChurnLimit.validatorExitEpoch m (toChurnArgs a) idx := rfl
            simp only [CalleeHelper.loopSteps, hcur_s, hae_s, hee_s, ih (idx + 1)]
        rw [hvc_s, hact_s, hq_s, hm_s, hls_s]
      simp only [List.length_append, hPreLen, hfs_same, hLenT, hCmp, ↓reduceIte]
      dsimp only [evsMid]; simp
    · dsimp only [Contract.calls]
      rw [List.filterMap_append, List.filterMap_append]
      rw [show evsPre.filterMap (fun ev => Option.map e.calleeName ev.target) = ["lantern_get_validator_churn_limit"] from hPreCalls]
      rw [show evsT.filterMap (fun ev => Option.map e.calleeName ev.target) = [] from hCallsT]
      dsimp only [evsMid]; simp [mkEvent, targetAt]
    · intro ev hev
      simp only [List.mem_append] at hev
      rcases hev with h1 | (h2 | h3)
      · exact hPreSp ev h1
      · dsimp only [evsMid] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl <;> (simp [mkEvent, hSpF, hSp8, hSp9, hSp10]; exact bv64_sub_sub48_le _)
      · exact hSpT ev h3
    · intro p hnw hnst
      have hof : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.2.1
      rw [hMemEnd p, store64Mem_outside _ _ _ hof p hnw, hMemOut11 p hnst]
    · have hm' : (fun p => sf.mem p) = store64Mem s11.mem (addr a.out) (BitVec.ofNat 64 (expectedActivationChurnLimit m a)) :=
        funext hMemEnd
      rw [hm', u64At_store64Mem s11.mem a.out _ hEnt.2.2.2.2.2.2.2.2.2.1,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (expectedActivationChurnLimit_lt m a)]
  · -- Branch 2: not taken (`bgeu` falls through to +30, then `c.mv t0, t1`)
    have hCond : ¬((s10.reg 5#5).toNat ≤ (s10.reg 6#5).toNat) := by rw [hT0ToNat, hT1ToNat]; exact hCmp
    have hPc11 : s11.pc = e.base + BitVec.ofNat 64 30 := by
      rw [hs11_def]; dsimp only; rw [ite_eq_right hCond, cpuAdvance_pc, hPc10]; exact pc_step e.base 26 4
    have hSp11 : s11.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs11_def]; exact hSp10
    have hT1_11 : s11.reg 6#5 = BitVec.ofNat 64 (maxPerEpochActivationChurnLimit m a) := by rw [hs11_def]; exact hT1_10
    have hMem11 : s11.mem = fCCpu.mem := by rw [hs11_def]; exact hMem10
    have hPres11 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
      fun r hr hne2 => by rw [hs11_def]; exact hPres10 r hr hne2
    have hCode11 : ∀ i < 46, s11.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => hMem11 ▸ hCodeF i hi'
    -- +0x1e (30): c.mv t0, t1
    obtain ⟨m12, hs11, hB12, hA12⟩ :=
      step_cmv5_6 m11 s11 e.base hi lo hB11 hA11 hWin48 hBase4 hImgRead48 hCode11 hPc11
    let s12 := cpuStep s11 iCmv5_6
    have hs12_def : s12 = cpuPut (cpuAdvance s11 2) 5#5 (s11.reg 6#5) := rfl
    have hPc12 : s12.pc = e.base + BitVec.ofNat 64 32 := by
      rw [hs12_def, cpuPut_pc, cpuAdvance_pc, hPc11]; exact pc_step e.base 30 2
    have hSp12 : s12.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
      rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp11
    have hMinEq : expectedActivationChurnLimit m a = maxPerEpochActivationChurnLimit m a := by
      unfold expectedActivationChurnLimit; omega
    have hT0_12 : s12.reg 5#5 = BitVec.ofNat 64 (expectedActivationChurnLimit m a) := by
      rw [hs12_def, cpuPut_reg_eq _ (by decide), hMinEq]; exact hT1_11
    have hMem12 : s12.mem = fCCpu.mem := by rw [hs12_def, cpuPut_mem, cpuAdvance_mem, hMem11]
    have hPres12 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2
      have hne := lp64d_preserved_ne hr
      rw [hs12_def, cpuPut_reg_ne _ hne.1 hne.2.2.1, cpuAdvance_reg]
      exact hPres11 r hr hne2
    have hMemOut12 : ∀ p, ¬stack e p → s12.mem p = m p := by
      intro p hnst; rw [hMem12]; exact hMemOutF p hnst
    have hS8_12 : read64Mem s12.mem ((e.cpu.reg 2#5 - 48#64) + 8#64) = addr a.out := by
      rw [hMem12]; exact hS8F
    have hS32_12 : read64Mem s12.mem ((e.cpu.reg 2#5 - 48#64) + 32#64) = e.cpu.reg 1#5 := by
      rw [hMem12]; exact hS32F
    obtain ⟨mf, sf, evsT, hWalkT, hAccT, hLenT, hCallsT, hSpT, hPcEnd, hPresEnd, hA0End, hMemEnd⟩ :=
      eval_caller_tail e m a hEnt hadm hi lo hText hWin48 hBase4 hImgRead48 hCode46 hSpLo hSpHi hSpAlign hBound48 hRamAll
        m12 s12 hB12 hA12 hPc12 hSp12 hPres12 hT0_12 hMemOut12 hS8_12 hS32_12
    let evsMid := [mkEvent fCCpu iLdsp0_11, mkEvent s8 iLdsp2_5, mkEvent s9 iLd168, mkEvent s10 iBgeuCap, mkEvent s11 iCmv5_6]
    have hWalkAll : SailDWalk e.canRead 0 e.sail e.cpu mf sf (evsPre ++ (evsMid ++ evsT)) :=
      hPreWalk mf sf (evsMid ++ evsT)
        (.step rfl rfl hs7 rfl hA8 (.step rfl rfl hs8 rfl hA9 (.step rfl rfl hs9 rfl hA10
          (.step rfl rfl hs10 rfl hA11 (.step rfl rfl hs11 rfl hA12 hWalkT)))))
    have hAccAll : (evsPre ++ (evsMid ++ evsT)).flatMap Event.accesses =
        [⟨true, (e.cpu.reg 2#5 - 48#64) + 32#64, 8⟩,
         ⟨true, e.cpu.reg 2#5 - 48#64, 8⟩,
         ⟨true, (e.cpu.reg 2#5 - 48#64) + 8#64, 8⟩] ++
        CalleeHelper.fullAccesses m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) ++
        [⟨false, e.cpu.reg 2#5 - 48#64, 8⟩,
         ⟨false, (e.cpu.reg 2#5 - 48#64) + 16#64, 8⟩,
         ⟨false, addr a.config + 168#64, 8⟩,
         ⟨false, (e.cpu.reg 2#5 - 48#64) + 8#64, 8⟩,
         ⟨true, addr a.out, 8⟩,
         ⟨false, (e.cpu.reg 2#5 - 48#64) + 32#64, 8⟩] := by
      have ha168 : (0x0a8#12 : BitVec 12).signExtend 64 = 168#64 := rfl
      rw [List.flatMap_append, List.flatMap_append, hPreAcc, hAccT]
      dsimp only [evsMid]
      simp only [List.flatMap_cons, List.flatMap_nil, mkEvent, dataAccessesAt, hSpF, hSp8, hA1_9, ha168, List.append_nil, List.cons_append, List.nil_append]
    refine ⟨mf, sf, evsPre ++ (evsMid ++ evsT), hWalkAll, ?_, ?_, ?_, ?_, ?_, hPcEnd, hPresEnd, hA0End, ?_, ?_⟩
    · dsimp only [dataBytes]; rw [hAccAll]
      simp only [List.filter_append, List.filter_cons, List.filter_nil, List.flatMap_append, List.flatMap_cons,
        beq_iff_eq, Bool.true_eq_false, ↓reduceIte]
      rw [hCFullReads_ns, hStkFiltZeroR, hStkFiltOff (off := 16) (wb := false) (by decide),
        hCfg168NonStk, hStkFiltOff (off := 8) (wb := false) (by decide), hStkFiltOff (off := 32) (wb := false) (by decide)]
      simp only [fullReads, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.filter_append, List.filter_nil, List.append_assoc]
    · dsimp only [dataBytes]; rw [hAccAll]
      simp only [List.filter_append, List.filter_cons, List.filter_nil, List.flatMap_append, List.flatMap_cons,
        beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
      rw [hStkFiltOff (off := 32) (wb := true) (by decide), hStkFiltZero,
        hStkFiltOff (off := 8) (wb := true) (by decide), hCFullWrites_nil, hOutNonStk]
      simp [DataAccess.addresses]
    · have hfs_same : CalleeHelper.fullSteps m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
          CalleeHelper.fullSteps m (toChurnArgs a) := by
        unfold CalleeHelper.fullSteps
        have hvc_s : GetValidatorChurnLimit.validatorsCount m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
            GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := rfl
        have hact_s : GetValidatorChurnLimit.activeCount m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
            GetValidatorChurnLimit.activeCount m (toChurnArgs a) := rfl
        have hq_s : GetValidatorChurnLimit.churnLimitQuotient m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
            GetValidatorChurnLimit.churnLimitQuotient m (toChurnArgs a) := rfl
        have hm_s : GetValidatorChurnLimit.minPerEpochChurnLimit m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
            GetValidatorChurnLimit.minPerEpochChurnLimit m (toChurnArgs a) := rfl
        have hls_s : ∀ rem idx, CalleeHelper.loopSteps m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) idx rem =
            CalleeHelper.loopSteps m (toChurnArgs a) idx rem := by
          intro rem; induction rem with
          | zero => intro idx; rfl
          | succ rem ih =>
            intro idx
            have hcur_s : GetValidatorChurnLimit.currentEpoch m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) =
                GetValidatorChurnLimit.currentEpoch m (toChurnArgs a) := rfl
            have hae_s : GetValidatorChurnLimit.validatorActivationEpoch m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) idx =
                GetValidatorChurnLimit.validatorActivationEpoch m (toChurnArgs a) idx := rfl
            have hee_s : GetValidatorChurnLimit.validatorExitEpoch m (toChurnArgs a (e.cpu.reg 2#5 - 32#64).toNat) idx =
                GetValidatorChurnLimit.validatorExitEpoch m (toChurnArgs a) idx := rfl
            simp only [CalleeHelper.loopSteps, hcur_s, hae_s, hee_s, ih (idx + 1)]
        rw [hvc_s, hact_s, hq_s, hm_s, hls_s]
      simp only [List.length_append, hPreLen, hfs_same, hLenT, hCmp, ↓reduceIte]
      dsimp only [evsMid]; simp
    · dsimp only [Contract.calls]
      rw [List.filterMap_append, List.filterMap_append]
      rw [show evsPre.filterMap (fun ev => Option.map e.calleeName ev.target) = ["lantern_get_validator_churn_limit"] from hPreCalls]
      rw [show evsT.filterMap (fun ev => Option.map e.calleeName ev.target) = [] from hCallsT]
      dsimp only [evsMid]; simp [mkEvent, targetAt]
    · intro ev hev
      simp only [List.mem_append] at hev
      rcases hev with h1 | (h2 | h3)
      · exact hPreSp ev h1
      · dsimp only [evsMid] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl <;> (simp [mkEvent, hSpF, hSp8, hSp9, hSp10, hSp11]; exact bv64_sub_sub48_le _)
      · exact hSpT ev h3
    · intro p hnw hnst
      have hof : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.2.1
      rw [hMemEnd p, store64Mem_outside _ _ _ hof p hnw, hMemOut12 p hnst]
    · have hm' : (fun p => sf.mem p) = store64Mem s12.mem (addr a.out) (BitVec.ofNat 64 (expectedActivationChurnLimit m a)) :=
        funext hMemEnd
      rw [hm', u64At_store64Mem s12.mem a.out _ hEnt.2.2.2.2.2.2.2.2.2.1,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (expectedActivationChurnLimit_lt m a)]

private theorem steps_le_bound (m : Lantern.Reference.Memory) (a : Args) :
    7 + CalleeHelper.fullSteps m (toChurnArgs a) +
      (if expectedChurnLimit m a ≤ maxPerEpochActivationChurnLimit m a then 10 else 11) ≤ stepBound m a := by
  have h1 := CalleeHelper.fullSteps_le_bound m (toChurnArgs a)
  change CalleeHelper.fullSteps m (toChurnArgs a) ≤
    21 + 9 * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) at h1
  unfold stepBound
  split <;> omega

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt hAdm
  obtain ⟨mf, sf, evs, hwalk, hreads, hwrites, hlen, hcalls, hsp, hpc, hpres, ha0, hmem, hout⟩ :=
    eval_fn e m a hEnt hAdm
  have hadm := hAdm.1.2
  have hst : (sf.reg 10#5).toNat = Status.OK := by rw [ha0]; rfl
  let f : Contract.Final := ⟨mf, sf⟩
  have hexecEq : e.execRun = SailDWalk e.canRead 0 := hAdm.2.choose_spec.2.2.2.2.2.2.2.1
  have hfit_st : Fits a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) := hEnt.2.1
  have hfit_part : Fits (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a))
      (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) :=
    hEnt.2.2.2.2.1
  have hfit_cfg : Fits a.config GetValidatorChurnLimit.configSize := hEnt.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.2.1
  have hexp_lt : expectedActivationChurnLimit m a < 2 ^ 64 := expectedActivationChurnLimit_lt m a
  have hguar : spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu evs) :=
    { result := by
        refine ⟨hst, UInt64.ofNat (expectedActivationChurnLimit m a),
          getValidatorActivationChurnLimit_stateAt_eq m a hEnt, ?_⟩
        refine ⟨?_, ?_⟩
        · rw [UInt64.toNat_ofNat_of_lt' hexp_lt]; exact hexp_lt
        · change u64At (fun p => f.cpu.mem p) a.out = (UInt64.ofNat (expectedActivationChurnLimit m a)).toNat
          rw [hout, UInt64.toNat_ofNat_of_lt' hexp_lt]
      writes := by
        intro p hp
        dsimp only [project] at hp
        rw [hwrites] at hp
        simp only [List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inl (CalleeHelper.within_out (toChurnArgs a) hfit_out j hj)
      reads := by
        intro p hp
        dsimp only [project] at hp
        rw [hreads] at hp
        have hp' := (List.mem_filter.mp hp).1
        simp only [fullReads, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_append, List.mem_flatMap, DataAccess.addresses, List.mem_map, List.mem_range] at hp'
        rcases hp' with (⟨acc, hacc, ⟨j, hj, rfl⟩⟩ | ⟨acc, hacc, ⟨j, hj, rfl⟩⟩) | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · simp only [CalleeHelper.preludeAccesses, List.mem_cons, List.not_mem_nil, or_false] at hacc
          rcases hacc with rfl | rfl | rfl
          · exact Or.inl (Or.inl (CalleeHelper.within_state_field (toChurnArgs a) hfit_st GetValidatorChurnLimit.beaconStateSlotOffset (by dsimp only [toChurnArgs]; cases a.preset <;> decide) j hj))
          · exact Or.inl (Or.inl (CalleeHelper.within_state_field (toChurnArgs a) hfit_st (GetValidatorChurnLimit.validatorsCountOffset a.preset) (by dsimp only [toChurnArgs]; cases a.preset <;> decide) j hj))
          · exact Or.inl (Or.inl (CalleeHelper.within_state_field (toChurnArgs a) hfit_st (GetValidatorChurnLimit.validatorsOffset a.preset) (by dsimp only [toChurnArgs]; cases a.preset <;> decide) j hj))
        · exact Or.inl (Or.inr (Or.inl (CalleeHelper.loopAccesses_reads_subset m (toChurnArgs a) hfit_part _ 0 (Nat.zero_add _) acc hacc _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
        · exact Or.inl (Or.inr (Or.inr (CalleeHelper.within_config_field (toChurnArgs a) hfit_cfg GetValidatorChurnLimit.churnLimitQuotientOffset (by decide) j hj)))
        · exact Or.inl (Or.inr (Or.inr (CalleeHelper.within_config_field (toChurnArgs a) hfit_cfg GetValidatorChurnLimit.minPerEpochChurnLimitOffset (by decide) j hj)))
        · left; right; right
          unfold Fits at hfit_cfg
          have hcs : GetValidatorChurnLimit.configSize = 1928 := rfl
          change Within a.config GetValidatorChurnLimit.configSize (addr a.config + 168#64 + BitVec.ofNat 64 j)
          unfold Within
          rw [addr_add_nat, addr_add_nat, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
      unchanged := by
        intro p hnw _ hnst
        exact hmem p hnw hnst
      rollback := fun hnz _ => absurd hst hnz
      noFailedEffects := fun hnz => absurd hst hnz
      calls := by simp [project, hcalls, spec, GetValidatorActivationChurnLimit.spec]
      effects := by simp [project, spec, GetValidatorActivationChurnLimit.spec]
      stack := by
        dsimp only [project, Contract.stackUse, spec, GetValidatorActivationChurnLimit.spec]
        have hfold : ∀ (xs : List Event) (init : Nat),
            (∀ ev ∈ xs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 48) → init ≤ 48 →
            (xs.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max init ≤ 48 := by
          intro xs; induction xs with
          | nil => intro init _ hi; exact hi
          | cons x xs ih =>
            intro init hx hi
            apply ih _ (fun ev hev => hx ev (by simp [hev]))
            exact Nat.max_le.mpr ⟨hi, hx x (by simp)⟩
        exact hfold evs 0 hsp (by omega)
      steps := by
        dsimp only [project]
        rw [hlen]
        exact steps_le_bound m a }
  have hret : Returned e f := ⟨hpc, hpres⟩
  refine ⟨⟨f, project e f.cpu evs, evs, hexecEq.symm ▸ hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hwalk', hrun'⟩
  have hwalk'_eq : SailDWalk e.canRead 0 e.sail e.cpu f'.sail f'.cpu evs' := hexecEq ▸ hwalk'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hwalk hwalk'_eq
  exact ⟨hrun' ▸ hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ hEnt hEnt₂ hAdm₁ hAdm₂ hpub hmem_agree hev₁ hev₂
  obtain ⟨mf₁, sf₁, evs₁, hwalk₁, hreads₁, hwrites₁, hlen₁, hcalls₁, _, _, _, _, _, _⟩ :=
    eval_fn e₁ m₁ a hEnt hAdm₁
  obtain ⟨mf₂, sf₂, evs₂, hwalk₂, hreads₂, hwrites₂, hlen₂, hcalls₂, _, _, _, _, _, _⟩ :=
    eval_fn e₂ m₂ a hEnt₂ hAdm₂
  have hex₁ : e₁.execRun = SailDWalk e₁.canRead 0 := hAdm₁.2.choose_spec.2.2.2.2.2.2.2.1
  have hex₂ : e₂.execRun = SailDWalk e₂.canRead 0 := hAdm₂.2.choose_spec.2.2.2.2.2.2.2.1
  obtain ⟨evs₁', hw₁', hrun₁⟩ := hev₁
  obtain ⟨evs₂', hw₂', hrun₂⟩ := hev₂
  obtain ⟨_, _, rfl⟩ := SailDWalk.unique hwalk₁ (hex₁ ▸ hw₁')
  obtain ⟨_, _, rfl⟩ := SailDWalk.unique hwalk₂ (hex₂ ▸ hw₂')
  subst hrun₁; subst hrun₂
  have hfit_st : Fits a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) := hEnt.2.1
  have hfit_part : Fits (a.state + GetValidatorChurnLimit.validatorsPartOffset m₁ (toChurnArgs a))
      (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a)) :=
    hEnt.2.2.2.2.1
  have hfit_cfg : Fits a.config GetValidatorChurnLimit.configSize := hEnt.2.2.2.2.2.2.1
  have hagree' : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hr => hmem_agree p hr not_false
  have hvc_eq : GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) =
      GetValidatorChurnLimit.validatorsCount m₂ (toChurnArgs a) := by
    apply CalleeHelper.u64At_eq_of_agree; intro j hj
    exact hagree' _ (Or.inl (CalleeHelper.within_state_field (toChurnArgs a) hfit_st (GetValidatorChurnLimit.validatorsCountOffset a.preset) (by dsimp only [toChurnArgs]; cases a.preset <;> decide) j hj))
  have hpo_eq : GetValidatorChurnLimit.validatorsPartOffset m₁ (toChurnArgs a) =
      GetValidatorChurnLimit.validatorsPartOffset m₂ (toChurnArgs a) := by
    apply CalleeHelper.u64At_eq_of_agree; intro j hj
    exact hagree' _ (Or.inl (CalleeHelper.within_state_field (toChurnArgs a) hfit_st (GetValidatorChurnLimit.validatorsOffset a.preset) (by dsimp only [toChurnArgs]; cases a.preset <;> decide) j hj))
  have hslot_eq : GetValidatorChurnLimit.stateSlotAt m₁ a.state = GetValidatorChurnLimit.stateSlotAt m₂ a.state := by
    apply CalleeHelper.u64At_eq_of_agree; intro j hj
    exact hagree' _ (Or.inl (CalleeHelper.within_state_field (toChurnArgs a) hfit_st GetValidatorChurnLimit.beaconStateSlotOffset (by dsimp only [toChurnArgs]; cases a.preset <;> decide) j hj))
  have hcur_eq : GetValidatorChurnLimit.currentEpoch m₁ (toChurnArgs a) =
      GetValidatorChurnLimit.currentEpoch m₂ (toChurnArgs a) := by
    change GetValidatorChurnLimit.stateSlotAt m₁ a.state / GetValidatorChurnLimit.slotsPerEpoch a.preset =
      GetValidatorChurnLimit.stateSlotAt m₂ a.state / GetValidatorChurnLimit.slotsPerEpoch a.preset
    rw [hslot_eq]
  have hact_eq : ∀ i < GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a),
      GetValidatorChurnLimit.validatorActivationEpoch m₁ (toChurnArgs a) i =
        GetValidatorChurnLimit.validatorActivationEpoch m₂ (toChurnArgs a) i := by
    intro i hi
    unfold GetValidatorChurnLimit.validatorActivationEpoch GetValidatorChurnLimit.validatorActivationEpochAt
      GetValidatorChurnLimit.validatorAddrAt
    change u64At m₁ (a.state + GetValidatorChurnLimit.validatorsPartOffset m₁ (toChurnArgs a) +
        GetValidatorChurnLimit.validatorMemBytes * i + GetValidatorChurnLimit.validatorActivationEpochOffset) =
      u64At m₂ (a.state + GetValidatorChurnLimit.validatorsPartOffset m₂ (toChurnArgs a) +
        GetValidatorChurnLimit.validatorMemBytes * i + GetValidatorChurnLimit.validatorActivationEpochOffset)
    rw [hpo_eq]
    apply CalleeHelper.u64At_eq_of_agree; intro j hj
    have hw := CalleeHelper.within_validator_field m₁ (toChurnArgs a) hfit_part hi
      GetValidatorChurnLimit.validatorActivationEpochOffset (by decide) j hj
    have hva : GetValidatorChurnLimit.validatorAddr m₁ (toChurnArgs a) i =
        a.state + GetValidatorChurnLimit.validatorsPartOffset m₂ (toChurnArgs a) +
        GetValidatorChurnLimit.validatorMemBytes * i := by
      unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
      change a.state + GetValidatorChurnLimit.validatorsPartOffset m₁ (toChurnArgs a) +
        GetValidatorChurnLimit.validatorMemBytes * i = _
      rw [hpo_eq]
    rw [hva] at hw
    exact hagree' _ (Or.inr (Or.inl hw))
  have hexit_eq : ∀ i < GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a),
      GetValidatorChurnLimit.validatorExitEpoch m₁ (toChurnArgs a) i =
        GetValidatorChurnLimit.validatorExitEpoch m₂ (toChurnArgs a) i := by
    intro i hi
    unfold GetValidatorChurnLimit.validatorExitEpoch GetValidatorChurnLimit.validatorExitEpochAt
      GetValidatorChurnLimit.validatorAddrAt
    change u64At m₁ (a.state + GetValidatorChurnLimit.validatorsPartOffset m₁ (toChurnArgs a) +
        GetValidatorChurnLimit.validatorMemBytes * i + GetValidatorChurnLimit.validatorExitEpochOffset) =
      u64At m₂ (a.state + GetValidatorChurnLimit.validatorsPartOffset m₂ (toChurnArgs a) +
        GetValidatorChurnLimit.validatorMemBytes * i + GetValidatorChurnLimit.validatorExitEpochOffset)
    rw [hpo_eq]
    apply CalleeHelper.u64At_eq_of_agree; intro j hj
    have hw := CalleeHelper.within_validator_field m₁ (toChurnArgs a) hfit_part hi
      GetValidatorChurnLimit.validatorExitEpochOffset (by decide) j hj
    have hva : GetValidatorChurnLimit.validatorAddr m₁ (toChurnArgs a) i =
        a.state + GetValidatorChurnLimit.validatorsPartOffset m₂ (toChurnArgs a) +
        GetValidatorChurnLimit.validatorMemBytes * i := by
      unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
      change a.state + GetValidatorChurnLimit.validatorsPartOffset m₁ (toChurnArgs a) +
        GetValidatorChurnLimit.validatorMemBytes * i = _
      rw [hpo_eq]
    rw [hva] at hw
    exact hagree' _ (Or.inr (Or.inl hw))
  have hva_eq : ∀ idx, GetValidatorChurnLimit.validatorAddr m₁ (toChurnArgs a) idx =
      GetValidatorChurnLimit.validatorAddr m₂ (toChurnArgs a) idx := by
    intro idx
    unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
    change a.state + GetValidatorChurnLimit.validatorsPartOffset m₁ (toChurnArgs a) +
        GetValidatorChurnLimit.validatorMemBytes * idx =
      a.state + GetValidatorChurnLimit.validatorsPartOffset m₂ (toChurnArgs a) +
        GetValidatorChurnLimit.validatorMemBytes * idx
    rw [hpo_eq]
  have hloop_eq : ∀ rem idx, idx + rem = GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) →
      CalleeHelper.loopAccesses m₁ (toChurnArgs a) idx rem = CalleeHelper.loopAccesses m₂ (toChurnArgs a) idx rem ∧
      CalleeHelper.loopSteps m₁ (toChurnArgs a) idx rem = CalleeHelper.loopSteps m₂ (toChurnArgs a) idx rem := by
    intro rem; induction rem with
    | zero => intro _ _; exact ⟨rfl, rfl⟩
    | succ rem ih =>
      intro idx hsum
      have hi : idx < GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) := by omega
      have ⟨ihA, ihS⟩ := ih (idx + 1) (by omega)
      refine ⟨?_, ?_⟩
      · dsimp only [CalleeHelper.loopAccesses]; rw [hva_eq idx, ihA]
      · dsimp only [CalleeHelper.loopSteps]; rw [hcur_eq, hact_eq idx hi, hexit_eq idx hi, ihS]
  have ⟨hloopA, hloopS⟩ := hloop_eq (GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a)) 0 (Nat.zero_add _)
  have hchurn_eq : expectedChurnLimit m₁ a = expectedChurnLimit m₂ a :=
    Congruence.expectedChurnLimit_eq_of_agree hfit_st hfit_part hfit_cfg hagree'
  have hmax_eq : maxPerEpochActivationChurnLimit m₁ a = maxPerEpochActivationChurnLimit m₂ a := by
    apply CalleeHelper.u64At_eq_of_agree; intro j hj
    exact hagree' _ (Or.inr (Or.inr (CalleeHelper.within_config_field (toChurnArgs a) hfit_cfg maxPerEpochActivationChurnLimitOffset (by decide) j hj)))
  have hfullReads_eq : fullReads m₁ a = fullReads m₂ a := by
    unfold fullReads CalleeHelper.preludeAccesses
    rw [hloopA, hvc_eq]
  have hfullSteps_eq : CalleeHelper.fullSteps m₁ (toChurnArgs a) = CalleeHelper.fullSteps m₂ (toChurnArgs a) := by
    unfold CalleeHelper.fullSteps
    have hact : GetValidatorChurnLimit.activeCount m₁ (toChurnArgs a) =
        GetValidatorChurnLimit.activeCount m₂ (toChurnArgs a) := by
      have hr : ∀ rem idx acc, idx + rem ≤ GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) →
          GetValidatorChurnLimit.activeCountRem a.preset m₁ a.state idx rem acc =
            GetValidatorChurnLimit.activeCountRem a.preset m₂ a.state idx rem acc := by
        intro rem; induction rem with
        | zero => intro _ _ _; rfl
        | succ rem ih =>
          intro idx acc hle
          have hi : idx < GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) := by omega
          have hisa : GetValidatorChurnLimit.isActiveAt a.preset m₁ a.state idx =
              GetValidatorChurnLimit.isActiveAt a.preset m₂ a.state idx := by
            unfold GetValidatorChurnLimit.isActiveAt
            rw [show GetValidatorChurnLimit.currentEpochAt a.preset m₁ a.state = GetValidatorChurnLimit.currentEpoch m₁ (toChurnArgs a) from rfl,
                show GetValidatorChurnLimit.currentEpochAt a.preset m₂ a.state = GetValidatorChurnLimit.currentEpoch m₂ (toChurnArgs a) from rfl,
                show GetValidatorChurnLimit.validatorActivationEpochAt a.preset m₁ a.state idx = GetValidatorChurnLimit.validatorActivationEpoch m₁ (toChurnArgs a) idx from rfl,
                show GetValidatorChurnLimit.validatorActivationEpochAt a.preset m₂ a.state idx = GetValidatorChurnLimit.validatorActivationEpoch m₂ (toChurnArgs a) idx from rfl,
                show GetValidatorChurnLimit.validatorExitEpochAt a.preset m₁ a.state idx = GetValidatorChurnLimit.validatorExitEpoch m₁ (toChurnArgs a) idx from rfl,
                show GetValidatorChurnLimit.validatorExitEpochAt a.preset m₂ a.state idx = GetValidatorChurnLimit.validatorExitEpoch m₂ (toChurnArgs a) idx from rfl,
                hcur_eq, hact_eq idx hi, hexit_eq idx hi]
          simp only [GetValidatorChurnLimit.activeCountRem, hisa]
          cases GetValidatorChurnLimit.isActiveAt a.preset m₂ a.state idx
          · exact ih (idx + 1) acc (by omega)
          · exact ih (idx + 1) (acc + 1) (by omega)
      dsimp only [GetValidatorChurnLimit.activeCount]
      change GetValidatorChurnLimit.activeCountRem a.preset m₁ a.state 0 (GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a)) 0 =
        GetValidatorChurnLimit.activeCountRem a.preset m₂ a.state 0 (GetValidatorChurnLimit.validatorsCount m₂ (toChurnArgs a)) 0
      rw [← hvc_eq]; exact hr (GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a)) 0 0 (Nat.le_of_eq (Nat.zero_add _))
    have hq_eq : GetValidatorChurnLimit.churnLimitQuotient m₁ (toChurnArgs a) =
        GetValidatorChurnLimit.churnLimitQuotient m₂ (toChurnArgs a) := by
      apply CalleeHelper.u64At_eq_of_agree; intro j hj
      exact hagree' _ (Or.inr (Or.inr (CalleeHelper.within_config_field (toChurnArgs a) hfit_cfg GetValidatorChurnLimit.churnLimitQuotientOffset (by decide) j hj)))
    have hmin_eq : GetValidatorChurnLimit.minPerEpochChurnLimit m₁ (toChurnArgs a) =
        GetValidatorChurnLimit.minPerEpochChurnLimit m₂ (toChurnArgs a) := by
      apply CalleeHelper.u64At_eq_of_agree; intro j hj
      exact hagree' _ (Or.inr (Or.inr (CalleeHelper.within_config_field (toChurnArgs a) hfit_cfg GetValidatorChurnLimit.minPerEpochChurnLimitOffset (by decide) j hj)))
    rw [hloopS, hvc_eq, hact, hq_eq, hmin_eq]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project]; rw [hreads₁, hreads₂, hfullReads_eq]
    refine List.filter_congr fun p _ => ?_
    have him_eq : image e₁ p ↔ image e₂ p := by simp only [image, hpub.1, hpub.2.1]
    by_cases h1 : image e₁ p
    · have h2 : image e₂ p := him_eq.mp h1
      simp [h1, h2]
    · have h2 : ¬image e₂ p := mt him_eq.mpr h1
      simp [h1, h2]
  · dsimp only [project]; rw [hwrites₁, hwrites₂]
  · dsimp only [project]; rw [hcalls₁, hcalls₂]
  · dsimp only [project]; rw [hlen₁, hlen₂, hfullSteps_eq, hchurn_eq, hmax_eq]

/-! ## Concrete `nonVacuity` Witness -/

section Witness

private def wBase  : Addr := 0x80001000#64
private def wCBase : Addr := 0x80002000#64
private def wHi    : BitVec 20 := 1#20
private def wLo    : BitVec 12 := 0xff6#12
private def wSp    : Addr := 0x80010000#64
private def wRa    : Addr := 0x80004000#64

private def wArgs : Args where
  preset := .minimal
  state  := 0x80020000
  config := 0x80028000
  out    := 0x80030000

private def wCallerBytes : List (BitVec 8) :=
  (List.range 46).map (linkedByte wHi wLo)

private def wCalleeBytes : List (BitVec 8) :=
  (List.range 86).map (Lantern.RISCV64.lantern_get_validator_churn_limit.linkedByte .minimal)

private def wRefMem : Lantern.Reference.Memory := fun p =>
  let n := p.toNat
  if 0x80001000 ≤ n ∧ n < 0x80001000 + 46 then wCallerBytes[n - 0x80001000]!
  else if 0x80002000 ≤ n ∧ n < 0x80002000 + 86 then wCalleeBytes[n - 0x80002000]!
  else if n = wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal then 0xe8#8
  else if n = wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal + 1 then 0x1b#8
  else if n = wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset then 1#8
  else 0#8

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) :
    (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n' = k
    · simp [heq]
    · simp [heq]; exact ih (by omega)

private theorem fillZeros_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : k < base ∨ base + n ≤ k) :
    (fillZeros acc base n).get? k = acc.get? k := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : base + n' ≠ k := by omega
    simp [hne]; exact ih (by omega)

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
      simp; rw [show base + (i' + 1) = (base + 1) + i' by omega]
      exact ih (base + 1) i' (by simp at hi; omega)

private theorem fillBytes_get?_hit_sub (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hlo : base ≤ k) (hhi : k - base < bs.length) :
    (fillBytes acc base bs).get? k = some (bs[k - base]'hhi) := by
  have h := fillBytes_get?_hit acc base bs (k - base) hhi
  rwa [show base + (k - base) = k by omega] at h

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : base ≠ k := by simp at hk; omega
    simp [hne]; exact ih (base + 1) (by simp at hk; omega)

private theorem extMap_get?_insert_ne (m : Std.ExtHashMap Nat (BitVec 8)) (k k' : Nat) (v : BitVec 8)
    (hne : k ≠ k') : (m.insert k v).get? k' = m.get? k' := by
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  simp [hne]

private theorem extMap_get?_insert_eq (m : Std.ExtHashMap Nat (BitVec 8)) (k : Nat) (v : BitVec 8) :
    (m.insert k v).get? k = some v := by
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  simp

private def wSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  let m0 := fillZeros ∅ 0x80001000 48
  let m1 := fillZeros m0 0x80002000 88
  let m2 := fillZeros m1 0x8000ffd0 48
  let m3 := fillZeros m2 0x80020000 0x1be8
  let m4 := fillZeros m3 0x80028000 1928
  let m5 := fillZeros m4 0x80030000 8
  let m6 := (m5.insert (wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal) 0xe8#8).insert
    (wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal + 1) 0x1b#8
  let m7 := m6.insert (wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset) 1#8
  fillBytes (fillBytes m7 0x80001000 wCallerBytes) 0x80002000 wCalleeBytes

private def wCPU : CPU where
  pc := wBase
  regs := fun r =>
    if r = 1#5 then wRa
    else if r = 2#5 then wSp
    else if r = 10#5 then addr wArgs.state
    else if r = 11#5 then addr wArgs.config
    else if r = 12#5 then addr wArgs.out
    else 0#64
  mem := wRefMem

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wSailMem

private def wCanRead (p : Addr) (w : Nat) : Bool :=
  w == 1 &&
  (Within wBase.toNat 48 p ||
   Within wCBase.toNat 88 p ||
   Within (wSp.toNat - 48) 48 p ||
   Within wArgs.state (GetValidatorChurnLimit.beaconStateMinBytes .minimal) p ||
   Within wArgs.config GetValidatorChurnLimit.configSize p ||
   Within wArgs.out 8 p)

private def wCanWrite (p : Addr) (w : Nat) : Bool :=
  w == 1 &&
  (Within (wSp.toNat - 48) 48 p ||
   Within wArgs.out 8 p)

private def wEnv : Env where
  sail := wSail
  cpu := wCPU
  base := wBase
  textBytes := bytes0.size
  entryOffset := 0
  bound := 48
  calleeName := fun p => if p = wCBase then "lantern_get_validator_churn_limit" else ""
  view := StateAgrees wCanRead wSail wCPU
  board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
  placed := RAMWindow wBase (bytes0.size + 2) ∧ wBase.toNat % 4 = 0 ∧
    ∀ i < bytes0.size, wCPU.mem (wBase + BitVec.ofNat 64 i) = linkedByte wHi wLo i
  imageRead := ∀ p, Within wBase.toNat bytes0.size p → wCanRead p 1 = true
  canRead := wCanRead
  canWrite := wCanWrite
  execRun := SailDWalk wCanRead 0

private theorem wSail_board : ScalarBoard wSail :=
  scalarStateInit_board wCPU.pc wCPU.reg wSailMem

private theorem wSail_regs : RegistersAgree wSail wCPU :=
  scalarStateInit_regsAgree wCPU wSailMem

private theorem wSail_ram : RAMAgrees wCanRead wCPU.mem wSail := by
  intro p hp
  simp only [wCanRead, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with ⟨_, hp⟩
  have hwBase : wBase.toNat = 0x80001000 := rfl
  have hwCBase : wCBase.toNat = 0x80002000 := rfl
  have hwSp : wSp.toNat = 0x80010000 := rfl
  have hmin : GetValidatorChurnLimit.beaconStateMinBytes .minimal = 0x1be8 := rfl
  have hcfg : GetValidatorChurnLimit.configSize = 1928 := rfl
  have hvo : GetValidatorChurnLimit.validatorsOffset .minimal = 0x1128 := by decide
  have hcq : GetValidatorChurnLimit.churnLimitQuotientOffset = 160 := by decide
  have hn_caller : wCallerBytes.length = 46 := by simp [wCallerBytes]
  have hn_callee : wCalleeBytes.length = 86 := by simp [wCalleeBytes]
  change wSailMem.get? p.toNat = some (wRefMem p)
  dsimp only [wSailMem, wRefMem]
  rcases hp with ((((h | h) | h) | h) | h) | h
  · unfold Within at h; rw [hwBase] at h
    by_cases h46 : p.toNat < 0x80001000 + 46
    · have hi : p.toNat - 0x80001000 < 46 := by omega
      rw [fillBytes_get?_miss _ 0x80002000 _ _ (Or.inl (by omega))]
      rw [fillBytes_get?_hit_sub _ 0x80001000 wCallerBytes p.toNat h.1 (by rw [hn_caller]; exact hi)]
      have hc : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 46 := ⟨h.1, h46⟩
      rw [ite_eq_left hc, getElem!_pos _ _ (by rw [hn_caller]; exact hi)]
    · have h48 : 0x80001000 + 46 ≤ p.toNat ∧ p.toNat < 0x80001000 + 48 := by omega
      rw [fillBytes_get?_miss _ 0x80002000 _ _ (Or.inl (by omega)),
          fillBytes_get?_miss _ 0x80001000 _ _ (Or.inr (by rw [hn_caller]; omega))]
      have hn1 : wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset ≠ p.toNat := by dsimp [wArgs]; omega
      have hn2 : wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal + 1 ≠ p.toNat := by dsimp [wArgs]; omega
      have hn3 : wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal ≠ p.toNat := by dsimp [wArgs]; omega
      rw [extMap_get?_insert_ne _ _ _ _ hn1, extMap_get?_insert_ne _ _ _ _ hn2, extMap_get?_insert_ne _ _ _ _ hn3]
      rw [fillZeros_get?_miss _ 0x80030000 _ _ (Or.inl (by omega)),
          fillZeros_get?_miss _ 0x80028000 _ _ (Or.inl (by omega)),
          fillZeros_get?_miss _ 0x80020000 _ _ (Or.inl (by omega)),
          fillZeros_get?_miss _ 0x8000ffd0 _ _ (Or.inl (by omega)),
          fillZeros_get?_miss _ 0x80002000 _ _ (Or.inl (by omega)),
          fillZeros_get?_hit _ 0x80001000 _ _ (by omega)]
      have hif : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 46) := by omega
      have hif2 : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 86) := by omega
      rw [ite_eq_right hif, ite_eq_right hif2, ite_eq_right hn3.symm, ite_eq_right hn2.symm, ite_eq_right hn1.symm]
  · unfold Within at h; rw [hwCBase] at h
    by_cases h86 : p.toNat < 0x80002000 + 86
    · have hi : p.toNat - 0x80002000 < 86 := by omega
      rw [fillBytes_get?_hit_sub _ 0x80002000 wCalleeBytes p.toNat h.1 (by rw [hn_callee]; exact hi)]
      have hnotc : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 46) := by omega
      have hinc : 0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 86 := ⟨h.1, h86⟩
      rw [ite_eq_right hnotc, ite_eq_left hinc, getElem!_pos _ _ (by rw [hn_callee]; exact hi)]
    · have h88 : 0x80002000 + 86 ≤ p.toNat ∧ p.toNat < 0x80002000 + 88 := by omega
      rw [fillBytes_get?_miss _ 0x80002000 _ _ (Or.inr (by rw [hn_callee]; omega)),
          fillBytes_get?_miss _ 0x80001000 _ _ (Or.inr (by rw [hn_caller]; omega))]
      have hn1 : wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset ≠ p.toNat := by dsimp [wArgs]; omega
      have hn2 : wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal + 1 ≠ p.toNat := by dsimp [wArgs]; omega
      have hn3 : wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal ≠ p.toNat := by dsimp [wArgs]; omega
      rw [extMap_get?_insert_ne _ _ _ _ hn1, extMap_get?_insert_ne _ _ _ _ hn2, extMap_get?_insert_ne _ _ _ _ hn3]
      rw [fillZeros_get?_miss _ 0x80030000 _ _ (Or.inl (by omega)),
          fillZeros_get?_miss _ 0x80028000 _ _ (Or.inl (by omega)),
          fillZeros_get?_miss _ 0x80020000 _ _ (Or.inl (by omega)),
          fillZeros_get?_miss _ 0x8000ffd0 _ _ (Or.inl (by omega)),
          fillZeros_get?_hit _ 0x80002000 _ _ (by omega)]
      have hif : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 46) := by omega
      have hif2 : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 86) := by omega
      rw [ite_eq_right hif, ite_eq_right hif2, ite_eq_right hn3.symm, ite_eq_right hn2.symm, ite_eq_right hn1.symm]
  · unfold Within at h; rw [hwSp] at h
    rw [fillBytes_get?_miss _ 0x80002000 _ _ (Or.inr (by rw [hn_callee]; omega)),
        fillBytes_get?_miss _ 0x80001000 _ _ (Or.inr (by rw [hn_caller]; omega))]
    have hn1 : wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset ≠ p.toNat := by dsimp [wArgs]; omega
    have hn2 : wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal + 1 ≠ p.toNat := by dsimp [wArgs]; omega
    have hn3 : wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal ≠ p.toNat := by dsimp [wArgs]; omega
    rw [extMap_get?_insert_ne _ _ _ _ hn1, extMap_get?_insert_ne _ _ _ _ hn2, extMap_get?_insert_ne _ _ _ _ hn3]
    rw [fillZeros_get?_miss _ 0x80030000 _ _ (Or.inl (by omega)),
        fillZeros_get?_miss _ 0x80028000 _ _ (Or.inl (by omega)),
        fillZeros_get?_miss _ 0x80020000 _ _ (Or.inl (by omega)),
        fillZeros_get?_hit _ 0x8000ffd0 _ _ (by omega)]
    have hif : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 46) := by omega
    have hif2 : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 86) := by omega
    rw [ite_eq_right hif, ite_eq_right hif2, ite_eq_right hn3.symm, ite_eq_right hn2.symm, ite_eq_right hn1.symm]
  · unfold Within at h; rw [hmin] at h
    rw [fillBytes_get?_miss _ 0x80002000 _ _ (Or.inr (by rw [hn_callee]; dsimp [wArgs] at h; omega)),
        fillBytes_get?_miss _ 0x80001000 _ _ (Or.inr (by rw [hn_caller]; dsimp [wArgs] at h; omega))]
    have hn1 : wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset ≠ p.toNat := by dsimp [wArgs] at h ⊢; omega
    have hif : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 46) := by dsimp [wArgs] at h; omega
    have hif2 : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 86) := by dsimp [wArgs] at h; omega
    rw [extMap_get?_insert_ne _ _ _ _ hn1, ite_eq_right hif, ite_eq_right hif2]
    by_cases he3 : wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal = p.toNat
    · have hn2 : wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal + 1 ≠ p.toNat := by omega
      rw [extMap_get?_insert_ne _ _ _ _ hn2, he3, extMap_get?_insert_eq, ite_eq_left rfl]
    · by_cases he2 : wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal + 1 = p.toNat
      · rw [he2, extMap_get?_insert_eq, ite_eq_right (Ne.symm he3), ite_eq_left rfl]
      · rw [extMap_get?_insert_ne _ _ _ _ he2, extMap_get?_insert_ne _ _ _ _ he3,
            ite_eq_right (Ne.symm he3), ite_eq_right (Ne.symm he2), ite_eq_right hn1.symm]
        rw [fillZeros_get?_miss _ 0x80030000 _ _ (Or.inl (by dsimp [wArgs] at h; omega)),
            fillZeros_get?_miss _ 0x80028000 _ _ (Or.inl (by dsimp [wArgs] at h; omega)),
            fillZeros_get?_hit _ 0x80020000 _ _ (by dsimp [wArgs] at h; omega)]
  · unfold Within at h; rw [hcfg] at h
    rw [fillBytes_get?_miss _ 0x80002000 _ _ (Or.inr (by rw [hn_callee]; dsimp [wArgs] at h; omega)),
        fillBytes_get?_miss _ 0x80001000 _ _ (Or.inr (by rw [hn_caller]; dsimp [wArgs] at h; omega))]
    have hif : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 46) := by dsimp [wArgs] at h; omega
    have hif2 : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 86) := by dsimp [wArgs] at h; omega
    have hn2 : wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal + 1 ≠ p.toNat := by dsimp [wArgs] at h ⊢; omega
    have hn3 : wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal ≠ p.toNat := by dsimp [wArgs] at h ⊢; omega
    rw [ite_eq_right hif, ite_eq_right hif2]
    by_cases he1 : wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset = p.toNat
    · rw [he1, extMap_get?_insert_eq, ite_eq_right hn3.symm, ite_eq_right hn2.symm, ite_eq_left rfl]
    · rw [extMap_get?_insert_ne _ _ _ _ he1, extMap_get?_insert_ne _ _ _ _ hn2, extMap_get?_insert_ne _ _ _ _ hn3,
          ite_eq_right hn3.symm, ite_eq_right hn2.symm, ite_eq_right (Ne.symm he1)]
      rw [fillZeros_get?_miss _ 0x80030000 _ _ (Or.inl (by dsimp [wArgs] at h; omega)),
            fillZeros_get?_hit _ 0x80028000 _ _ (by dsimp [wArgs] at h; omega)]
  · unfold Within at h
    rw [fillBytes_get?_miss _ 0x80002000 _ _ (Or.inr (by rw [hn_callee]; dsimp [wArgs] at h; omega)),
        fillBytes_get?_miss _ 0x80001000 _ _ (Or.inr (by rw [hn_caller]; dsimp [wArgs] at h; omega))]
    have hn1 : wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset ≠ p.toNat := by dsimp [wArgs] at h ⊢; omega
    have hn2 : wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal + 1 ≠ p.toNat := by dsimp [wArgs] at h ⊢; omega
    have hn3 : wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal ≠ p.toNat := by dsimp [wArgs] at h ⊢; omega
    have hif : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 46) := by dsimp [wArgs] at h; omega
    have hif2 : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 86) := by dsimp [wArgs] at h; omega
    rw [extMap_get?_insert_ne _ _ _ _ hn1, extMap_get?_insert_ne _ _ _ _ hn2, extMap_get?_insert_ne _ _ _ _ hn3,
        ite_eq_right hif, ite_eq_right hif2, ite_eq_right hn3.symm, ite_eq_right hn2.symm, ite_eq_right hn1.symm]
    exact fillZeros_get?_hit _ 0x80030000 _ _ (by dsimp [wArgs] at h; omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hvpart : GetValidatorChurnLimit.validatorsPartOffset wRefMem (toChurnArgs wArgs) = 0x1be8 := by
    unfold GetValidatorChurnLimit.validatorsPartOffset GetValidatorChurnLimit.validatorsPartOffsetAt
      Lantern.Reference.u64At Lantern.Reference.readLE Lantern.Reference.byteAt
    decide
  have hvcnt : GetValidatorChurnLimit.validatorsCount wRefMem (toChurnArgs wArgs) = 0 := by
    unfold GetValidatorChurnLimit.validatorsCount GetValidatorChurnLimit.validatorsCountAt
      Lantern.Reference.u64At Lantern.Reference.readLE Lantern.Reference.byteAt
    decide
  have hquot : GetValidatorChurnLimit.churnLimitQuotient wRefMem (toChurnArgs wArgs) = 1 := by
    unfold GetValidatorChurnLimit.churnLimitQuotient Lantern.Reference.u64At
      Lantern.Reference.readLE Lantern.Reference.byteAt
    decide
  have hEnt : spec.entry wRefMem wArgs := by
    refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, by decide, by unfold Fits; decide, ?_,
      by decide, by unfold Fits; decide, ?_, ?_, ?_⟩
    · rw [hvpart]
    · rw [hvpart]; decide
    · rw [hvpart, hvcnt]; unfold Fits; decide
    · rw [hquot]; decide
    · unfold Apart; dsimp only [toChurnArgs, wArgs, GetValidatorChurnLimit.beaconStateMinBytes]; omega
    · rw [hvpart, hvcnt]; unfold Apart; dsimp only [toChurnArgs, wArgs, GetValidatorChurnLimit.beaconStateMinBytes]; omega
    · unfold Apart; dsimp only [toChurnArgs, wArgs, GetValidatorChurnLimit.configSize]; omega
  have hBoardW : wEnv.board := by
    refine ⟨wSail_board, fun q hq => ?_⟩
    simp only [wCanRead, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq
    rcases hq with ⟨_, hq⟩
    have hwb : wBase.toNat = 0x80001000 := rfl
    have hwcb : wCBase.toNat = 0x80002000 := rfl
    have hwsp : wSp.toNat = 0x80010000 := rfl
    have hbs : GetValidatorChurnLimit.beaconStateMinBytes .minimal = 0x1be8 := rfl
    have hcs : GetValidatorChurnLimit.configSize = 1928 := rfl
    unfold Within wArgs at hq
    dsimp only [wEnv] at hq
    rw [hwb, hwcb, hwsp, hbs, hcs] at hq
    rcases hq with ((((hq | hq) | hq) | hq) | hq) | hq <;> exact ⟨by omega, by omega⟩
  have hViewW : wEnv.view := ⟨wSail_regs, wSail_ram⟩
  have hPlacedW : RAMWindow wEnv.base (bytes0.size + 2) ∧ wEnv.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, wEnv.cpu.mem (wEnv.base + BitVec.ofNat 64 i) = linkedByte wHi wLo i := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hi' : i < 46 := hi
    have hlo : 0x80001000 ≤ (wBase + BitVec.ofNat 64 i).toNat := by
      rw [BitVec.toNat_add, show wBase.toNat = 0x80001000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    have hhi : (wBase + BitVec.ofNat 64 i).toNat < 0x80001000 + 46 := by
      rw [BitVec.toNat_add, show wBase.toNat = 0x80001000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    have hsub : (wBase + BitVec.ofNat 64 i).toNat - 0x80001000 = i := by
      rw [BitVec.toNat_add, show wBase.toNat = 0x80001000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]; omega
    dsimp only [wEnv, wCPU, wRefMem]
    rw [ite_eq_left ⟨hlo, hhi⟩, hsub]
    simp [wCallerBytes, hi']
  have hImgReadW : ∀ p, Within wEnv.base.toNat bytes0.size p → wEnv.canRead p 1 = true := by
    intro p hp
    simp only [wEnv, wCanRead, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨trivial, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_))))⟩
    unfold Within at hp ⊢; have : bytes0.size = 46 := rfl; have hwb : wBase.toNat = 0x80001000 := rfl; dsimp only [wEnv] at hp ⊢; rw [hwb] at hp ⊢; omega
  have hCPlacedW : Lantern.RISCV64.lantern_get_validator_churn_limit.CodePlaced .minimal wCBase wEnv.cpu.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hsz : Lantern.RISCV64.lantern_get_validator_churn_limit.presetTextBytes .minimal = 86 := by decide
    have hi' : i < 86 := hsz ▸ hi
    have hnat : (wCBase + BitVec.ofNat 64 i).toNat = 0x80002000 + i := by
      rw [BitVec.toNat_add, show wCBase.toNat = 0x80002000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80002000 + i < 2 ^ 64)]
    have hnot1 : ¬(0x80001000 ≤ (wCBase + BitVec.ofNat 64 i).toNat ∧ (wCBase + BitVec.ofNat 64 i).toNat < 0x80001000 + 46) := by
      rw [hnat]; omega
    have h2 : 0x80002000 ≤ (wCBase + BitVec.ofNat 64 i).toNat ∧ (wCBase + BitVec.ofNat 64 i).toNat < 0x80002000 + 86 := by
      rw [hnat]; omega
    dsimp only [wEnv, wCPU, wRefMem]
    rw [ite_eq_right hnot1, ite_eq_left h2, hnat, show 0x80002000 + i - 0x80002000 = i by omega]
    simp [wCalleeBytes, hi']
  have hv0 : ⟨none, .minimal, some .phase0, 1⟩ ∈ Lantern.Models.RISCV64.lantern_get_validator_churn_limit.variants := by decide
  have hImgW : HasImage wEnv .minimal := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, wCBase, wHi, wLo, rfl, by decide, by decide, rfl,
      by decide, by decide, hCPlacedW, fun p hp => ?_⟩
    unfold Within at hp; have hft : Lantern.RISCV64.lantern_get_validator_churn_limit.fetchTextBytes .minimal = 88 := by decide
    rw [hft] at hp
    have hwcb : wCBase.toNat = 0x80002000 := rfl
    rw [hwcb] at hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [wEnv, wCanRead, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨trivial, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hp.1, hp.2⟩))))⟩
    · simp only [Contract.stack, wEnv, wCPU, wSp]; change ¬(0x80010000 - 48 ≤ p.toNat ∧ p.toNat < 0x80010000); omega
    · simp only [Contract.image, Within, wEnv, wBase]; have : bytes0.size = 46 := rfl; change ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + bytes0.size); omega
    · intro hcw
      simp only [wEnv, wCanWrite, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcw
      rcases hcw with ⟨_, hcw | hcw⟩
      · change Within (0x80010000 - 48) 48 p at hcw; unfold Within at hcw; omega
      · change Within 0x80030000 8 p at hcw; unfold Within at hcw; omega
  refine ⟨wEnv, wRefMem, wArgs, hEnt, ⟨⟨⟨_, hv0, hImgW⟩, ?_⟩, ⟨_, hv0, rfl, hImgW⟩⟩⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, GetValidatorActivationChurnLimit.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wArgs, GetValidatorActivationChurnLimit.argsList, addr]
  · intro x hx
    simp only [GetValidatorActivationChurnLimit.argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro p hp
    have hwsp : (wCPU.reg 2).toNat = 0x80010000 := rfl
    simp only [Contract.stack, wEnv] at hp
    rw [hwsp] at hp
    have hsz : bytes0.size = 46 := rfl
    have hwb : wBase.toNat = 0x80001000 := rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [Contract.image, Within, wEnv]; rw [hwb, hsz]; omega
    · change ¬(Within wArgs.state (GetValidatorChurnLimit.beaconStateMinBytes .minimal) p ∨
        Within (wArgs.state + GetValidatorChurnLimit.validatorsPartOffset wRefMem (toChurnArgs wArgs))
          (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount wRefMem (toChurnArgs wArgs)) p ∨
        Within wArgs.config GetValidatorChurnLimit.configSize p)
      rw [hvpart, hvcnt]
      unfold Within; dsimp only [wArgs]
      have hbs : GetValidatorChurnLimit.beaconStateMinBytes .minimal = 0x1be8 := rfl
      have hcs : GetValidatorChurnLimit.configSize = 1928 := rfl
      rw [hbs, hcs]; omega
    · change ¬Within wArgs.out 8 p
      unfold Within; dsimp only [wArgs]; omega
  · intro p hw him
    change Within wArgs.out 8 p at hw
    simp only [Contract.image, Within, wEnv, wBase] at him
    have : bytes0.size = 46 := rfl
    have hwb : (0x80001000#64 : Addr).toNat = 0x80001000 := rfl
    unfold Within at hw; dsimp only [wArgs] at hw; rw [hwb] at him; omega
  · intro p hp
    simp only [Contract.stack, wEnv, wCPU, wSp] at hp
    refine ⟨?_, ?_⟩
    · simp only [wEnv, wCanRead, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨trivial, Or.inl (Or.inl (Or.inl (Or.inr hp)))⟩
    · simp only [wEnv, wCanWrite, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨trivial, Or.inl hp⟩
  · intro p hp
    simp only [wEnv, wCanRead, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    change Within wArgs.state (GetValidatorChurnLimit.beaconStateMinBytes .minimal) p ∨
      Within (wArgs.state + GetValidatorChurnLimit.validatorsPartOffset wRefMem (toChurnArgs wArgs))
        (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount wRefMem (toChurnArgs wArgs)) p ∨
      Within wArgs.config GetValidatorChurnLimit.configSize p at hp
    rw [hvpart, hvcnt] at hp
    rcases hp with hp | hp | hp
    · exact ⟨trivial, Or.inl (Or.inl (Or.inr hp))⟩
    · unfold Within at hp; omega
    · exact ⟨trivial, Or.inl (Or.inr hp)⟩
  · intro p hp
    change Within wArgs.out 8 p at hp
    refine ⟨?_, ?_⟩
    · simp only [wEnv, wCanRead, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨trivial, Or.inr hp⟩
    · simp only [wEnv, wCanWrite, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨trivial, Or.inr hp⟩

end Witness

end Lantern.Proofs.RISCV64.lantern_get_validator_activation_churn_limit

namespace Lantern.RISCV64.lantern_get_validator_activation_churn_limit

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetValidatorActivationChurnLimit.Args :=
  Lantern.Proofs.RISCV64.lantern_get_validator_activation_churn_limit.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.GetValidatorActivationChurnLimit.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_get_validator_activation_churn_limit.stepBound

theorem equal :
    Lantern.Reference.GetValidatorActivationChurnLimit.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_get_validator_activation_churn_limit.equal

theorem publicTrace :
    Lantern.Reference.GetValidatorActivationChurnLimit.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_get_validator_activation_churn_limit.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.GetValidatorActivationChurnLimit.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_get_validator_activation_churn_limit.nonVacuity

end Lantern.RISCV64.lantern_get_validator_activation_churn_limit

end