import LanternReference.HasEth1WithdrawalCredential
import LanternReference.IsCompoundingWithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternReference.HasExecutionWithdrawalCredential
import LanternModels.RISCV64.lantern_has_eth1_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_has_compounding_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_has_execution_withdrawal_credentialImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_has_eth1_withdrawal_credential.Equal
import LanternProofs.RISCV64.lantern_has_compounding_withdrawal_credential.Equal

/-!
# Equality Proof: `lantern_has_execution_withdrawal_credential` on RISC-V (LP64D)

Genuine Sail-based formal verification for `lantern_has_execution_withdrawal_credential`
across `electra..gloas` (`bytes0`, 56 bytes, `R_RISCV_CALL_PLT` to
`lantern_has_eth1_withdrawal_credential` at `+0xa` and to
`lantern_has_compounding_withdrawal_credential` at `+0x1c`).
Zero `sorry`, zero axioms, zero `bv_decide`, zero `native_decide`.
-/

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_has_execution_withdrawal_credential
open Lantern.Reference
open Lantern.Reference.HasExecutionWithdrawalCredential
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData

private abbrev C1Bytes :=
  Lantern.Models.RISCV64.lantern_has_eth1_withdrawal_credential.bytes0
private abbrev C2Bytes :=
  Lantern.Models.RISCV64.lantern_has_compounding_withdrawal_credential.bytes0
private abbrev C3Bytes :=
  Lantern.Models.RISCV64.lantern_is_compounding_withdrawal_credential.bytes0

def argsList (a : Args) : List Nat := [a.validator, a.out]

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 21 else 36

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| 0x00000097#32

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| 0x000080e7#32

def linkedByte (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12) (i : Nat) :
    BitVec 8 :=
  if 10 ≤ i ∧ i < 14 then (auipcWord hi1).extractLsb' (8 * (i - 10)) 8
  else if 14 ≤ i ∧ i < 18 then (jalrWord lo1).extractLsb' (8 * (i - 14)) 8
  else if 20 ≤ i ∧ i < 24 then (0x00029b63#32 : BitVec 32).extractLsb' (8 * (i - 20)) 8
  else if 28 ≤ i ∧ i < 32 then (auipcWord hi2).extractLsb' (8 * (i - 28)) 8
  else if 32 ≤ i ∧ i < 36 then (jalrWord lo2).extractLsb' (8 * (i - 32)) 8
  else bytes0[i]!.toBitVec

private abbrev inst_addi16sp_sub : instruction := .Make_instruction_C (.C_ADDI16SP 61#6)
private abbrev inst_sdsp_4_1 : instruction := .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5))
private abbrev inst_sdsp_0_10 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5))
private abbrev inst_sdsp_1_11 : instruction := .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5))
private abbrev inst_addi4spn : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 4#8))
private abbrev inst_auipc (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
private abbrev inst_jalr (lo : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
private abbrev inst_ldsp_t0 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 5#5))
private abbrev inst_bne : instruction := .Make_instruction_B (.BTYPE (22#13, .Regidx 0#5, .Regidx 5#5, .BNE))
private abbrev inst_ldsp_a0 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5))
private abbrev inst_ldsp_a1 : instruction := .Make_instruction_C (.C_LDSP (1#6, .Regidx 11#5))
private abbrev inst_ldsp_ra : instruction := .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5))
private abbrev inst_addi16sp_add : instruction := .Make_instruction_C (.C_ADDI16SP 3#6)
private abbrev inst_jr_ra : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev inst_sd_t0_a1 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8))
private abbrev inst_li_a0 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))

private abbrev e1Inst0 : instruction := .Make_instruction_L (.LOAD (0x030#12, .Regidx 10#5, .Regidx 12#5, true, 1))
private abbrev e1Inst1 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 12#5))
private abbrev e1Inst2 : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 12#5, .SLTIU))
private abbrev e1Inst3 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev e1Inst4 : instruction := inst_li_a0
private abbrev e1Inst5 : instruction := inst_jr_ra

def store64Mem (m : Lantern.Reference.Memory) (a v : BitVec 64) : Lantern.Reference.Memory :=
  fun p =>
    if p = a + 7#64 then v.extractLsb' 56 8
    else if p = a + 6#64 then v.extractLsb' 48 8
    else if p = a + 5#64 then v.extractLsb' 40 8
    else if p = a + 4#64 then v.extractLsb' 32 8
    else if p = a + 3#64 then v.extractLsb' 24 8
    else if p = a + 2#64 then v.extractLsb' 16 8
    else if p = a + 1#64 then v.extractLsb' 8 8
    else if p = a then v.extractLsb' 0 8
    else m p

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5)) => [⟨true, s.reg 2#5 + 32#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5)) => [⟨true, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5)) => [⟨true, s.reg 2#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 5#5)) => [⟨false, s.reg 2#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5)) => [⟨false, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 11#5)) => [⟨false, s.reg 2#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5)) => [⟨false, s.reg 2#5 + 32#64, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8)) => [⟨true, s.reg 11#5, 8⟩]
  | .Make_instruction_L (.LOAD (0x030#12, .Regidx 10#5, .Regidx 12#5, true, 1)) =>
      [⟨false, s.reg 10#5 + 48#64, 1⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) => [⟨true, s.reg 11#5, 8⟩]
  | i => Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt s i

def targetAt (s : CPU) : instruction → Option Addr := Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt s

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP 61#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (((61#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))
  | .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 32#64) (s.reg 1#5) }
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5) (s.reg 10#5) }
  | .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 8#64) (s.reg 11#5) }
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 4#8)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 16#64)
  | .Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)) =>
      { cpuPut s 1#5 (cpuAdvance s 4).pc with
        pc := Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1 }
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (read64Mem s.mem (s.reg 2#5 + 16#64))
  | .Make_instruction_B (.BTYPE (22#13, .Regidx 0#5, .Regidx 5#5, .BNE)) =>
      { s with pc := if s.reg 5#5 ≠ 0#64 then s.pc + (22#13 : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 (read64Mem s.mem (s.reg 2#5))
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 2#5 + 8#64))
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5)) =>
      cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 32#64))
  | .Make_instruction_C (.C_ADDI16SP 3#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (((3#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 5#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_L (.LOAD (0x030#12, .Regidx 10#5, .Regidx 12#5, true, 1)) =>
      cpuPut (cpuAdvance s 4) 12#5 ((s.mem (s.reg 10#5 + 48#64)).zeroExtend 64)
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 + 0xffffffffffffffff#64)
  | .Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 12#5, .SLTIU)) =>
      cpuPut (cpuAdvance s 4) 12#5 (if (s.reg 12#5).toNat < 1 then 1#64 else 0#64)
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) }
  | i => Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s i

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
      simp [isRet, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₁; split at hRet₁ <;> cases hRet₁ <;> simp [isCall, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₂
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
      simp [isRet, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₁; split at hRet₁ <;> cases hRet₁ <;> simp [isCall, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₂
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isCall, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₁; split at hCall₁ <;> cases hCall₁ <;> simp [isRet, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isCall, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₁; split at hCall₁ <;> cases hCall₁ <;> simp [isRet, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₂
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
  ∃ c1Base c2Base c3Base : Addr,
    ∃ hi1 hi2 hi3 : BitVec 20, ∃ lo1 lo2 lo3 : BitVec 12,
      relocations0 = [
        ⟨0xa, "lantern_has_eth1_withdrawal_credential", "R_RISCV_CALL_PLT"⟩,
        ⟨0x14, ".local+0x2a", "R_RISCV_BRANCH"⟩,
        ⟨0x1c, "lantern_has_compounding_withdrawal_credential", "R_RISCV_CALL_PLT"⟩
      ] ∧
      e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential" ∧
      e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential" ∧
      e.calleeName c3Base = "lantern_is_compounding_withdrawal_credential" ∧
      (e.base + 10#64 + (hi1.signExtend 64 <<< 12)) + lo1.signExtend 64 = c1Base ∧
      (e.base + 28#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = c2Base ∧
      (c2Base + 8#64 + (hi3.signExtend 64 <<< 12)) + lo3.signExtend 64 = c3Base ∧
      e.placed = (RAMWindow e.base 56 ∧ e.base.toNat % 4 = 0 ∧
        ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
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

private theorem dec_addi16sp_sub (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7179#16).run s = .ok inst_addi16sp_sub s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_addi16sp_sub
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sdsp_4_1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xf006#16).run s = .ok inst_sdsp_4_1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_sdsp_4_1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sdsp_0_10 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe02a#16).run s = .ok inst_sdsp_0_10 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_sdsp_0_10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sdsp_1_11 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe42e#16).run s = .ok inst_sdsp_1_11 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_sdsp_1_11
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_addi4spn (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x080c#16).run s = .ok inst_addi4spn s := by
  unfold ext_decode_compressed encdec_compressed_backwards encdec_creg_backwards inst_addi4spn
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ldsp_t0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x62c2#16).run s = .ok inst_ldsp_t0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ldsp_t0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bne (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00029b63#32).run s = .ok inst_bne s := by
  unfold ext_decode encdec_backwards encdec_bop_backwards inst_bne
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_dec_reg, Sail.BitVec.extractLsb, BitVec.extractLsb,
    show BitVec.extractLsb' 12 (14 - 12 + 1) (0x00029b63#32 : BitVec 32) = 1#3 from rfl,
    ite_false, ite_true]
  congr

private theorem dec_ldsp_a0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6502#16).run s = .ok inst_ldsp_a0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ldsp_a0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ldsp_a1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x65a2#16).run s = .ok inst_ldsp_a1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ldsp_a1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ldsp_ra (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7082#16).run s = .ok inst_ldsp_ra s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ldsp_ra
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_addi16sp_add (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6145#16).run s = .ok inst_addi16sp_add s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_addi16sp_add
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_jr_ra (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok inst_jr_ra s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_jr_ra
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd_t0_a1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x0055b023#32).run s = .ok inst_sd_t0_a1 s := by
  unfold ext_decode encdec_backwards inst_sd_t0_a1
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_dec_reg, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec_li_a0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok inst_li_a0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_li_a0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem e1Dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x03054603#32).run s = .ok e1Inst0 s := by
  unfold ext_decode encdec_backwards e1Inst0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_dec_reg, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem e1Dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x167d#16).run s = .ok e1Inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards e1Inst1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem e1Dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00163613#32).run s = .ok e1Inst2 s := by
  unfold ext_decode encdec_backwards e1Inst2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_dec_reg, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem e1Dec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe190#16).run s = .ok e1Inst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards e1Inst3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

/-! ## Helper Lemmas -/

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


private theorem read16_linked (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (off : Nat) (hoff : off + 1 < 56)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((linkedByte hi1 lo1 hi2 lo2 (off + 1)).append (linkedByte hi1 lo1 hi2 lo2 off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

private theorem read32_linked (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (off : Nat) (hoff : off + 3 < 56)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((linkedByte hi1 lo1 hi2 lo2 (off + 3)).append (linkedByte hi1 lo1 hi2 lo2 (off + 2))).append
        (linkedByte hi1 lo1 hi2 lo2 (off + 1))).append (linkedByte hi1 lo1 hi2 lo2 off)) := by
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
  simp [store64Mem, h0, h1, h2, h3, h4, h5, h6, h7]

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
  simp [store64Mem] <;> omega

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

/-! ## Caller Step Proofs (`bytes0`, 56 bytes) -/

private theorem step_addi16sp_sub {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some inst_addi16sp_sub) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_addi16sp_sub) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc, BitVec.add_zero]; omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 0) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 0) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_zero]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + j < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x7179#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 0 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x7179#16 : BitVec 16) = true := by decide
  let exp0 : instruction := .Make_instruction_I (.ITYPE ((61#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported inst_addi16sp_sub).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp0) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp0]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((61#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst_addi16sp_sub exp0 2#5
      (s.reg 2#5 + (((61#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x7179#16 hw16 hrvc inst_addi16sp_sub (dec_addi16sp_sub m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_sdsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 56) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (src : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (off12, .Regidx src, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + off12.signExtend 64) (s.reg src) })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src 2#5 off12 hWin hAlign hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 hw16val hw16 hrvc inst hdec hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp
    rw [hagree'.ram p hp]
    rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_sdsp_4_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 2)
    (hWin : RAMWindow (s.reg 2#5 + 32#64) 8) (hAlign : (s.reg 2#5 + 32#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst_sdsp_4_1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_sdsp_4_1) := by
  have ha32 : (32#12 : BitVec 12).signExtend 64 = 32#64 := rfl
  have hw16 : readValue s.mem s.pc 2 = 0xf006#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 2 (by decide) hCode]; simp [linkedByte]; decide
  exact step_sdsp_gen m s base 2 (by decide) (by decide) 0xf006#16 inst_sdsp_4_1 1#5 32#12
    (dec_sdsp_4_1 m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha32])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha32]) (by rwa [ha32])

private theorem step_sdsp_0_10 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 4)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst_sdsp_0_10) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_sdsp_0_10) := by
  have ha0 : s.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 2#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hw16 : readValue s.mem s.pc 2 = 0xe02a#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 4 (by decide) hCode]; simp [linkedByte]; decide
  exact step_sdsp_gen m s base 4 (by decide) (by decide) 0xe02a#16 inst_sdsp_0_10 10#5 0#12
    (dec_sdsp_0_10 m hBoard) hw16 (by decide) rfl (by simp [cpuStep])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha0]) (by rwa [ha0])

private theorem step_sdsp_1_11 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 6)
    (hWin : RAMWindow (s.reg 2#5 + 8#64) 8) (hAlign : (s.reg 2#5 + 8#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst_sdsp_1_11) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_sdsp_1_11) := by
  have ha8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  have hw16 : readValue s.mem s.pc 2 = 0xe42e#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 6 (by decide) hCode]; simp [linkedByte]; decide
  exact step_sdsp_gen m s base 6 (by decide) (by decide) 0xe42e#16 inst_sdsp_1_11 11#5 8#12
    (dec_sdsp_1_11 m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha8])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha8]) (by rwa [ha8])

private theorem step_addi4spn {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 8) :
    ∃ m', stepScalar.run m = .ok (some inst_addi4spn) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_addi4spn) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 8 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 8) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 8) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (8 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x080c#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 8 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x080c#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_I (.ITYPE (16#12, .Regidx 2#5, .Regidx 11#5, .ADDI))
  have hexpand : (executeSupported inst_addi4spn).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 16#12 2#5 11#5 .ADDI
  dsimp only at hexec
  have ha16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  rw [ha16] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst_addi4spn exp 11#5 (s.reg 2#5 + 16#64) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x080c#16 hw16 hrvc inst_addi4spn (dec_addi4spn m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_auipc {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off + 4 ≤ 56) (hoff2 : off % 2 = 0)
    (hi : BitVec 20) (hw32 : readValue s.mem s.pc 4 = auipcWord hi)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (inst_auipc hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (inst_auipc hi)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#5 hi
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 (inst_auipc hi) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off + 2 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (off + 2 + j) < 2 ^ 64)]
      omega)
    (auipcWord hi) hw32 hnrvc (inst_auipc hi) (dec_auipc m hBoard hi) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off + 4 ≤ 56) (hoff2 : off % 2 = 0)
    (lo : BitVec 12) (hw32 : readValue s.mem s.pc 4 = jalrWord lo)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hTargetMod : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (inst_jalr lo)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (inst_jalr lo)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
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
        Nat.mod_eq_of_lt (by omega : off + 2 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (off + 2 + j) < 2 ^ 64)]
      omega)
    (jalrWord lo) hw32 hnrvc (inst_jalr lo) (dec_jalr m hBoard lo) hret
  have hMask : Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 =
      s.reg 1#5 + lo.signExtend 64 := sail_update_even _ hTargetMod
  have hagree'' : StateAgrees canRead m' (cpuStep s (inst_jalr lo)) := by
    simpa [cpuStep, hMask] using hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_ldsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 56) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (rd : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + off12.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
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
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rwa [hCpuStep]
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_ldsp_t0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 18)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 16#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst_ldsp_t0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_ldsp_t0) := by
  have ha16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  have hw16 : readValue s.mem s.pc 2 = 0x62c2#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 18 (by decide) hCode]; simp [linkedByte]; decide
  exact step_ldsp_gen m s base 18 (by decide) (by decide) 0x62c2#16 inst_ldsp_t0 5#5 16#12
    (dec_ldsp_t0 m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha16])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha16]) (by rwa [ha16]) (by rwa [ha16])

private theorem step_bne {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 20) :
    ∃ m', stepScalar.run m = .ok (some inst_bne) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_bne) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 20 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 20 < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by
    simpa only [← hPc] using hPlaced.offset (k := 20) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 20 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (20 + j) < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = 0x00029b63#32 := by
    rw [hPc, read32_linked s base hi1 lo1 hi2 lo2 20 (by decide) hCode]; simp [linkedByte]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 20 (by decide) hCode]; simp [linkedByte]; decide
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have h0 : s.reg 0#5 = 0#64 := rfl
  have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) hboardNext
    5#5 0#5 22#13 (by decide) hm2
  have hexec' : (executeSupported inst_bne).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if decide (s.reg 5#5 ≠ 0#64) then setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.pc + (22#13 : BitVec 13).signExtend 64)
         else setNextPC m (cpuAdvance s 4).pc) := by
    simpa [inst_bne, h0] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch m s hAgree hBoard 4 inst_bne (decide (s.reg 5#5 ≠ 0#64)) (s.pc + (22#13 : BitVec 13).signExtend 64) hexec'
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 20 + 2 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (20 + 2 + j) < 2 ^ 64)]
      omega)
    0x00029b63#32 hw32 hnrvc inst_bne (dec_bne m hBoard) hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst_bne) := by
    simpa [cpuStep] using hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_ldsp_a0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 24)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst_ldsp_a0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_ldsp_a0) := by
  have ha0 : s.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 2#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hw16 : readValue s.mem s.pc 2 = 0x6502#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 24 (by decide) hCode]; simp [linkedByte]; decide
  exact step_ldsp_gen m s base 24 (by decide) (by decide) 0x6502#16 inst_ldsp_a0 10#5 0#12
    (dec_ldsp_a0 m hBoard) hw16 (by decide) rfl (by simp [cpuStep])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha0]) (by rwa [ha0]) (by rwa [ha0])

private theorem step_ldsp_a1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 56) (hoff2 : off % 2 = 0)
    (hw16 : readValue s.mem s.pc 2 = 0x65a2#16)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + 8#64) 8) (hAlign : (s.reg 2#5 + 8#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 8#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst_ldsp_a1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_ldsp_a1) := by
  have ha8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  exact step_ldsp_gen m s base off hoff hoff2 0x65a2#16 inst_ldsp_a1 11#5 8#12
    (dec_ldsp_a1 m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha8])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha8]) (by rwa [ha8]) (by rwa [ha8])

private theorem step_ldsp_ra {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 56) (hoff2 : off % 2 = 0)
    (hw16 : readValue s.mem s.pc 2 = 0x7082#16)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + 32#64) 8) (hAlign : (s.reg 2#5 + 32#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 32#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst_ldsp_ra) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_ldsp_ra) := by
  have ha32 : (32#12 : BitVec 12).signExtend 64 = 32#64 := rfl
  exact step_ldsp_gen m s base off hoff hoff2 0x7082#16 inst_ldsp_ra 1#5 32#12
    (dec_ldsp_ra m hBoard) hw16 (by decide) rfl (by simp [cpuStep, ha32])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha32]) (by rwa [ha32]) (by rwa [ha32])

private theorem step_addi16sp_add {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 56) (hoff2 : off % 2 = 0)
    (hw16 : readValue s.mem s.pc 2 = 0x6145#16)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst_addi16sp_add) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_addi16sp_add) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hrvc : isRVC (0x6145#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_I (.ITYPE ((3#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported inst_addi16sp_add).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((3#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst_addi16sp_add exp 2#5
      (s.reg 2#5 + (((3#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x6145#16 hw16 hrvc inst_addi16sp_add (dec_addi16sp_add m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_jr_ra {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 56) (hoff2 : off % 2 = 0)
    (hw16 : readValue s.mem s.pc 2 = 0x8082#16)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst_jr_ra) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_jr_ra) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported inst_jr_ra).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp]; rfl
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hregsNext := hAgree.regs.next (cpuAdvance s 2).pc
  have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc :=
    lookup_setNextPC m (cpuAdvance s 2).pc
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    simpa [exp, show zreg = .Regidx 0#5 from rfl] using
      run_JALR_zero next s hregsNext hboardNext 1#5 0#5 (cpuAdvance s 2).pc hlink hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 inst_jr_ra exp (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0x8082#16 hw16 hrvc inst_jr_ra (dec_jr_ra m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_sd_t0_a1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 44)
    (hWin : RAMWindow (s.reg 11#5) 8) (hAlign : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst_sd_t0_a1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_sd_t0_a1) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 44 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 44 < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by
    simpa only [← hPc] using hPlaced.offset (k := 44) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 44 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (44 + j) < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = 0x0055b023#32 := by
    rw [hPc, read32_linked s base hi1 lo1 hi2 lo2 44 (by decide) hCode]; simp [linkedByte]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 44 (by decide) hCode]; simp [linkedByte]; decide
  have ha0 : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 11#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8 m s hAgree hBoard 5#5 11#5 0#12 (by rwa [ha0]) (by rwa [ha0])
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 44 + 2 + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (44 + 2 + j) < 2 ^ 64)]
      omega)
    0x0055b023#32 hw32 hnrvc inst_sd_t0_a1 (dec_sd_t0_a1 m hBoard) hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst_sd_t0_a1) := by
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; dsimp only [cpuStep, store64Mem]; rw [ha0]; rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_li_a0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 56) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 56 p → canRead p 1 = true)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 48) :
    ∃ m', stepScalar.run m = .ok (some inst_li_a0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst_li_a0) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 48 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 48 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 48) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 48) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (48 + j) < 2 ^ 64)]
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 48 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x4501#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported inst_li_a0).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0#12 0#5 10#5 .ADDI
  dsimp only at hexec
  have hz : s.reg 0#5 + (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  rw [hz] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst_li_a0 exp 10#5 0#64 hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x4501#16 hw16 hrvc inst_li_a0 (dec_li_a0 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

/-! ## Callee 1 (`eth1`) Step Proofs (`C1Bytes`, 16 bytes) -/

private theorem e1Step_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 0)
    (hWin0 : RAMWindow (s.reg 10#5 + 48#64) 1) (hCan0 : canReadSpan canRead (s.reg 10#5 + 48#64) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some e1Inst0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s e1Inst0) := by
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
  have hw32 : readValue s.mem s.pc 4 = 0x03054603#32 := by
    rw [hPc, read32_raw s base C1Bytes 0 (by decide) hCode]; simp [C1Bytes]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_raw s base C1Bytes 0 (by decide) hCode]; simp [C1Bytes]; decide
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
  have hex := execute_LOAD1_RAM (canRead := canRead) (setNextPC m (cpuAdvance s 4).pc) s
    10#5 12#5 0x030#12 true hboardNext (hAgree.regs.next _) hramNext
  have ha48 : (0x030#12 : BitVec 12).signExtend 64 = 48#64 := rfl
  rw [ha48] at hex
  have hex' := hex hWin0 hCan0
  simp only [ite_true] at hex'
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 e1Inst0 12#5 ((s.mem (s.reg 10#5 + 48#64)).zeroExtend 64) hex'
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
    0x03054603#32 hw32 hnrvc e1Inst0 (e1Dec0 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem e1Step_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m', stepScalar.run m = .ok (some e1Inst1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s e1Inst1) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 4 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 4) (size := 2) (by decide)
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
  have hw16 : readValue s.mem s.pc 2 = 0x167d#16 := by
    rw [hPc, read16_raw s base C1Bytes 4 (by decide) hCode]; simp [C1Bytes]; decide
  have hrvc : isRVC (0x167d#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_I (.ITYPE ((0x3f#6 : BitVec 6).signExtend 12, .Regidx 12#5, .Regidx 12#5, .ADDI))
  have hexpand : (executeSupported e1Inst1).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((0x3f#6 : BitVec 6).signExtend 12) 12#5 12#5 .ADDI
  dsimp only at hexec
  have haNeg1 : (((0x3f#6 : BitVec 6).signExtend 12).signExtend 64) = 0xffffffffffffffff#64 := rfl
  rw [haNeg1] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 e1Inst1 exp 12#5 (s.reg 12#5 + 0xffffffffffffffff#64) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x167d#16 hw16 hrvc e1Inst1 (e1Dec1 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem e1Step_2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m', stepScalar.run m = .ok (some e1Inst2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s e1Inst2) := by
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
    rw [hPc, read32_raw s base C1Bytes 6 (by decide) hCode]; simp [C1Bytes]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_raw s base C1Bytes 6 (by decide) hCode]; simp [C1Bytes]; decide
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#12 12#5 12#5 .SLTIU
  dsimp only at hexec
  have hexec' : (executeSupported e1Inst2).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m (cpuAdvance s 4).pc) 12#5 (if (s.reg 12#5).toNat < 1 then 1#64 else 0#64)) := by
    simpa [show ((1#12 : BitVec 12).signExtend 64).toNat = 1 from rfl] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 e1Inst2 12#5 (if (s.reg 12#5).toNat < 1 then 1#64 else 0#64) hexec'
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
    0x00163613#32 hw32 hnrvc e1Inst2 (e1Dec2 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem e1Step_3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 10)
    (hWin : RAMWindow (s.reg 11#5) 8) (hAlign : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some e1Inst3) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s e1Inst3) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 10 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 10) (size := 2) (by decide)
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
    rw [hPc, read16_raw s base C1Bytes 10 (by decide) hCode]; simp [C1Bytes]; decide
  have hrvc : isRVC (0xe190#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8))
  have hexpand : (executeSupported e1Inst3).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp]; rfl
  have ha0 : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 11#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 e1Inst3 12#5 11#5 0#12 (by rwa [ha0]) (by rwa [ha0]) hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0xe190#16 hw16 hrvc e1Inst3 (e1Dec3 m hBoard) hret
  have hagree'' : StateAgrees canRead m' (cpuStep s e1Inst3) := by
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; dsimp only [cpuStep, store64Mem]; rw [ha0]; rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem e1Step_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 12) :
    ∃ m', stepScalar.run m = .ok (some e1Inst4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s e1Inst4) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 12 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 12) (size := 2) (by decide)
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
    rw [hPc, read16_raw s base C1Bytes 12 (by decide) hCode]; simp [C1Bytes]; decide
  have hrvc : isRVC (0x4501#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported e1Inst4).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0#12 0#5 10#5 .ADDI
  dsimp only at hexec
  have hz : s.reg 0#5 + (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  rw [hz] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 e1Inst4 exp 10#5 0#64 hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x4501#16 hw16 hrvc e1Inst4 (dec_li_a0 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem e1Step_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 14)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some e1Inst5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s e1Inst5) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 14 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 14 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 14) (size := 2) (by decide)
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
    rw [hPc, read16_raw s base C1Bytes 14 (by decide) hCode]; simp [C1Bytes]; decide
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported e1Inst5).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp]; rfl
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hregsNext := hAgree.regs.next (cpuAdvance s 2).pc
  have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc :=
    lookup_setNextPC m (cpuAdvance s 2).pc
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    simpa [exp, show zreg = .Regidx 0#5 from rfl] using
      run_JALR_zero next s hregsNext hboardNext 1#5 0#5 (cpuAdvance s 2).pc hlink hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 e1Inst5 exp (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0x8082#16 hw16 hrvc e1Inst5 (dec_jr_ra m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

/-! ## Callee 2 (`compounding`) & Callee 3 (`is_compounding`) Step Proofs -/

private abbrev c2Inst0 : instruction := .Make_instruction_C (.C_ADDI (0x30#6, .Regidx 2#5))
private abbrev c2Inst1 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5))
private abbrev c2Inst2 : instruction := .Make_instruction_I (.ITYPE (0x030#12, .Regidx 10#5, .Regidx 10#5, .ADDI))
private abbrev c2Inst3 (hi20 : BitVec 20) : instruction := inst_auipc hi20
private abbrev c2Inst4 (lo12 : BitVec 12) : instruction := inst_jalr lo12
private abbrev c2Inst5 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5))
private abbrev c2Inst6 : instruction := .Make_instruction_C (.C_ADDI (0x10#6, .Regidx 2#5))
private abbrev c2Inst7 : instruction := inst_jr_ra

private abbrev c3Inst0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, true, 1))
private abbrev c3Inst1 : instruction := .Make_instruction_C (.C_ADDI (0x3e#6, .Regidx 12#5))
private abbrev c3Inst2 : instruction := e1Inst2
private abbrev c3Inst3 : instruction := e1Inst3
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
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  congr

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



/-! ## Callee Uniqueness & Evaluation Lemmas -/

private theorem addr_add_nat (a b : Nat) : addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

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

private theorem e1_SailWalk_unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | last hEq₁ hRun₁ hCpu₁ _ =>
    cases w₂ with
    | last _ hRun₂ hCpu₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂; exact ⟨rfl, rfl, rfl⟩
    | step hNe₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain hEq := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd (hEq.symm.trans hEq₁) hNe₂
  | step hNe₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | last hEq₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain hEq := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd (hEq.trans hEq₂) hNe₁
    | step _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, he⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) he⟩

private theorem c2_SailDWalk_unique {canRead : Addr → Nat → Bool} {d : Nat}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk canRead d m s m₁' s₁' evs₁)
    (w₂ : Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk canRead d m s m₂' s₂' evs₂) :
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
      simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₁; split at hRet₁ <;> cases hRet₁ <;> simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₂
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
      simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₁; split at hRet₁ <;> cases hRet₁ <;> simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₂
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₁; split at hCall₁ <;> cases hCall₁ <;> simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall] at hCall₁; split at hCall₁ <;> cases hCall₁ <;> simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet] at hRet₂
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

private theorem read64Mem_of_bytes {m : Lantern.Reference.Memory} {base v : BitVec 64}
    (h : ∀ j < 8, m (base + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8) :
    read64Mem m base = v := by
  dsimp only [read64Mem]
  rw [show base + 7#64 = base + BitVec.ofNat 64 7 from rfl,
    show base + 6#64 = base + BitVec.ofNat 64 6 from rfl,
    show base + 5#64 = base + BitVec.ofNat 64 5 from rfl,
    show base + 4#64 = base + BitVec.ofNat 64 4 from rfl,
    show base + 3#64 = base + BitVec.ofNat 64 3 from rfl,
    show base + 2#64 = base + BitVec.ofNat 64 2 from rfl,
    show base + 1#64 = base + BitVec.ofNat 64 1 from rfl,
    h 7 (by omega), h 6 (by omega), h 5 (by omega), h 4 (by omega),
    h 3 (by omega), h 2 (by omega), h 1 (by omega),
    show m base = v.extractLsb' 0 8 by simpa [BitVec.add_zero] using h 0 (by omega)]
  exact word64_bytes_roundtrip v

private theorem eval_caller_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e) (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (_hEnt : spec.entry m a) :
    ∃ (c1Base c2Base c3Base : Addr)
      (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
      (hi3 : BitVec 20) (lo3 : BitVec 12)
      (m1 m2 m3 m4 m5 m6 m7 : SailMachine) (s1 s2 s3 s4 s5 s6 s7 : CPU),
      e.textBytes = bytes0.size ∧
      e.entryOffset = 0 ∧
      (∀ p, e.canRead p 1 = true → RAMWindow p 1) ∧
      e.execRun = SailDWalk e.canRead 0 ∧
      e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential" ∧
      e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential" ∧
      e.calleeName c3Base = "lantern_is_compounding_withdrawal_credential" ∧
      (e.base + 28#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = c2Base ∧
      (c2Base + 8#64 + (hi3.signExtend 64 <<< 12)) + lo3.signExtend 64 = c3Base ∧
      RAMWindow e.base 56 ∧
      e.base.toNat % 4 = 0 ∧
      (∀ p, Within e.base.toNat 56 p → e.canRead p 1 = true) ∧
      RAMWindow c1Base 16 ∧ c1Base.toNat % 4 = 0 ∧
      (∀ p, Within c1Base.toNat 16 p →
        e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
      (∀ i < C1Bytes.size, s7.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec) ∧
      RAMWindow c2Base 24 ∧ c2Base.toNat % 4 = 0 ∧
      e.canRead (c2Base + 22#64) 1 = true ∧ e.canRead (c2Base + 23#64) 1 = true ∧
      (∀ p, Within c2Base.toNat 22 p →
        e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
      (∀ p, Within c2Base.toNat 24 p → ¬Within c1Base.toNat 16 p ∧ ¬Within c3Base.toNat 16 p) ∧
      (∀ p, Within c1Base.toNat 16 p → ¬Within c3Base.toNat 16 p) ∧
      RAMWindow c3Base 16 ∧ c3Base.toNat % 4 = 0 ∧
      (∀ p, Within c3Base.toNat 16 p →
        e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
      (0x80000000 + 64 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000) ∧
      (e.base.toNat + 56 ≤ 2 ^ 64) ∧
      (c1Base.toNat + 16 ≤ 2 ^ 64) ∧
      (c2Base.toNat + 24 ≤ 2 ^ 64) ∧
      (c3Base.toNat + 16 ≤ 2 ^ 64) ∧
      stepScalar.run e.sail = .ok (some inst_addi16sp_sub) m1 ∧
      stepScalar.run m1 = .ok (some inst_sdsp_4_1) m2 ∧
      stepScalar.run m2 = .ok (some inst_sdsp_0_10) m3 ∧
      stepScalar.run m3 = .ok (some inst_sdsp_1_11) m4 ∧
      stepScalar.run m4 = .ok (some inst_addi4spn) m5 ∧
      stepScalar.run m5 = .ok (some (inst_auipc hi1)) m6 ∧
      stepScalar.run m6 = .ok (some (inst_jalr lo1)) m7 ∧
      StateAgrees e.canRead m1 s1 ∧
      StateAgrees e.canRead m2 s2 ∧
      StateAgrees e.canRead m3 s3 ∧
      StateAgrees e.canRead m4 s4 ∧
      StateAgrees e.canRead m5 s5 ∧
      StateAgrees e.canRead m6 s6 ∧
      StateAgrees e.canRead m7 s7 ∧
      ScalarBoard m7 ∧
      s7.pc = c1Base ∧
      s7.reg 1#5 = e.base + BitVec.ofNat 64 18 ∧
      s7.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      s7.reg 10#5 = addr a.validator ∧
      s7.reg 11#5 = e.cpu.reg 2#5 - 32#64 ∧
      s1.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      s2.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      s3.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      s4.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      s5.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      s6.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      (s7.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 48 ∧
      (s7.reg 11#5).toNat = (e.cpu.reg 2#5).toNat - 32 ∧
      (∀ j < 8, s7.mem (s7.reg 2#5 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8) ∧
      (∀ j < 8, s7.mem (s7.reg 2#5 + 8#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8) ∧
      (∀ j < 8, s7.mem (s7.reg 2#5 + 32#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8) ∧
      (∀ i < C2Bytes.size, s7.mem (c2Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i) ∧
      (∀ i < C3Bytes.size, s7.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec) ∧
      (∀ i < 56, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
      (∀ p, ¬Within (s7.reg 2#5).toNat 48 p → s7.mem p = m p) ∧
      s6.reg 1#5 + lo1.signExtend 64 = c1Base ∧
      (s6.reg 1#5 + lo1.signExtend 64).toNat % 2 = 0 ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      s1 = cpuStep e.cpu inst_addi16sp_sub ∧ s2 = cpuStep s1 inst_sdsp_4_1 ∧
      s3 = cpuStep s2 inst_sdsp_0_10 ∧ s4 = cpuStep s3 inst_sdsp_1_11 ∧
      s5 = cpuStep s4 inst_addi4spn ∧ s6 = cpuStep s5 (inst_auipc hi1) ∧
      s7 = cpuStep s6 (inst_jalr lo1) := by
  rcases hfix with
    ⟨hText, hEntryOff, hBoardEq, hViewEq, hImgReadEq, hCR, hExecEq,
     c1Base, c2Base, c3Base, hi1, hi2, hi3, lo1, lo2, lo3, _hRelocs,
     hName1, hName2, hName3, hReloc1, hReloc2, hReloc3, hPlacedEq,
     hC1Win, hC1Align, hC1Props, hC1Bytes,
     hC2Win, hC2Align, hC2Pad22, hC2Pad23, hC2Props, hC2Disj, hC13Disj, hC2Bytes,
     hC3Win, hC3Align, hC3Props, hC3Bytes⟩
  have hBoard0 : ScalarBoard e.sail := hBoardEq ▸ hadmBase.board
  have hAgree0 : StateAgrees e.canRead e.sail e.cpu := hViewEq ▸ hadmBase.view
  have hPlaced0 : RAMWindow e.base 56 := (hPlacedEq ▸ hadmBase.placed).1
  have hBase4 : e.base.toNat % 4 = 0 := (hPlacedEq ▸ hadmBase.placed).2.1
  have hCode0 : ∀ i < 56, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i :=
    (hPlacedEq ▸ hadmBase.placed).2.2
  have hBytesLen : bytes0.size = 56 := rfl
  have hImgRead0 : ∀ p, Within e.base.toNat 56 p → e.canRead p 1 = true := by
    intro p hp; exact (hImgReadEq ▸ hadmBase.imageRead) p (by simpa [image, hText, hBytesLen] using hp)
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [hEntryOff] using hadmBase.pc
  have hA0 : e.cpu.reg 10#5 = addr a.validator := by
    have h := hadmBase.argRegs 0 (by simp [argsList]); simpa [argsList, addr] using h
  have hA1 : e.cpu.reg 11#5 = addr a.out := by
    have h := hadmBase.argRegs 1 (by simp [argsList]); simpa [argsList, addr] using h
  have hStackBound : e.bound = 64 := by simpa [spec] using hadmBase.stackBound
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := hadmBase.spAligned
  have hSpRange : 0x80000000 + 64 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    simpa [hStackBound, spec] using hadmBase.stackRAM
  have hNoWrapBase : e.base.toNat + 56 ≤ 2 ^ 64 := hPlaced0.noWrap
  have hNoWrapC1 : c1Base.toNat + 16 ≤ 2 ^ 64 := hC1Win.noWrap
  have hNoWrapC2 : c2Base.toNat + 24 ≤ 2 ^ 64 := hC2Win.noWrap
  have hNoWrapC3 : c3Base.toNat + 16 ≤ 2 ^ 64 := hC3Win.noWrap
  -- Step 0: c.addi16sp -48
  obtain ⟨m1, hs0, hBoard1, hAgree1⟩ :=
    step_addi16sp_sub e.sail e.cpu e.base hi1 lo1 hi2 lo2 hBoard0 hAgree0 hPlaced0 hBase4 hImgRead0 hCode0 hPc0
  let s1 := cpuStep e.cpu inst_addi16sp_sub
  have hs1_def : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5
      (e.cpu.reg 2#5 + (((61#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) := rfl
  have hPc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hPc0, BitVec.add_zero]
  have hSp1_eq : s1.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs1_def, cpuPut_reg]; simp only [↓reduceIte]
    rw [BitVec.sub_eq_add_neg, show (((61#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64) = (-48#64 : BitVec 64) from by decide]
    rfl
  have hSp1_nat : (s1.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 48 := by
    have hle : (48#64 : BitVec 64) ≤ e.cpu.reg 2#5 :=
      BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [hSp1_eq, BitVec.toNat_sub_of_le hle]; rfl
  have hSp1_win0 : RAMWindow (s1.reg 2#5) 8 := by unfold RAMWindow; refine ⟨?_, ?_⟩ <;> rw [hSp1_nat] <;> omega
  have hSp1_align0 : (s1.reg 2#5).toNat % 8 = 0 := by rw [hSp1_nat]; omega
  have hSp1_win8 : RAMWindow (s1.reg 2#5 + 8#64) 8 := by
    have hn : (s1.reg 2#5 + 8#64).toNat = (e.cpu.reg 2#5).toNat - 40 := by
      rw [BitVec.toNat_add, hSp1_nat, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    unfold RAMWindow; refine ⟨?_, ?_⟩ <;> rw [hn] <;> omega
  have hSp1_align8 : (s1.reg 2#5 + 8#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, hSp1_nat, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (a := (e.cpu.reg 2#5).toNat - 48 + 8) (b := 2 ^ 64) (by omega)]
    omega
  have hSp1_win32 : RAMWindow (s1.reg 2#5 + 32#64) 8 := by
    have hn : (s1.reg 2#5 + 32#64).toNat = (e.cpu.reg 2#5).toNat - 16 := by
      rw [BitVec.toNat_add, hSp1_nat, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    unfold RAMWindow; refine ⟨?_, ?_⟩ <;> rw [hn] <;> omega
  have hSp1_align32 : (s1.reg 2#5 + 32#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, hSp1_nat, show (32#64 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (a := (e.cpu.reg 2#5).toNat - 48 + 32) (b := 2 ^ 64) (by omega)]
    omega
  have hCode1 : ∀ i < 56, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi; rw [hs1_def, cpuPut_mem, cpuAdvance_mem]; exact hCode0 i hi
  have hFrameSubStack : ∀ p, Within (s1.reg 2#5).toNat 48 p → stack e p := by
    intro p hp; unfold stack; unfold Within at hp
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [hr2, hStackBound]; rw [hSp1_nat] at hp; omega
  -- Step 1: c.sdsp ra, 32(sp)
  obtain ⟨m2, hs1, hBoard2, hAgree2⟩ :=
    step_sdsp_4_1 m1 s1 e.base hi1 lo1 hi2 lo2 hBoard1 hAgree1 hPlaced0 hBase4 hImgRead0 hCode1 hPc1
      hSp1_win32 hSp1_align32
  let s2 := cpuStep s1 inst_sdsp_4_1
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + 32#64) (s1.reg 1#5) } := rfl
  have hPc2 : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_def]; simp only [cpuAdvance, hPc1]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 2 + BitVec.ofNat 64 2 = BitVec.ofNat 64 4 from by decide]
  have hSp2_eq : s2.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp1_eq
  have hRa1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; rfl
  have hA0_1 : s1.reg 10#5 = addr a.validator := by
    rw [hs1_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0
  have hA1_1 : s1.reg 11#5 = addr a.out := by
    rw [hs1_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1
  have hNotCaller32 : ∀ i < 56, ¬Within (s1.reg 2#5 + 32#64).toNat 8 (e.base + BitVec.ofNat 64 i) := by
    intro i hi hw
    apply (hadmBase.stackApart (e.base + BitVec.ofNat 64 i) (hFrameSubStack (e.base + BitVec.ofNat 64 i) (by
      unfold Within at hw ⊢
      have hn : (s1.reg 2#5 + 32#64).toNat = (s1.reg 2#5).toNat + 32 := by
        rw [BitVec.toNat_add, hSp1_nat, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [hn] at hw; omega))).1
    unfold image Within
    have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hnat, hText]; omega
  have hCode2 : ∀ i < 56, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi; rw [hs2_def]; dsimp only
    rw [store64Mem_outside _ _ _ hSp1_win32.noWrap _ (hNotCaller32 i hi)]
    exact hCode1 i hi
  -- Step 2: c.sdsp a0, 0(sp)
  obtain ⟨m3, hs2, hBoard3, hAgree3⟩ :=
    step_sdsp_0_10 m2 s2 e.base hi1 lo1 hi2 lo2 hBoard2 hAgree2 hPlaced0 hBase4 hImgRead0 hCode2 hPc2
      (by simpa [hSp2_eq, hSp1_eq] using hSp1_win0) (by simpa [hSp2_eq, hSp1_eq] using hSp1_align0)
  let s3 := cpuStep s2 inst_sdsp_0_10
  have hs3_def : s3 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5) (s2.reg 10#5) } := rfl
  have hPc3 : s3.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs3_def]; simp only [cpuAdvance, hPc2]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 4 + BitVec.ofNat 64 2 = BitVec.ofNat 64 6 from by decide]
  have hSp3_eq : s3.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp2_eq
  have hA0_2 : s2.reg 10#5 = addr a.validator := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_1
  have hA1_2 : s2.reg 11#5 = addr a.out := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA1_1
  have hNotCaller0 : ∀ i < 56, ¬Within (s2.reg 2#5).toNat 8 (e.base + BitVec.ofNat 64 i) := by
    intro i hi hw
    apply (hadmBase.stackApart (e.base + BitVec.ofNat 64 i) (hFrameSubStack (e.base + BitVec.ofNat 64 i) (by
      unfold Within at hw ⊢; rw [hSp2_eq, ← hSp1_eq] at hw; omega))).1
    unfold image Within
    have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hnat, hText]; omega
  have hCode3 : ∀ i < 56, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi; rw [hs3_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by simpa [hSp2_eq, hSp1_eq] using hSp1_win0.noWrap) _ (hNotCaller0 i hi)]
    exact hCode2 i hi
  -- Step 3: c.sdsp a1, 8(sp)
  obtain ⟨m4, hs3, hBoard4, hAgree4⟩ :=
    step_sdsp_1_11 m3 s3 e.base hi1 lo1 hi2 lo2 hBoard3 hAgree3 hPlaced0 hBase4 hImgRead0 hCode3 hPc3
      (by simpa [hSp3_eq, hSp1_eq] using hSp1_win8) (by simpa [hSp3_eq, hSp1_eq] using hSp1_align8)
  let s4 := cpuStep s3 inst_sdsp_1_11
  have hs4_def : s4 = { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 11#5) } := rfl
  have hPc4 : s4.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs4_def]; simp only [cpuAdvance, hPc3]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 6 + BitVec.ofNat 64 2 = BitVec.ofNat 64 8 from by decide]
  have hSp4_eq : s4.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs4_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp3_eq
  have hA0_3 : s3.reg 10#5 = addr a.validator := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_2
  have hA1_3 : s3.reg 11#5 = addr a.out := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA1_2
  have hNotCaller8 : ∀ i < 56, ¬Within (s3.reg 2#5 + 8#64).toNat 8 (e.base + BitVec.ofNat 64 i) := by
    intro i hi hw
    apply (hadmBase.stackApart (e.base + BitVec.ofNat 64 i) (hFrameSubStack (e.base + BitVec.ofNat 64 i) (by
      unfold Within at hw ⊢
      have hn : (s3.reg 2#5 + 8#64).toNat = (s1.reg 2#5).toNat + 8 := by
        rw [hSp3_eq, ← hSp1_eq, BitVec.toNat_add, hSp1_nat, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [hn] at hw; omega))).1
    unfold image Within
    have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hnat, hText]; omega
  have hCode4 : ∀ i < 56, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi; rw [hs4_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by simpa [hSp3_eq, hSp1_eq] using hSp1_win8.noWrap) _ (hNotCaller8 i hi)]
    exact hCode3 i hi
  -- Step 4: c.addi4spn a1, sp, 16
  obtain ⟨m5, hs4, hBoard5, hAgree5⟩ :=
    step_addi4spn m4 s4 e.base hi1 lo1 hi2 lo2 hBoard4 hAgree4 hPlaced0 hBase4 hImgRead0 hCode4 hPc4
  let s5 := cpuStep s4 inst_addi4spn
  have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 11#5 (s4.reg 2#5 + 16#64) := rfl
  have hPc5 : s5.pc = e.base + BitVec.ofNat 64 10 := by
    rw [hs5_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc4, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofNat 64 2 = BitVec.ofNat 64 10 from by decide]
  have hSp5_eq : s5.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs5_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp4_eq
  have hA0_5 : s5.reg 10#5 = addr a.validator := by
    rw [hs5_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs4_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_3
  have hA1_5 : s5.reg 11#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs5_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hSp4_eq, show (e.cpu.reg 2#5 - 48#64) + 16#64 = e.cpu.reg 2#5 - 32#64 by
      apply BitVec.eq_of_toNat_eq
      have h48 : (48#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
      have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
      rw [BitVec.toNat_add, BitVec.toNat_sub_of_le h48, BitVec.toNat_sub_of_le h32,
        show (48#64 : BitVec 64).toNat = 48 from rfl,
        show (16#64 : BitVec 64).toNat = 16 from rfl,
        show (32#64 : BitVec 64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega]
  have hCode5 : ∀ i < 56, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi; rw [hs5_def, cpuPut_mem, cpuAdvance_mem]; exact hCode4 i hi
  -- Step 5: auipc ra, hi1
  have hw32_5 : readValue s5.mem s5.pc 4 = auipcWord hi1 := by
    rw [hPc5, read32_linked s5 e.base hi1 lo1 hi2 lo2 10 (by decide) hCode5]
    simpa [linkedByte] using word32_bytes_roundtrip (auipcWord hi1)
  have hnrvc_5 : isRVC (readValue s5.mem s5.pc 2) = false := by
    rw [hPc5, read16_linked s5 e.base hi1 lo1 hi2 lo2 10 (by decide) hCode5]
    simp only [linkedByte]; exact isRVC_of_low3 _ _ (auipc_low_mod4 hi1)
  obtain ⟨m6, hs5, hBoard6, hAgree6⟩ :=
    step_auipc m5 s5 e.base 10 (by decide) (by decide) hi1 hw32_5 hnrvc_5 hBoard5 hAgree5 hPlaced0 hBase4 hImgRead0 hPc5
  let s6 := cpuStep s5 (inst_auipc hi1)
  have hs6_def : s6 = cpuPut (cpuAdvance s5 4) 1#5 (s5.pc + (hi1 +++ 0#12).signExtend 64) := rfl
  have hPc6 : s6.pc = e.base + BitVec.ofNat 64 14 := by
    rw [hs6_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc5, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 10 + BitVec.ofNat 64 4 = BitVec.ofNat 64 14 from by decide]
  have hSp6_eq : s6.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs6_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp5_eq
  have hA0_6 : s6.reg 10#5 = addr a.validator := by
    rw [hs6_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_5
  have hA1_6 : s6.reg 11#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs6_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1_5
  have hCode6 : ∀ i < 56, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi; rw [hs6_def, cpuPut_mem, cpuAdvance_mem]; exact hCode5 i hi
  have hTarget6 : s6.reg 1#5 + lo1.signExtend 64 = c1Base := by
    have hRa6 : s6.reg 1#5 = e.base + 10#64 + (hi1 +++ 0#12).signExtend 64 := by
      rw [hs6_def, cpuPut_reg]; simp only [↓reduceIte, hPc5]; rfl
    rw [hRa6, signExtend_auipc_shift]; exact hReloc1
  have hTarget6Mod : (s6.reg 1#5 + lo1.signExtend 64).toNat % 2 = 0 := by
    rw [hTarget6]; omega
  -- Step 6: jalr ra, lo1(ra)
  have hw32_6 : readValue s6.mem s6.pc 4 = jalrWord lo1 := by
    rw [hPc6, read32_linked s6 e.base hi1 lo1 hi2 lo2 14 (by decide) hCode6]
    simp only [linkedByte]; exact word32_bytes_roundtrip (jalrWord lo1)
  have hnrvc_6 : isRVC (readValue s6.mem s6.pc 2) = false := by
    rw [hPc6, read16_linked s6 e.base hi1 lo1 hi2 lo2 14 (by decide) hCode6]
    simp only [linkedByte]; exact isRVC_of_low3 _ _ (jalr_low_mod4 lo1)
  obtain ⟨m7, hs6, hBoard7, hAgree7⟩ :=
    step_jalr m6 s6 e.base 14 (by decide) (by decide) lo1 hw32_6 hnrvc_6 hBoard6 hAgree6 hPlaced0 hBase4 hImgRead0 hPc6 hTarget6Mod
  let s7 := cpuStep s6 (inst_jalr lo1)
  have hs7_def : s7 = { cpuPut s6 1#5 (cpuAdvance s6 4).pc with
      pc := Sail.BitVec.update (s6.reg 1#5 + lo1.signExtend 64) 0 0#1 } := rfl
  have hPc7 : s7.pc = c1Base := by
    rw [hs7_def]; dsimp only
    rw [sail_update_even _ hTarget6Mod, hTarget6]
  have hRa7 : s7.reg 1#5 = e.base + BitVec.ofNat 64 18 := by
    rw [hs7_def, cpu_with_pc_reg, cpuPut_reg]
    simp only [show ((1#5 : Reg) = 0) = False from by decide, ↓reduceIte, cpuAdvance, hPc6]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 14 + BitVec.ofNat 64 4 = BitVec.ofNat 64 18 from by decide]
  have hSp7_eq : s7.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs7_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp6_eq
  have hA0_7 : s7.reg 10#5 = addr a.validator := by
    rw [hs7_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_6
  have hA1_7 : s7.reg 11#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs7_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1_6
  have hSp7_nat : (s7.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 48 := by rw [hSp7_eq, ← hSp1_eq, hSp1_nat]
  have hA1_7_nat : (s7.reg 11#5).toNat = (e.cpu.reg 2#5).toNat - 32 := by
    have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [hA1_7, BitVec.toNat_sub_of_le h32]; rfl
  have hs567_mem : s7.mem = s4.mem := by
    rw [hs7_def, cpu_with_pc_mem, cpuPut_mem, hs6_def, cpuPut_mem, cpuAdvance_mem, hs5_def, cpuPut_mem, cpuAdvance_mem]
  have hOutside48 : ∀ p, ¬Within (s7.reg 2#5).toNat 48 p → s7.mem p = m p := by
    intro p hp
    rw [hSp7_nat] at hp
    have hn32 : ¬Within (s1.reg 2#5 + 32#64).toNat 8 p := by
      intro hw; apply hp; unfold Within at hw ⊢
      have hn : (s1.reg 2#5 + 32#64).toNat = (e.cpu.reg 2#5).toNat - 16 := by
        rw [BitVec.toNat_add, hSp1_nat, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hn] at hw; omega
    have hn0 : ¬Within (s2.reg 2#5).toNat 8 p := by
      intro hw; apply hp; unfold Within at hw ⊢; rw [hSp2_eq, ← hSp1_eq, hSp1_nat] at hw; omega
    have hn8 : ¬Within (s3.reg 2#5 + 8#64).toNat 8 p := by
      intro hw; apply hp; unfold Within at hw ⊢
      have hn : (s3.reg 2#5 + 8#64).toNat = (e.cpu.reg 2#5).toNat - 40 := by
        rw [hSp3_eq, ← hSp1_eq, BitVec.toNat_add, hSp1_nat, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hn] at hw; omega
    rw [hs567_mem, hs4_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by simpa [hSp3_eq, hSp1_eq] using hSp1_win8.noWrap) _ hn8, hs3_def]
    dsimp only
    rw [store64Mem_outside _ _ _ (by simpa [hSp2_eq, hSp1_eq] using hSp1_win0.noWrap) _ hn0, hs2_def]
    dsimp only
    rw [store64Mem_outside _ _ _ hSp1_win32.noWrap _ hn32, hs1_def, cpuPut_mem, cpuAdvance_mem]
    exact hadmBase.memory p
  have hMem7_val : ∀ j < 8, s7.mem (s7.reg 2#5 + BitVec.ofNat 64 j) =
      (addr a.validator).extractLsb' (8 * j) 8 := by
    intro j hj
    have hn8 : ¬Within (s3.reg 2#5 + 8#64).toNat 8 (s7.reg 2#5 + BitVec.ofNat 64 j) := by
      intro hw; unfold Within at hw
      have hn : (s3.reg 2#5 + 8#64).toNat = (e.cpu.reg 2#5).toNat - 40 := by
        rw [hSp3_eq, ← hSp1_eq, BitVec.toNat_add, hSp1_nat, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hjn : (s7.reg 2#5 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 48 + j := by
        rw [BitVec.toNat_add, hSp7_nat, BitVec.toNat_ofNat, show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hn, hjn] at hw; omega
    rw [hs567_mem, hs4_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by simpa [hSp3_eq, hSp1_eq] using hSp1_win8.noWrap) _ hn8]
    rw [hs3_def]; dsimp only
    rw [show s7.reg 2#5 = s2.reg 2#5 from by rw [hSp7_eq, ← hSp2_eq]]
    rw [store64Mem_byte s2.mem (s2.reg 2#5) (s2.reg 10#5)
      (by simpa [hSp2_eq, hSp1_eq] using hSp1_win0.noWrap) j hj, hA0_2]
  have hMem7_out : ∀ j < 8, s7.mem (s7.reg 2#5 + 8#64 + BitVec.ofNat 64 j) =
      (addr a.out).extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hs567_mem, hs4_def]; dsimp only
    rw [show s7.reg 2#5 + 8#64 = s3.reg 2#5 + 8#64 from by rw [hSp7_eq, ← hSp3_eq]]
    rw [store64Mem_byte s3.mem (s3.reg 2#5 + 8#64) (s3.reg 11#5)
      (by simpa [hSp3_eq, hSp1_eq] using hSp1_win8.noWrap) j hj, hA1_3]
  have hMem7_ra : ∀ j < 8, s7.mem (s7.reg 2#5 + 32#64 + BitVec.ofNat 64 j) =
      (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
    intro j hj
    have hn8 : ¬Within (s3.reg 2#5 + 8#64).toNat 8 (s7.reg 2#5 + 32#64 + BitVec.ofNat 64 j) := by
      intro hw; unfold Within at hw
      have hn : (s3.reg 2#5 + 8#64).toNat = (e.cpu.reg 2#5).toNat - 40 := by
        rw [hSp3_eq, ← hSp1_eq, BitVec.toNat_add, hSp1_nat, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hjn : (s7.reg 2#5 + 32#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
        rw [BitVec.toNat_add, BitVec.toNat_add, hSp7_nat, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat, show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hn, hjn] at hw; omega
    have hn0 : ¬Within (s2.reg 2#5).toNat 8 (s7.reg 2#5 + 32#64 + BitVec.ofNat 64 j) := by
      intro hw; unfold Within at hw
      have hjn : (s7.reg 2#5 + 32#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
        rw [BitVec.toNat_add, BitVec.toNat_add, hSp7_nat, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat, show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hSp2_eq, ← hSp1_eq, hSp1_nat, hjn] at hw; omega
    rw [hs567_mem, hs4_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by simpa [hSp3_eq, hSp1_eq] using hSp1_win8.noWrap) _ hn8]
    rw [hs3_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by simpa [hSp2_eq, hSp1_eq] using hSp1_win0.noWrap) _ hn0]
    rw [hs2_def]; dsimp only
    rw [show s7.reg 2#5 + 32#64 = s1.reg 2#5 + 32#64 from by rw [hSp7_eq, ← hSp1_eq]]
    rw [store64Mem_byte s1.mem (s1.reg 2#5 + 32#64) (s1.reg 1#5) hSp1_win32.noWrap j hj, hRa1]
  have hMem7_c1 : ∀ i < C1Bytes.size, s7.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec := by
    intro i hi
    have hn48 : ¬Within (s7.reg 2#5).toNat 48 (c1Base + BitVec.ofNat 64 i) := by
      intro hw
      have hst : stack e (c1Base + BitVec.ofNat 64 i) := hFrameSubStack _ (by simpa [hSp7_nat, ← hSp1_nat] using hw)
      have hcw : Within c1Base.toNat 16 (c1Base + BitVec.ofNat 64 i) := by
        unfold Within
        have hsz : C1Bytes.size = 16 := rfl
        have hnat : (c1Base + BitVec.ofNat 64 i).toNat = c1Base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hnat]; omega
      exact (hC1Props _ hcw).2.1 hst
    rw [hOutside48 _ hn48, ← hadmBase.memory]; exact hC1Bytes i hi
  have hMem7_c2 : ∀ i < C2Bytes.size, s7.mem (c2Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i := by
    intro i hi
    have hn48 : ¬Within (s7.reg 2#5).toNat 48 (c2Base + BitVec.ofNat 64 i) := by
      intro hw
      have hst : stack e (c2Base + BitVec.ofNat 64 i) := hFrameSubStack _ (by simpa [hSp7_nat, ← hSp1_nat] using hw)
      have hcw : Within c2Base.toNat 22 (c2Base + BitVec.ofNat 64 i) := by
        unfold Within
        have hsz : C2Bytes.size = 22 := rfl
        have hnat : (c2Base + BitVec.ofNat 64 i).toNat = c2Base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hnat]; omega
      exact (hC2Props _ hcw).2.1 hst
    rw [hOutside48 _ hn48, ← hadmBase.memory]; exact hC2Bytes i hi
  have hMem7_c3 : ∀ i < C3Bytes.size, s7.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec := by
    intro i hi
    have hn48 : ¬Within (s7.reg 2#5).toNat 48 (c3Base + BitVec.ofNat 64 i) := by
      intro hw
      have hst : stack e (c3Base + BitVec.ofNat 64 i) := hFrameSubStack _ (by simpa [hSp7_nat, ← hSp1_nat] using hw)
      have hcw : Within c3Base.toNat 16 (c3Base + BitVec.ofNat 64 i) := by
        unfold Within
        have hsz : C3Bytes.size = 16 := rfl
        have hnat : (c3Base + BitVec.ofNat 64 i).toNat = c3Base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hnat]; omega
      exact (hC3Props _ hcw).2.1 hst
    rw [hOutside48 _ hn48, ← hadmBase.memory]; exact hC3Bytes i hi
  have hMem7_caller : ∀ i < 56, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi; rw [hs567_mem]; exact hCode4 i hi
  have hPres7 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    rcases (by simpa [lp64dPreservedRegs] using hr :
      r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
      r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne2
    all_goals
      rw [hs7_def, cpu_with_pc_reg, cpuPut_reg]
      simp (config := {decide := true}) only [↓reduceIte]
      rw [hs6_def, cpuPut_reg, cpuAdvance_reg]
      simp (config := {decide := true}) only [↓reduceIte]
      rw [hs5_def, cpuPut_reg, cpuAdvance_reg]
      simp (config := {decide := true}) only [↓reduceIte]
      rw [hs4_def, cpu_with_mem_reg, cpuAdvance_reg,
        hs3_def, cpu_with_mem_reg, cpuAdvance_reg,
        hs2_def, cpu_with_mem_reg, cpuAdvance_reg,
        hs1_def, cpuPut_reg, cpuAdvance_reg]
      simp (config := {decide := true}) only [↓reduceIte]
  refine ⟨c1Base, c2Base, c3Base, hi1, lo1, hi2, lo2, hi3, lo3,
    m1, m2, m3, m4, m5, m6, m7, s1, s2, s3, s4, s5, s6, s7,
    hText, hEntryOff, hCR, hExecEq, hName1, hName2, hName3, hReloc2, hReloc3,
    hPlaced0, hBase4, hImgRead0, hC1Win, hC1Align, hC1Props, hMem7_c1,
    hC2Win, hC2Align, hC2Pad22, hC2Pad23, hC2Props, hC2Disj, hC13Disj,
    hC3Win, hC3Align, hC3Props, hSpRange, hNoWrapBase, hNoWrapC1, hNoWrapC2, hNoWrapC3,
    hs0, hs1, hs2, hs3, hs4, hs5, hs6,
    hAgree1, hAgree2, hAgree3, hAgree4, hAgree5, hAgree6, hAgree7, hBoard7,
    hPc7, hRa7, hSp7_eq, hA0_7, hA1_7,
    hSp1_eq, hSp2_eq, hSp3_eq, hSp4_eq, hSp5_eq, hSp6_eq,
    hSp7_nat, hA1_7_nat,
    hMem7_val, hMem7_out, hMem7_ra, hMem7_c2, hMem7_c3, hMem7_caller, hOutside48,
    hTarget6, hTarget6Mod, hPres7, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_eth1_phase (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (c1Base c2Base c3Base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (hi3 : BitVec 20) (lo3 : BitVec 12)
    (m7 : SailMachine) (s7 : CPU)
    (hText : e.textBytes = bytes0.size)
    (hCR : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hBase4 : e.base.toNat % 4 = 0)
    (hC1Win : RAMWindow c1Base 16) (hC1Align : c1Base.toNat % 4 = 0)
    (hC1Props : ∀ p, Within c1Base.toNat 16 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hC2Props : ∀ p, Within c2Base.toNat 22 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hC3Props : ∀ p, Within c3Base.toNat 16 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hNoWrapC2 : c2Base.toNat + 24 ≤ 2 ^ 64) (hNoWrapC3 : c3Base.toNat + 16 ≤ 2 ^ 64)
    (hSpRange : 0x80000000 + 64 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (hNoWrapBase : e.base.toNat + 56 ≤ 2 ^ 64)
    (hBoard7 : ScalarBoard m7) (hAgree7 : StateAgrees e.canRead m7 s7)
    (hPc7 : s7.pc = c1Base) (hRa7 : s7.reg 1#5 = e.base + BitVec.ofNat 64 18)
    (hSp7 : s7.reg 2#5 = e.cpu.reg 2#5 - 48#64) (hSp7_nat : (s7.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 48)
    (hA0_7 : s7.reg 10#5 = addr a.validator) (hA1_7 : s7.reg 11#5 = e.cpu.reg 2#5 - 32#64)
    (hMem7_val : ∀ j < 8, s7.mem (s7.reg 2#5 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8)
    (hMem7_out : ∀ j < 8, s7.mem (s7.reg 2#5 + 8#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8)
    (hMem7_ra : ∀ j < 8, s7.mem (s7.reg 2#5 + 32#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8)
    (hMem7_c1 : ∀ i < C1Bytes.size, s7.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec)
    (hMem7_c2 : ∀ i < C2Bytes.size, s7.mem (c2Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i)
    (hMem7_c3 : ∀ i < C3Bytes.size, s7.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)
    (hMem7_caller : ∀ i < 56, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hOutside48 : ∀ p, ¬Within (s7.reg 2#5).toNat 48 p → s7.mem p = m p) :
    ∃ (m8 m9 m10 m11 m12 : SailMachine) (es1 es2 es3 es4 es5 f1Cpu : CPU) (f1Sail : SailMachine) (evs1 : List Event),
      stepScalar.run m7 = .ok (some e1Inst0) m8 ∧
      stepScalar.run m8 = .ok (some e1Inst1) m9 ∧
      stepScalar.run m9 = .ok (some e1Inst2) m10 ∧
      stepScalar.run m10 = .ok (some e1Inst3) m11 ∧
      stepScalar.run m11 = .ok (some e1Inst4) m12 ∧
      stepScalar.run m12 = .ok (some e1Inst5) f1Sail ∧
      StateAgrees e.canRead m8 es1 ∧
      StateAgrees e.canRead m9 es2 ∧
      StateAgrees e.canRead m10 es3 ∧
      StateAgrees e.canRead m11 es4 ∧
      StateAgrees e.canRead m12 es5 ∧
      StateAgrees e.canRead f1Sail f1Cpu ∧
      ScalarBoard f1Sail ∧
      es1 = cpuStep s7 e1Inst0 ∧
      es2 = cpuStep es1 e1Inst1 ∧
      es3 = cpuStep es2 e1Inst2 ∧
      es4 = cpuStep es3 e1Inst3 ∧
      es5 = cpuStep es4 e1Inst4 ∧
      f1Cpu = cpuStep es5 e1Inst5 ∧
      es1.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      es2.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      es3.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      es4.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      es5.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      es3.reg 11#5 = e.cpu.reg 2#5 - 32#64 ∧
      evs1 = [mkEvent s7 e1Inst0, mkEvent es1 e1Inst1, mkEvent es2 e1Inst2,
              mkEvent es3 e1Inst3, mkEvent es4 e1Inst4, mkEvent es5 e1Inst5] ∧
      f1Cpu.pc = e.base + BitVec.ofNat 64 18 ∧
      f1Cpu.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → f1Cpu.reg (BitVec.ofNat 5 r) = s7.reg (BitVec.ofNat 5 r)) ∧
      HoldsU64 f1Cpu.mem (e.cpu.reg 2#5 - 32#64).toNat
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1 else 0) ∧
      (∀ j < 8, f1Cpu.mem (s7.reg 2#5 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8) ∧
      (∀ j < 8, f1Cpu.mem (s7.reg 2#5 + 8#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8) ∧
      (∀ j < 8, f1Cpu.mem (s7.reg 2#5 + 32#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8) ∧
      (∀ i < C2Bytes.size, f1Cpu.mem (c2Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i) ∧
      (∀ i < C3Bytes.size, f1Cpu.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec) ∧
      (∀ i < 56, f1Cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
      (∀ p, ¬Within (s7.reg 2#5).toNat 48 p → f1Cpu.mem p = m p) := by
  have hStackBound : e.bound = 64 := by simpa [spec] using hadmBase.stackBound
  let a1 : HasEth1WithdrawalCredential.Args := ⟨a.validator, (e.cpu.reg 2#5 - 32#64).toNat⟩
  let e1 : Env :=
    { sail := m7
      cpu := s7
      base := c1Base
      textBytes := 16
      entryOffset := 0
      bound := 0
      calleeName := e.calleeName
      view := StateAgrees e.canRead m7 s7
      board := ScalarBoard m7
      placed := RAMWindow c1Base 16 ∧ c1Base.toNat % 4 = 0 ∧
        ∀ i < 16, s7.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec
      imageRead := ∀ p, Within c1Base.toNat 16 p → e.canRead p 1 = true
      canRead := e.canRead
      canWrite := e.canWrite
      execRun := Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.SailWalk e.canRead }
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := hadmBase.spAligned
  have ha1n : a1.out = (e.cpu.reg 2#5).toNat - 32 := by
    have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    dsimp only [a1]; rw [BitVec.toNat_sub_of_le h32]; rfl
  have he1OutFits : Fits a1.out 8 := by unfold Fits; rw [ha1n]; omega
  have he1OutAlign : a1.out % 8 = 0 := by rw [ha1n]; omega
  have he1OutSubStack : ∀ p, Within a1.out 8 p → stack e p := by
    intro p hp; unfold Within at hp; unfold stack
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [hr2, hStackBound]; rw [ha1n] at hp; omega
  have he1OutSubFrame : ∀ p, Within a1.out 8 p → Within (s7.reg 2#5).toNat 48 p := by
    intro p hp; unfold Within at hp ⊢; rw [hSp7_nat]; rw [ha1n] at hp; omega
  have hEnt1 : HasEth1WithdrawalCredential.spec.entry s7.mem a1 := by
    refine ⟨hEnt.1, hEnt.2.1, he1OutAlign, he1OutFits, ?_⟩
    apply Classical.byContradiction
    intro hnot
    unfold Apart at hnot
    dsimp only [a1] at hnot
    rw [show (e.cpu.reg 2#5 - 32#64).toNat = a1.out from rfl] at hnot
    rw [not_or] at hnot
    have hlt1 : a.validator < a1.out + 8 := by omega
    have hlt2 : a1.out < a.validator + 128 := by omega
    let q := addr (max a1.out a.validator)
    have hqnat : q.toNat = max a1.out a.validator := by
      have hf1 := hEnt.2.1; unfold Fits at hf1
      have hf2 := he1OutFits; unfold Fits at hf2
      dsimp only [q, addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hq1 : Within a1.out 8 q := by unfold Within; rw [hqnat]; omega
    have hq2 : Within a.validator 128 q := by unfold Within; rw [hqnat]; omega
    exact (hadmBase.stackApart q (he1OutSubStack q hq1)).2.1 hq2
  have hfix1 : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.fixEnv e1 :=
    ⟨⟨none, .mainnet, some .capella, 0⟩, by simp [Lantern.Models.RISCV64.lantern_has_eth1_withdrawal_credential.variants],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCR, rfl⟩
  have hRa7Even : (s7.reg 1#5).toNat % 2 = 0 := by
    rw [hRa7, BitVec.toNat_add, show (18#64 : BitVec 64).toNat = 18 from rfl,
      Nat.mod_eq_of_lt (a := e.base.toNat + 18) (b := 2 ^ 64) (by omega)]
    omega
  have hadm1 : Admissible (HasEth1WithdrawalCredential.argsList a1) 0
      (HasEth1WithdrawalCredential.spec.readable s7.mem a1)
      (HasEth1WithdrawalCredential.spec.writable s7.mem a1) e1 s7.mem := by
    refine
      { board := hBoard7
        view := hAgree7
        placed := ⟨hC1Win, hC1Align, hMem7_c1⟩
        imageRead := fun p hp => (hC1Props p hp).1
        memory := fun _ => rfl
        pc := by simpa [e1, BitVec.add_zero] using hPc7
        argCount := by simp [HasEth1WithdrawalCredential.argsList]
        argRegs := ?_
        argFit := fun x hx => by
          dsimp only [a1] at hx
          simp only [HasEth1WithdrawalCredential.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · have hf := hEnt.2.1; unfold Fits at hf; omega
          · exact BitVec.isLt _
        spAligned := by rw [show e1.cpu.reg 2 = s7.reg 2#5 from rfl, hSp7_nat]; omega
        stackBound := rfl
        stackRAM := by rw [show e1.cpu.reg 2 = s7.reg 2#5 from rfl, hSp7_nat]; omega
        raEven := hRa7Even
        stackApart := fun p hst => by exfalso; simp only [stack, e1] at hst; omega
        dataApart := fun p hw hi => (hC1Props p hi).2.1 (he1OutSubStack p hw)
        stackPerm := fun p hst => by exfalso; simp only [stack, e1] at hst; omega
        readPerm := fun p hr => hadmBase.readPerm p hr
        writePerm := fun p hw => hadmBase.stackPerm p (he1OutSubStack p hw) }
    · intro i hi
      rcases (by simp [HasEth1WithdrawalCredential.argsList] at hi; omega : i = 0 ∨ i = 1) with rfl | rfl
      · simpa [HasEth1WithdrawalCredential.argsList, addr] using hA0_7
      · have haddr1 : addr a1.out = e.cpu.reg 2#5 - 32#64 := by
          apply BitVec.eq_of_toNat_eq
          dsimp only [a1, addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
        simpa [HasEth1WithdrawalCredential.argsList, haddr1] using hA1_7
  obtain ⟨⟨⟨_f1Sail', _f1Cpu'⟩, _r1, _hExec1⟩, hUnique1⟩ :=
    Lantern.RISCV64.lantern_has_eth1_withdrawal_credential.equal e1 s7.mem a1 hEnt1 ⟨hfix1, hadm1⟩
  have hC1ImgRead : ∀ p, Within c1Base.toNat 16 p → e.canRead p 1 = true := fun p hp => (hC1Props p hp).1
  have hReadVal48 : e.canRead (addr (a.validator + 48)) 1 = true :=
    hadmBase.readPerm _ (by
      change Within a.validator 128 (addr (a.validator + 48))
      unfold Within
      have hnat : (addr (a.validator + 48)).toNat = a.validator + 48 := by
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hEnt.2.1; unfold Fits at *; omega)]
      rw [hnat]; omega)
  have hWin0 : RAMWindow (s7.reg 10#5 + 48#64) 1 := by
    rw [hA0_7, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, addr_add_nat]
    exact hCR _ hReadVal48
  have hCan0 : canReadSpan e.canRead (s7.reg 10#5 + 48#64) 1 = true := by
    rw [hA0_7, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, addr_add_nat]
    apply canReadSpan_of; intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; simpa [BitVec.add_zero] using hReadVal48
  obtain ⟨m8, he1_0, hB8, hA8⟩ :=
    e1Step_0 m7 s7 c1Base hBoard7 hAgree7 hC1Win hC1Align hC1ImgRead hMem7_c1
      (by simpa [BitVec.add_zero] using hPc7) hWin0 hCan0
  let es1 := cpuStep s7 e1Inst0
  have hes1_def : es1 = cpuPut (cpuAdvance s7 4) 12#5 ((s7.mem (s7.reg 10#5 + 48#64)).zeroExtend 64) := rfl
  have hEPc1 : es1.pc = c1Base + BitVec.ofNat 64 4 := by
    rw [hes1_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hPc7]
  have hEMem1 : ∀ i < 16, es1.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec :=
    fun i hi => by rw [hes1_def, cpuPut_mem, cpuAdvance_mem]; exact hMem7_c1 i hi
  obtain ⟨m9, he1_1, hB9, hA9⟩ :=
    e1Step_1 m8 es1 c1Base hB8 hA8 hC1Win hC1Align hC1ImgRead hEMem1 hEPc1
  let es2 := cpuStep es1 e1Inst1
  have hes2_def : es2 = cpuPut (cpuAdvance es1 2) 12#5 (es1.reg 12#5 + 0xffffffffffffffff#64) := rfl
  have hEPc2 : es2.pc = c1Base + BitVec.ofNat 64 6 := by
    rw [hes2_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hEPc1, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 4 + BitVec.ofNat 64 2 = BitVec.ofNat 64 6 from by decide]
  have hEMem2 : ∀ i < 16, es2.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec :=
    fun i hi => by rw [hes2_def, cpuPut_mem, cpuAdvance_mem]; exact hEMem1 i hi
  obtain ⟨m10, he1_2, hB10, hA10⟩ :=
    e1Step_2 m9 es2 c1Base hB9 hA9 hC1Win hC1Align hC1ImgRead hEMem2 hEPc2
  let es3 := cpuStep es2 e1Inst2
  have hes3_def : es3 = cpuPut (cpuAdvance es2 4) 12#5 (if (es2.reg 12#5).toNat < 1 then 1#64 else 0#64) := rfl
  have hEPc3 : es3.pc = c1Base + BitVec.ofNat 64 10 := by
    rw [hes3_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hEPc2, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 6 + BitVec.ofNat 64 4 = BitVec.ofNat 64 10 from by decide]
  have hEMem3 : ∀ i < 16, es3.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec :=
    fun i hi => by rw [hes3_def, cpuPut_mem, cpuAdvance_mem]; exact hEMem2 i hi
  have hEA1_3 : es3.reg 11#5 = e.cpu.reg 2#5 - 32#64 := by
    have h1 : es1.reg 11#5 = e.cpu.reg 2#5 - 32#64 := by
      rw [hes1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1_7
    have h2 : es2.reg 11#5 = e.cpu.reg 2#5 - 32#64 := by
      rw [hes2_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h1
    rw [hes3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h2
  have hEWin3 : RAMWindow (es3.reg 11#5) 8 := by
    rw [hEA1_3]
    have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    unfold RAMWindow; rw [BitVec.toNat_sub_of_le h32]; simp only [BitVec.toNat_ofNat]; omega
  have hEAlign3 : (es3.reg 11#5).toNat % 8 = 0 := by
    rw [hEA1_3]
    have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [BitVec.toNat_sub_of_le h32]; simp only [BitVec.toNat_ofNat]
    have := hadmBase.spAligned; omega
  obtain ⟨m11, he1_3, hB11, hA11⟩ :=
    e1Step_3 m10 es3 c1Base hB10 hA10 hC1Win hC1Align hC1ImgRead hEMem3 hEPc3 hEWin3 hEAlign3
  let es4 := cpuStep es3 e1Inst3
  have hes4_def : es4 = { cpuAdvance es3 2 with mem := store64Mem es3.mem (es3.reg 11#5) (es3.reg 12#5) } := rfl
  have hEPc4 : es4.pc = c1Base + BitVec.ofNat 64 12 := by
    rw [hes4_def]; simp only [cpuAdvance, hEPc3]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 10 + BitVec.ofNat 64 2 = BitVec.ofNat 64 12 from by decide]
  have hEMem4 : ∀ i < 16, es4.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec := by
    intro i hi
    have hnot : ¬Within (es3.reg 11#5).toNat 8 (c1Base + BitVec.ofNat 64 i) := by
      intro hw; unfold Within at hw
      have hC1NW := hC1Win.noWrap
      have hcw : Within c1Base.toNat 16 (c1Base + BitVec.ofNat 64 i) := by
        unfold Within
        have hnat : (c1Base + BitVec.ofNat 64 i).toNat = c1Base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hnat]; omega
      apply (hC1Props _ hcw).2.1
      have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
      have hn : (es3.reg 11#5).toNat = (e.cpu.reg 2#5).toNat - 32 := by
        rw [hEA1_3, BitVec.toNat_sub_of_le h32]; rfl
      rw [hn] at hw
      unfold stack
      have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
      rw [hr2, hStackBound]; omega
    rw [hes4_def]; dsimp only
    rw [store64Mem_outside es3.mem (es3.reg 11#5) (es3.reg 12#5) hEWin3.noWrap _ hnot]
    exact hEMem3 i hi
  obtain ⟨m12, he1_4, hB12, hA12⟩ :=
    e1Step_4 m11 es4 c1Base hB11 hA11 hC1Win hC1Align hC1ImgRead hEMem4 hEPc4
  let es5 := cpuStep es4 e1Inst4
  have hes5_def : es5 = cpuPut (cpuAdvance es4 2) 10#5 0#64 := rfl
  have hEPc5 : es5.pc = c1Base + BitVec.ofNat 64 14 := by
    rw [hes5_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hEPc4, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 12 + BitVec.ofNat 64 2 = BitVec.ofNat 64 14 from by decide]
  have hERa5 : es5.reg 1#5 = e.base + BitVec.ofNat 64 18 := by
    have h1 : es1.reg 1#5 = e.base + BitVec.ofNat 64 18 := by
      rw [hes1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hRa7
    have h2 : es2.reg 1#5 = e.base + BitVec.ofNat 64 18 := by
      rw [hes2_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h1
    have h3 : es3.reg 1#5 = e.base + BitVec.ofNat 64 18 := by
      rw [hes3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h2
    have h4 : es4.reg 1#5 = e.base + BitVec.ofNat 64 18 := by
      rw [hes4_def, cpu_with_mem_reg, cpuAdvance_reg]; exact h3
    rw [hes5_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h4
  have hERa5Even : (es5.reg 1#5).toNat % 2 = 0 := by rw [hERa5, ← hRa7]; exact hRa7Even
  have hEMem5 : ∀ i < 16, es5.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec :=
    fun i hi => by rw [hes5_def, cpuPut_mem, cpuAdvance_mem]; exact hEMem4 i hi
  obtain ⟨f1Sail, he1_5, hBF1, hAF1⟩ :=
    e1Step_5 m12 es5 c1Base hB12 hA12 hC1Win hC1Align hC1ImgRead hEMem5 hEPc5 hERa5Even
  let f1Cpu := cpuStep es5 e1Inst5
  have hf1_eq_e1 : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep es5 e1Inst5 = f1Cpu := by
    change { es5 with pc := es5.reg 1#5 &&& ~~~(1 : Addr) } = { es5 with pc := es5.reg 1#5 }
    rw [mask1_eq_of_even _ hERa5Even]
  have hAF1_e1 : StateAgrees e.canRead f1Sail (Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep es5 e1Inst5) := by
    rwa [hf1_eq_e1]
  let evsE1 : List Event :=
    [⟨s7.pc, s7.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt s7 e1Inst0, none⟩,
     ⟨es1.pc, es1.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt es1 e1Inst1, none⟩,
     ⟨es2.pc, es2.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt es2 e1Inst2, none⟩,
     ⟨es3.pc, es3.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt es3 e1Inst3, none⟩,
     ⟨es4.pc, es4.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt es4 e1Inst4, none⟩,
     ⟨es5.pc, es5.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt es5 e1Inst5, none⟩]
  have hwE1 : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.SailWalk e.canRead m7 s7 f1Sail (Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep es5 e1Inst5) evsE1 :=
    .step (fun h => by cases h) he1_0 rfl hA8
      (.step (fun h => by cases h) he1_1 rfl hA9
        (.step (fun h => by cases h) he1_2 rfl hA10
          (.step (fun h => by cases h) he1_3 rfl hA11
            (.step (fun h => by cases h) he1_4 rfl hA12
              (.last rfl he1_5 rfl hAF1_e1)))))
  have hwE1_exec : Exec e1 ⟨f1Sail, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep es5 e1Inst5⟩
      (project e1 (Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep es5 e1Inst5) evsE1) := ⟨evsE1, hwE1, rfl⟩
  obtain ⟨hMatch1, hRet1⟩ := hUnique1 ⟨f1Sail, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep es5 e1Inst5⟩ _ hwE1_exec
  have hf1_eq_f : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep es5 e1Inst5 = f1Cpu := hf1_eq_e1
  have hPcF1 : f1Cpu.pc = e.base + BitVec.ofNat 64 18 := by
    change es5.reg 1#5 = _; exact hERa5
  have hSpF1 : f1Cpu.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    have := hRet1.2 2 (by simp [lp64dPreservedRegs])
    rw [hf1_eq_f] at this
    change f1Cpu.reg 2#5 = s7.reg 2#5 at this
    rw [this, hSp7]
  have hPresF1 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → f1Cpu.reg (BitVec.ofNat 5 r) = s7.reg (BitVec.ofNat 5 r) := by
    intro r hr _; have := hRet1.2 r hr; rwa [hf1_eq_f] at this
  have hNotWithin48_val48 : ¬Within (s7.reg 2#5).toNat 48 (addr (a.validator + 48)) := by
    intro hw
    have hst : stack e (addr (a.validator + 48)) := by
      unfold stack; unfold Within at hw
      have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
      rw [hr2, hStackBound]; rw [hSp7_nat] at hw; omega
    apply (hadmBase.stackApart _ hst).2.1
    change Within a.validator 128 (addr (a.validator + 48))
    unfold Within
    have hnat : (addr (a.validator + 48)).toNat = a.validator + 48 := by
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hEnt.2.1; unfold Fits at *; omega)]
    rw [hnat]; omega
  have hBool1Eq : HasEth1WithdrawalCredential.hasEth1Bool s7.mem a1 =
      HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ := by
    rw [HasEth1WithdrawalCredential.hasEth1Bool_eq, HasEth1WithdrawalCredential.hasEth1Bool_eq,
      hOutside48 _ hNotWithin48_val48]
  have hOut1 : HoldsU64 f1Cpu.mem (e.cpu.reg 2#5 - 32#64).toNat
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1 else 0) := by
    have hu := hMatch1.result.2
    dsimp only [HasEth1WithdrawalCredential.spec, HasEth1WithdrawalCredential.result, project] at hu
    rw [hf1_eq_f, hBool1Eq] at hu
    exact hu
  have hUnch1 : ∀ p, ¬Within a1.out 8 p → f1Cpu.mem p = s7.mem p := by
    intro p hnw
    have := hMatch1.unchanged p hnw (by simp [HasEth1WithdrawalCredential.spec])
      (by intro hst; change stack e1 p at hst; unfold stack at hst; dsimp only [e1] at hst; omega)
    dsimp only [project] at this
    rwa [hf1_eq_f] at this
  have hMemF1_val : ∀ j < 8, f1Cpu.mem (s7.reg 2#5 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hUnch1 _ (by
      intro hw; unfold Within at hw
      have hjn : (s7.reg 2#5 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 48 + j := by
        rw [BitVec.toNat_add, hSp7_nat, BitVec.toNat_ofNat, show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [ha1n, hjn] at hw; omega)]
    exact hMem7_val j hj
  have hMemF1_out : ∀ j < 8, f1Cpu.mem (s7.reg 2#5 + 8#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hUnch1 _ (by
      intro hw; unfold Within at hw
      have hjn : (s7.reg 2#5 + 8#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 40 + j := by
        rw [BitVec.toNat_add, BitVec.toNat_add, hSp7_nat, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat, show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ha1n, hjn] at hw; omega)]
    exact hMem7_out j hj
  have hMemF1_ra : ∀ j < 8, f1Cpu.mem (s7.reg 2#5 + 32#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hUnch1 _ (by
      intro hw; unfold Within at hw
      have hjn : (s7.reg 2#5 + 32#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
        rw [BitVec.toNat_add, BitVec.toNat_add, hSp7_nat, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat, show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ha1n, hjn] at hw; omega)]
    exact hMem7_ra j hj
  have hMemF1_c2 : ∀ i < C2Bytes.size, f1Cpu.mem (c2Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i := by
    intro i hi
    rw [hUnch1 _ (fun hw => (hC2Props _ (by
      unfold Within
      have hsz : C2Bytes.size = 22 := rfl
      have hnat : (c2Base + BitVec.ofNat 64 i).toNat = c2Base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat]; omega)).2.1 (he1OutSubStack _ hw))]
    exact hMem7_c2 i hi
  have hMemF1_c3 : ∀ i < C3Bytes.size, f1Cpu.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec := by
    intro i hi
    rw [hUnch1 _ (fun hw => (hC3Props _ (by
      unfold Within
      have hsz : C3Bytes.size = 16 := rfl
      have hnat : (c3Base + BitVec.ofNat 64 i).toNat = c3Base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat]; omega)).2.1 (he1OutSubStack _ hw))]
    exact hMem7_c3 i hi
  have hMemF1_caller : ∀ i < 56, f1Cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi
    rw [hUnch1 _ (fun hw => (hadmBase.stackApart _ (he1OutSubStack _ hw)).1 (by
      unfold image Within
      have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat, hText]; have hsz : bytes0.size = 56 := rfl; omega))]
    exact hMem7_caller i hi
  have hOutsideF1_48 : ∀ p, ¬Within (s7.reg 2#5).toNat 48 p → f1Cpu.mem p = m p := by
    intro p hp
    rw [hUnch1 p (fun hw => hp (he1OutSubFrame p hw)), hOutside48 p hp]
  have hes1_sp : es1.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hes1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp7
  have hes2_sp : es2.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hes2_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hes1_sp
  have hes3_sp : es3.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hes3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hes2_sp
  have hes4_sp : es4.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hes4_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hes3_sp
  have hes5_sp : es5.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hes5_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hes4_sp
  exact ⟨m8, m9, m10, m11, m12, es1, es2, es3, es4, es5, f1Cpu, f1Sail, _,
    he1_0, he1_1, he1_2, he1_3, he1_4, he1_5,
    hA8, hA9, hA10, hA11, hA12, hAF1, hBF1,
    rfl, rfl, rfl, rfl, rfl, rfl,
    hes1_sp, hes2_sp, hes3_sp, hes4_sp, hes5_sp, hEA1_3,
    rfl, hPcF1, hSpF1, hPresF1, hOut1,
    hMemF1_val, hMemF1_out, hMemF1_ra, hMemF1_c2, hMemF1_c3, hMemF1_caller, hOutsideF1_48⟩

set_option maxHeartbeats 2000000 in
private theorem eval_c2_phase (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (c2Base c3Base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (hi3 : BitVec 20) (lo3 : BitVec 12)
    (mInit : SailMachine) (sInit : CPU)
    (hText : e.textBytes = bytes0.size)
    (hCR : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hBase4 : e.base.toNat % 4 = 0)
    (hName3 : e.calleeName c3Base = "lantern_is_compounding_withdrawal_credential")
    (hReloc3 : (c2Base + 8#64 + (hi3.signExtend 64 <<< 12)) + lo3.signExtend 64 = c3Base)
    (hC2Win : RAMWindow c2Base 24) (hC2Align : c2Base.toNat % 4 = 0)
    (hC2Pad22 : e.canRead (c2Base + 22#64) 1 = true)
    (hC2Pad23 : e.canRead (c2Base + 23#64) 1 = true)
    (hC2Props : ∀ p, Within c2Base.toNat 22 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hC2Disj3 : ∀ p, Within c2Base.toNat 24 p → ¬Within c3Base.toNat 16 p)
    (hC3Win : RAMWindow c3Base 16) (hC3Align : c3Base.toNat % 4 = 0)
    (hC3Props : ∀ p, Within c3Base.toNat 16 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hNoWrapBase : e.base.toNat + 56 ≤ 2 ^ 64)
    (hNoWrapC2 : c2Base.toNat + 24 ≤ 2 ^ 64) (hNoWrapC3 : c3Base.toNat + 16 ≤ 2 ^ 64)
    (hSpRange : 0x80000000 + 64 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (hBoardInit : ScalarBoard mInit) (hAgreeInit : StateAgrees e.canRead mInit sInit)
    (hPcInit : sInit.pc = c2Base) (hRaInit : sInit.reg 1#5 = e.base + BitVec.ofNat 64 36)
    (hSpInit : sInit.reg 2#5 = e.cpu.reg 2#5 - 48#64)
    (hSpInit_nat : (sInit.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 48)
    (hA0_Init : sInit.reg 10#5 = addr a.validator) (hA1_Init : sInit.reg 11#5 = addr a.out)
    (hMemInit_ra : ∀ j < 8, sInit.mem (sInit.reg 2#5 + 32#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8)
    (hMemInit_c2 : ∀ i < C2Bytes.size, sInit.mem (c2Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i)
    (hMemInit_c3 : ∀ i < C3Bytes.size, sInit.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)
    (hMemInit_caller : ∀ i < 56, sInit.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hOutside48 : ∀ p, ¬Within (sInit.reg 2#5).toNat 48 p → sInit.mem p = m p) :
    ∃ (mc1 mc2 mc3 mc4 mc5 mc6 mc7 mc8 mc9 mc10 mc11 mc12 mc13 : SailMachine)
      (cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cs12 cs13 f2Cpu : CPU)
      (f2Sail : SailMachine) (evs2 : List Event),
      stepScalar.run mInit = .ok (some c2Inst0) mc1 ∧
      stepScalar.run mc1 = .ok (some c2Inst1) mc2 ∧
      stepScalar.run mc2 = .ok (some c2Inst2) mc3 ∧
      stepScalar.run mc3 = .ok (some (c2Inst3 hi3)) mc4 ∧
      stepScalar.run mc4 = .ok (some (c2Inst4 lo3)) mc5 ∧
      stepScalar.run mc5 = .ok (some c3Inst0) mc6 ∧
      stepScalar.run mc6 = .ok (some c3Inst1) mc7 ∧
      stepScalar.run mc7 = .ok (some c3Inst2) mc8 ∧
      stepScalar.run mc8 = .ok (some c3Inst3) mc9 ∧
      stepScalar.run mc9 = .ok (some c3Inst4) mc10 ∧
      stepScalar.run mc10 = .ok (some c3Inst5) mc11 ∧
      stepScalar.run mc11 = .ok (some c2Inst5) mc12 ∧
      stepScalar.run mc12 = .ok (some c2Inst6) mc13 ∧
      stepScalar.run mc13 = .ok (some c2Inst7) f2Sail ∧
      StateAgrees e.canRead mc1 cs1 ∧
      StateAgrees e.canRead mc2 cs2 ∧
      StateAgrees e.canRead mc3 cs3 ∧
      StateAgrees e.canRead mc4 cs4 ∧
      StateAgrees e.canRead mc5 cs5 ∧
      StateAgrees e.canRead mc6 cs6 ∧
      StateAgrees e.canRead mc7 cs7 ∧
      StateAgrees e.canRead mc8 cs8 ∧
      StateAgrees e.canRead mc9 cs9 ∧
      StateAgrees e.canRead mc10 cs10 ∧
      StateAgrees e.canRead mc11 cs11 ∧
      StateAgrees e.canRead mc12 cs12 ∧
      StateAgrees e.canRead mc13 cs13 ∧
      StateAgrees e.canRead f2Sail f2Cpu ∧
      ScalarBoard f2Sail ∧
      cs1 = cpuStep sInit c2Inst0 ∧
      cs2 = cpuStep cs1 c2Inst1 ∧
      cs3 = cpuStep cs2 c2Inst2 ∧
      cs4 = cpuStep cs3 (c2Inst3 hi3) ∧
      cs5 = cpuStep cs4 (c2Inst4 lo3) ∧
      cs6 = cpuStep cs5 c3Inst0 ∧
      cs7 = cpuStep cs6 c3Inst1 ∧
      cs8 = cpuStep cs7 c3Inst2 ∧
      cs9 = cpuStep cs8 c3Inst3 ∧
      cs10 = cpuStep cs9 c3Inst4 ∧
      cs11 = cpuStep cs10 c3Inst5 ∧
      cs12 = cpuStep cs11 c2Inst5 ∧
      cs13 = cpuStep cs12 c2Inst6 ∧
      f2Cpu = cpuStep cs13 c2Inst7 ∧
      evs2 = [mkEvent sInit c2Inst0, mkEvent cs1 c2Inst1, mkEvent cs2 c2Inst2, mkEvent cs3 (c2Inst3 hi3),
              mkEvent cs4 (c2Inst4 lo3), mkEvent cs5 c3Inst0, mkEvent cs6 c3Inst1, mkEvent cs7 c3Inst2,
              mkEvent cs8 c3Inst3, mkEvent cs9 c3Inst4, mkEvent cs10 c3Inst5, mkEvent cs11 c2Inst5,
              mkEvent cs12 c2Inst6, mkEvent cs13 c2Inst7] ∧
      cs1.reg 2#5 = e.cpu.reg 2#5 - 64#64 ∧
      cs5.reg 10#5 = addr (a.validator + 48) ∧
      cs8.reg 11#5 = addr a.out ∧
      cs11.reg 2#5 = e.cpu.reg 2#5 - 64#64 ∧
      cs4.reg 1#5 + lo3.signExtend 64 = c3Base ∧
      (∀ ev ∈ evs2, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 64) ∧
      f2Cpu.pc = e.base + BitVec.ofNat 64 36 ∧
      f2Cpu.reg 2#5 = e.cpu.reg 2#5 - 48#64 ∧
      f2Cpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → f2Cpu.reg (BitVec.ofNat 5 r) = sInit.reg (BitVec.ofNat 5 r)) ∧
      HoldsU64 f2Cpu.mem a.out
        (if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ then 1 else 0) ∧
      (∀ j < 8, f2Cpu.mem (sInit.reg 2#5 + 32#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8) ∧
      (∀ i < 56, f2Cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
      (∀ p, ¬Within a.out 8 p → ¬Within (e.cpu.reg 2#5 - 64#64).toNat 64 p → f2Cpu.mem p = m p) := by
  have hStackBound : e.bound = 64 := by simpa [spec] using hadmBase.stackBound
  let a2 : HasCompoundingWithdrawalCredential.Args := ⟨a.validator, a.out⟩
  let e2 : Env :=
    { sail := mInit
      cpu := sInit
      base := c2Base
      textBytes := 22
      entryOffset := 0
      bound := 16
      calleeName := e.calleeName
      view := StateAgrees e.canRead mInit sInit
      board := ScalarBoard mInit
      placed := RAMWindow c2Base 24 ∧ c2Base.toNat % 4 = 0 ∧
        e.canRead (c2Base + 22#64) 1 = true ∧ e.canRead (c2Base + 23#64) 1 = true ∧
        ∀ i < 22, sInit.mem (c2Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i
      imageRead := ∀ p, Within c2Base.toNat 22 p → e.canRead p 1 = true
      canRead := e.canRead
      canWrite := e.canWrite
      execRun := Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk e.canRead 0 }
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := hadmBase.spAligned
  have hStack2SubStack : ∀ p, stack e2 p → stack e p := by
    intro p hp; unfold stack at hp ⊢
    dsimp only [e2] at hp
    have hs2 : (sInit.reg 2).toNat = (sInit.reg 2#5).toNat := rfl
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [hs2, hSpInit_nat] at hp; rw [hr2, hStackBound]; omega
  have hFrame48SubStack : ∀ p, Within (sInit.reg 2#5).toNat 48 p → stack e p := by
    intro p hp; unfold stack; unfold Within at hp
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [hSpInit_nat] at hp; rw [hr2, hStackBound]; omega
  have hStack2Disj48 : ∀ p, stack e2 p → ¬Within (sInit.reg 2#5).toNat 48 p := by
    intro p hp h48; unfold stack at hp; unfold Within at h48
    dsimp only [e2] at hp
    have hs2 : (sInit.reg 2).toNat = (sInit.reg 2#5).toNat := rfl
    rw [hs2, hSpInit_nat] at hp; rw [hSpInit_nat] at h48; omega
  have hOut2Disj48 : ∀ p, Within a2.out 8 p → ¬Within (sInit.reg 2#5).toNat 48 p := by
    intro p hw h48
    exact (hadmBase.stackApart p (hFrame48SubStack p h48)).2.2 hw
  have hValDisj48 : ∀ p, Within a.validator 128 p → ¬Within (sInit.reg 2#5).toNat 48 p := by
    intro p hw h48
    exact (hadmBase.stackApart p (hFrame48SubStack p h48)).2.1 hw
  have hC2Sub24 : ∀ i < 22, Within c2Base.toNat 24 (c2Base + BitVec.ofNat 64 i) := by
    intro i hi; unfold Within
    have hnat : (c2Base + BitVec.ofNat 64 i).toNat = c2Base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hnat]; omega
  have hEnt2 : HasCompoundingWithdrawalCredential.spec.entry sInit.mem a2 := hEnt
  have hfix2' : Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.fixEnv e2 :=
    ⟨rfl, rfl, rfl, rfl, rfl, hCR, rfl, c3Base, hi3, lo3,
      rfl, hName3, hReloc3, rfl, hC3Win, hC3Align,
      fun p hp => ⟨(hC3Props p hp).1, fun hs => (hC3Props p hp).2.1 (hStack2SubStack p hs),
        fun him => hC2Disj3 p (by unfold image Within at him; dsimp only [e2] at him; unfold Within; omega) hp,
        (hC3Props p hp).2.2.2⟩,
      hMemInit_c3⟩
  have hRaInitEven : (sInit.reg 1#5).toNat % 2 = 0 := by
    rw [hRaInit, BitVec.toNat_add, show (36#64 : BitVec 64).toNat = 36 from rfl,
      Nat.mod_eq_of_lt (a := e.base.toNat + 36) (b := 2 ^ 64) (by omega)]
    omega
  have hadm2 : Admissible (HasCompoundingWithdrawalCredential.argsList a2) 16
      (HasCompoundingWithdrawalCredential.spec.readable sInit.mem a2)
      (HasCompoundingWithdrawalCredential.spec.writable sInit.mem a2) e2 sInit.mem := by
    refine
      { board := hBoardInit
        view := hAgreeInit
        placed := ⟨hC2Win, hC2Align, hC2Pad22, hC2Pad23, hMemInit_c2⟩
        imageRead := fun p hp => (hC2Props p hp).1
        memory := fun _ => rfl
        pc := by simpa [e2, BitVec.add_zero] using hPcInit
        argCount := by simp [HasCompoundingWithdrawalCredential.argsList]
        argRegs := ?_
        argFit := fun x hx => by
          dsimp only [a2] at hx
          simp only [HasCompoundingWithdrawalCredential.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · have hf := hEnt.2.1; unfold Fits at hf; omega
          · have hf := hEnt.2.2.2.1; unfold Fits at hf; omega
        spAligned := by rw [show e2.cpu.reg 2 = sInit.reg 2#5 from rfl, hSpInit_nat]; omega
        stackBound := rfl
        stackRAM := by rw [show e2.cpu.reg 2 = sInit.reg 2#5 from rfl, hSpInit_nat]; omega
        raEven := hRaInitEven
        stackApart := fun p hst => ⟨fun him => (hC2Props p him).2.1 (hStack2SubStack p hst),
          (hadmBase.stackApart p (hStack2SubStack p hst)).2.1,
          (hadmBase.stackApart p (hStack2SubStack p hst)).2.2⟩
        dataApart := fun p hw hi => (hC2Props p hi).2.2.2 (hadmBase.writePerm p hw).2
        stackPerm := fun p hst => hadmBase.stackPerm p (hStack2SubStack p hst)
        readPerm := fun p hr => hadmBase.readPerm p hr
        writePerm := fun p hw => hadmBase.writePerm p hw }
    · intro i hi
      rcases (by simp [HasCompoundingWithdrawalCredential.argsList] at hi; omega : i = 0 ∨ i = 1) with rfl | rfl
      · simpa [HasCompoundingWithdrawalCredential.argsList, addr] using hA0_Init
      · simpa [HasCompoundingWithdrawalCredential.argsList, addr] using hA1_Init
  obtain ⟨⟨⟨_f2Sail', _f2Cpu'⟩, _r2, _hExec2⟩, hUnique2⟩ :=
    Lantern.RISCV64.lantern_has_compounding_withdrawal_credential.equal e2 sInit.mem a2 hEnt2 ⟨hfix2', hadm2⟩
  have hC2ImgRead : ∀ p, Within c2Base.toNat 22 p → e.canRead p 1 = true := fun p hp => (hC2Props p hp).1
  have hC3ImgRead : ∀ p, Within c3Base.toNat 16 p → e.canRead p 1 = true := fun p hp => (hC3Props p hp).1
  -- Step 0 of c2: c.addi sp, -16
  obtain ⟨mc1, hcw0, hCB1, hCA1⟩ :=
    c2Step_0 mInit sInit c2Base hi3 lo3 hBoardInit hAgreeInit hC2Win hC2Align hC2ImgRead hMemInit_c2
      (by simpa [BitVec.add_zero] using hPcInit)
  obtain ⟨cs1, hcs1_our⟩ : ∃ cs1, cs1 = cpuStep sInit c2Inst0 := ⟨_, rfl⟩
  have hcs1_eq : cs1 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep sInit c2Inst0 := by rw [hcs1_our]; rfl
  have hCA1' : StateAgrees e.canRead mc1 cs1 := by rwa [← hcs1_eq] at hCA1
  have hcs1_def : cs1 = cpuPut (cpuAdvance sInit 2) 2#5 (sInit.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) := by rw [hcs1_our]; rfl
  have hCPc1 : cs1.pc = c2Base + BitVec.ofNat 64 2 := by
    rw [hcs1_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPcInit, ↓reduceIte]
  have hCRa1 : cs1.reg 1#5 = e.base + BitVec.ofNat 64 36 := by
    rw [hcs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hRaInit
  have hCSp1 : cs1.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hcs1_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hSpInit]
    apply BitVec.eq_of_toNat_eq
    have h48 : (48#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le h48, BitVec.toNat_sub_of_le h64,
      show (0x30#6 : BitVec 6).signExtend 64 = 0xfffffffffffffff0#64 from by decide,
      show (48#64 : BitVec 64).toNat = 48 from rfl,
      show (64#64 : BitVec 64).toNat = 64 from rfl]
    simp only [BitVec.toNat_ofNat]; omega
  have hCSp1_nat : (cs1.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 64 := by
    have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [hCSp1, BitVec.toNat_sub_of_le h64]; rfl
  have hCA0_1 : cs1.reg 10#5 = addr a.validator := by
    rw [hcs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_Init
  have hCA1_1 : cs1.reg 11#5 = addr a.out := by
    rw [hcs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1_Init
  have hCMem1_eq : cs1.mem = sInit.mem := by rw [hcs1_def, cpuPut_mem, cpuAdvance_mem]
  have hCMem1_c2 : ∀ i < 22, cs1.mem (c2Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i := by
    intro i hi; rw [hCMem1_eq]; exact hMemInit_c2 i hi
  -- Step 1 of c2: c.sdsp ra, 0(sp)
  have hC1Win : RAMWindow (cs1.reg 2#5) 8 := by unfold RAMWindow; rw [hCSp1_nat]; omega
  have hC1Align : (cs1.reg 2#5).toNat % 8 = 0 := by rw [hCSp1_nat]; omega
  obtain ⟨mc2, hcw1, hCB2, hCA2⟩ :=
    c2Step_1 mc1 cs1 c2Base hi3 lo3 hCB1 hCA1' hC2Win hC2Align hC2ImgRead hCMem1_c2 hCPc1 hC1Win hC1Align
  obtain ⟨cs2, hcs2_our⟩ : ∃ cs2, cs2 = cpuStep cs1 c2Inst1 := ⟨_, rfl⟩
  have hcs2_eq : cs2 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs1 c2Inst1 := by rw [hcs2_our]; rfl
  have hCA2' : StateAgrees e.canRead mc2 cs2 := by rwa [← hcs2_eq] at hCA2
  have hcs2_def : cs2 = { cpuAdvance cs1 2 with mem := store64Mem cs1.mem (cs1.reg 2#5) (cs1.reg 1#5) } := by rw [hcs2_our]; rfl
  have hCPc2 : cs2.pc = c2Base + BitVec.ofNat 64 4 := by
    rw [hcs2_def]; simp only [cpuAdvance, hCPc1]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 2 + BitVec.ofNat 64 2 = BitVec.ofNat 64 4 from by decide]
  have hCSp2 : cs2.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hcs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hCSp1
  have hCA0_2 : cs2.reg 10#5 = addr a.validator := by rw [hcs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hCA0_1
  have hCA1_2 : cs2.reg 11#5 = addr a.out := by rw [hcs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hCA1_1
  have hStack64_sub : ∀ p, Within (cs1.reg 2#5).toNat 8 p → stack e p := by
    intro p hp; unfold Within at hp; unfold stack
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [hCSp1_nat] at hp; rw [hr2, hStackBound]; omega
  have hCMem2_c2 : ∀ i < 22, cs2.mem (c2Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i := by
    intro i hi; rw [hcs2_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC1Win.noWrap _ (fun hw => (hC2Props _ (by
      unfold Within
      have hnat : (c2Base + BitVec.ofNat 64 i).toNat = c2Base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat]; omega)).2.1 (hStack64_sub _ hw))]
    exact hCMem1_c2 i hi
  have hCMem2_c3 : ∀ i < 16, cs2.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec := by
    intro i hi; rw [hcs2_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC1Win.noWrap _ (fun hw => (hC3Props _ (by
      unfold Within
      have hnat : (c3Base + BitVec.ofNat 64 i).toNat = c3Base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat]; omega)).2.1 (hStack64_sub _ hw))]
    rw [hCMem1_eq]; exact hMemInit_c3 i hi
  have hCMem2_sp64 : ∀ j < 8, cs2.mem (cs1.reg 2#5 + BitVec.ofNat 64 j) = (e.base + BitVec.ofNat 64 36).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hcs2_def]; dsimp only
    have hfit : Fits (cs1.reg 2#5).toNat 8 := hC1Win.noWrap
    have hsc : addr (cs1.reg 2#5).toNat = cs1.reg 2#5 :=
      BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have haddr : cs1.reg 2#5 + BitVec.ofNat 64 j = addr ((cs1.reg 2#5).toNat + j) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    have hst : store64Mem cs1.mem (addr (cs1.reg 2#5).toNat) (cs1.reg 1#5) (addr ((cs1.reg 2#5).toNat + j)) =
        (cs1.reg 1#5).extractLsb' (8 * j) 8 := Lantern.Proofs.RISCV64.SailData.Mem.store64Mem_byte _ _ _ hfit j hj
    rw [hsc] at hst
    rw [haddr, hst, hCRa1]
  -- Step 2 of c2: addi a0, a0, 48
  obtain ⟨mc3, hcw2, hCB3, hCA3⟩ :=
    c2Step_2 mc2 cs2 c2Base hi3 lo3 hCB2 hCA2' hC2Win hC2Align hC2ImgRead hCMem2_c2 hCPc2
  obtain ⟨cs3, hcs3_our⟩ : ∃ cs3, cs3 = cpuStep cs2 c2Inst2 := ⟨_, rfl⟩
  have hcs3_eq : cs3 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs2 c2Inst2 := by rw [hcs3_our]; rfl
  have hCA3' : StateAgrees e.canRead mc3 cs3 := by rwa [← hcs3_eq] at hCA3
  have hcs3_def : cs3 = cpuPut (cpuAdvance cs2 4) 10#5 (cs2.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) := by rw [hcs3_our]; rfl
  have hCPc3 : cs3.pc = c2Base + BitVec.ofNat 64 8 := by
    rw [hcs3_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc2, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = BitVec.ofNat 64 8 from by decide]
  have hCA0_3 : cs3.reg 10#5 = addr (a.validator + 48) := by
    rw [hcs3_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hCA0_2]
    apply BitVec.eq_of_toNat_eq
    have hf := hEnt.2.1; unfold Fits at hf
    rw [BitVec.toNat_add, addr, addr,
      show (0x030#12 : BitVec 12).signExtend 64 = 48#64 from by decide]
    simp only [BitVec.toNat_ofNat]
    omega
  have hCA1_3 : cs3.reg 11#5 = addr a.out := by
    rw [hcs3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA1_2
  have hCSp3 : cs3.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hcs3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp2
  have hCMem3_eq : cs3.mem = cs2.mem := by rw [hcs3_def, cpuPut_mem, cpuAdvance_mem]
  -- Step 3 of c2: auipc ra, hi3
  obtain ⟨mc4, hcw3, hCB4, hCA4⟩ :=
    c2Step_3 mc3 cs3 c2Base hi3 lo3 hCB3 hCA3' hC2Win hC2Align hC2ImgRead (by simpa [hCMem3_eq] using hCMem2_c2) hCPc3
  obtain ⟨cs4, hcs4_our⟩ : ∃ cs4, cs4 = cpuStep cs3 (c2Inst3 hi3) := ⟨_, rfl⟩
  have hcs4_eq : cs4 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs3 (c2Inst3 hi3) := by rw [hcs4_our]; rfl
  have hCA4' : StateAgrees e.canRead mc4 cs4 := by rwa [← hcs4_eq] at hCA4
  have hcs4_def : cs4 = cpuPut (cpuAdvance cs3 4) 1#5 (cs3.pc + (hi3 +++ 0#12).signExtend 64) := by rw [hcs4_our]; rfl
  have hCPc4 : cs4.pc = c2Base + BitVec.ofNat 64 12 := by
    rw [hcs4_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc3, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofNat 64 4 = BitVec.ofNat 64 12 from by decide]
  have hCTarget4 : cs4.reg 1#5 + lo3.signExtend 64 = c3Base := by
    have hRa4 : cs4.reg 1#5 = c2Base + 8#64 + (hi3 +++ 0#12).signExtend 64 := by
      rw [hcs4_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hCPc3]
    rw [hRa4, signExtend_auipc_shift]; exact hReloc3
  have hCTarget4Mod : (cs4.reg 1#5 + lo3.signExtend 64).toNat % 2 = 0 := by rw [hCTarget4]; omega
  have hCSp4 : cs4.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hcs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp3
  have hCA0_4 : cs4.reg 10#5 = addr (a.validator + 48) := by
    rw [hcs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA0_3
  have hCA1_4 : cs4.reg 11#5 = addr a.out := by
    rw [hcs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA1_3
  have hCMem4_eq : cs4.mem = cs2.mem := by rw [hcs4_def, cpuPut_mem, cpuAdvance_mem, hCMem3_eq]
  -- Step 4 of c2: jalr ra, lo3(ra)
  obtain ⟨mc5, hcw4, hCB5, hCA5⟩ :=
    c2Step_4 mc4 cs4 c2Base hi3 lo3 hCB4 hCA4' hC2Win hC2Align hC2ImgRead (by simpa [hCMem4_eq] using hCMem2_c2) hCPc4 hCTarget4Mod
  obtain ⟨cs5, hcs5_our⟩ : ∃ cs5, cs5 = cpuStep cs4 (c2Inst4 lo3) := ⟨_, rfl⟩
  have hcs5_eq : cs5 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs4 (c2Inst4 lo3) := by rw [hcs5_our]; rfl
  have hCA5' : StateAgrees e.canRead mc5 cs5 := by rwa [← hcs5_eq] at hCA5
  have hcs5_def : cs5 = { cpuPut cs4 1#5 (cpuAdvance cs4 4).pc with
      pc := Sail.BitVec.update (cs4.reg 1#5 + lo3.signExtend 64) 0 0#1 } := by rw [hcs5_our]; rfl
  have hCPc5 : cs5.pc = c3Base := by
    rw [hcs5_def]; dsimp only
    rw [sail_update_even _ hCTarget4Mod, hCTarget4]
  have hCRa5 : cs5.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_reg]
    simp only [show ((1#5 : Reg) = 0) = False from by decide, ↓reduceIte, cpuAdvance, hCPc4]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 12 + BitVec.ofNat 64 4 = BitVec.ofNat 64 16 from by decide]
  have hCSp5 : cs5.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp4
  have hCA0_5 : cs5.reg 10#5 = addr (a.validator + 48) := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA0_4
  have hCA1_5 : cs5.reg 11#5 = addr a.out := by
    rw [hcs5_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA1_4
  have hCMem5_eq : cs5.mem = cs2.mem := by rw [hcs5_def, cpu_with_pc_mem, cpuPut_mem, hCMem4_eq]
  -- Step 0 of c3: lbu a2, 0(a0)
  have hC3ReadVal48 : e.canRead (addr (a.validator + 48)) 1 = true :=
    hadmBase.readPerm _ (by
      change Within a.validator 128 (addr (a.validator + 48))
      unfold Within
      have hf := hEnt.2.1; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hC3Win0 : RAMWindow (cs5.reg 10#5) 1 := by rw [hCA0_5]; exact hCR _ hC3ReadVal48
  have hC3Can0 : canReadSpan e.canRead (cs5.reg 10#5) 1 = true := by
    rw [hCA0_5]; apply canReadSpan_of; intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; simpa [BitVec.add_zero] using hC3ReadVal48
  obtain ⟨mc6, hcw5, hCB6, hCA6⟩ :=
    c3Step_0 mc5 cs5 c3Base hCB5 hCA5' hC3Win hC3Align hC3ImgRead (by simpa [hCMem5_eq] using hCMem2_c3)
      (by simpa [BitVec.add_zero] using hCPc5) hC3Win0 hC3Can0
  obtain ⟨cs6, hcs6_our⟩ : ∃ cs6, cs6 = cpuStep cs5 c3Inst0 := ⟨_, rfl⟩
  have hcs6_eq : cs6 = Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs5 c3Inst0 := by rw [hcs6_our]; rfl
  have hCA6' : StateAgrees e.canRead mc6 cs6 := by rwa [← hcs6_eq] at hCA6
  have hcs6_def : cs6 = cpuPut (cpuAdvance cs5 4) 12#5 ((cs5.mem (cs5.reg 10#5)).zeroExtend 64) := by rw [hcs6_our]; rfl
  have hCPc6 : cs6.pc = c3Base + BitVec.ofNat 64 4 := by
    rw [hcs6_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc5, ↓reduceIte]
  have hCRa6 : cs6.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by
    rw [hcs6_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCRa5
  have hCSp6 : cs6.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hcs6_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp5
  have hCA1_6 : cs6.reg 11#5 = addr a.out := by
    rw [hcs6_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA1_5
  have hCMem6_eq : cs6.mem = cs2.mem := by rw [hcs6_def, cpuPut_mem, cpuAdvance_mem, hCMem5_eq]
  -- Step 1 of c3: c.addi a2, -2
  obtain ⟨mc7, hcw6, hCB7, hCA7⟩ :=
    c3Step_1 mc6 cs6 c3Base hCB6 hCA6' hC3Win hC3Align hC3ImgRead (by simpa [hCMem6_eq] using hCMem2_c3) hCPc6
  obtain ⟨cs7, hcs7_our⟩ : ∃ cs7, cs7 = cpuStep cs6 c3Inst1 := ⟨_, rfl⟩
  have hcs7_eq : cs7 = Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs6 c3Inst1 := by rw [hcs7_our]; rfl
  have hCA7' : StateAgrees e.canRead mc7 cs7 := by rwa [← hcs7_eq] at hCA7
  have hcs7_def : cs7 = cpuPut (cpuAdvance cs6 2) 12#5 (cs6.reg 12#5 + (0x3e#6 : BitVec 6).signExtend 64) := by rw [hcs7_our]; rfl
  have hCPc7 : cs7.pc = c3Base + BitVec.ofNat 64 6 := by
    rw [hcs7_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc6, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 4 + BitVec.ofNat 64 2 = BitVec.ofNat 64 6 from by decide]
  have hCRa7 : cs7.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by
    rw [hcs7_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCRa6
  have hCSp7 : cs7.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hcs7_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp6
  have hCA1_7 : cs7.reg 11#5 = addr a.out := by
    rw [hcs7_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA1_6
  have hCMem7_eq : cs7.mem = cs2.mem := by rw [hcs7_def, cpuPut_mem, cpuAdvance_mem, hCMem6_eq]
  -- Step 2 of c3: sltiu a2, a2, 1
  obtain ⟨mc8, hcw7, hCB8, hCA8⟩ :=
    c3Step_2 mc7 cs7 c3Base hCB7 hCA7' hC3Win hC3Align hC3ImgRead (by simpa [hCMem7_eq] using hCMem2_c3) hCPc7
  obtain ⟨cs8, hcs8_our⟩ : ∃ cs8, cs8 = cpuStep cs7 c3Inst2 := ⟨_, rfl⟩
  have hcs8_eq : cs8 = Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs7 c3Inst2 := by rw [hcs8_our]; rfl
  have hCA8' : StateAgrees e.canRead mc8 cs8 := by rwa [← hcs8_eq] at hCA8
  have hcs8_def : cs8 = cpuPut (cpuAdvance cs7 4) 12#5 (if (cs7.reg 12#5).toNat < 1 then 1#64 else 0#64) := by rw [hcs8_our]; rfl
  have hCPc8 : cs8.pc = c3Base + BitVec.ofNat 64 10 := by
    rw [hcs8_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc7, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 6 + BitVec.ofNat 64 4 = BitVec.ofNat 64 10 from by decide]
  have hCA1_8 : cs8.reg 11#5 = addr a.out := by
    rw [hcs8_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA1_7
  have hCSp8 : cs8.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hcs8_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp7
  have hCRa8 : cs8.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by
    rw [hcs8_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCRa7
  have hCMem8_eq : cs8.mem = cs2.mem := by rw [hcs8_def, cpuPut_mem, cpuAdvance_mem, hCMem7_eq]
  -- Step 3 of c3: c.sd a2, 0(a1)
  have hC3OutWin : RAMWindow (cs8.reg 11#5) 8 := by
    rw [hCA1_8]
    have hf := hEnt.2.2.2.1; unfold Fits at hf
    have hw0' : Within a.out 8 (addr a.out) := by
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out) (b := 2 ^ 64) (by omega)]; omega
    have hw7' : Within a.out 8 (addr (a.out + 7)) := by
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out + 7) (b := 2 ^ 64) (by omega)]; omega
    have hw0 := hCR _ (hadmBase.writePerm (addr a.out) hw0').1
    have hw7 := hCR _ (hadmBase.writePerm (addr (a.out + 7)) hw7').1
    unfold RAMWindow at hw0 hw7 ⊢
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out) (b := 2 ^ 64) (by omega)] at hw0 ⊢
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out + 7) (b := 2 ^ 64) (by omega)] at hw7
    omega
  have hC3OutAlign : (cs8.reg 11#5).toNat % 8 = 0 := by
    rw [hCA1_8]; have hf := hEnt.2.2.2.1; unfold Fits at hf
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out) (b := 2 ^ 64) (by omega)]
    exact hEnt.2.2.1
  obtain ⟨mc9, hcw8, hCB9, hCA9⟩ :=
    c3Step_3 mc8 cs8 c3Base hCB8 hCA8' hC3Win hC3Align hC3ImgRead (by simpa [hCMem8_eq] using hCMem2_c3) hCPc8 hC3OutWin hC3OutAlign
  obtain ⟨cs9, hcs9_our⟩ : ∃ cs9, cs9 = cpuStep cs8 c3Inst3 := ⟨_, rfl⟩
  have hcs9_eq : cs9 = Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs8 c3Inst3 := by rw [hcs9_our]; rfl
  have hCA9' : StateAgrees e.canRead mc9 cs9 := by rwa [← hcs9_eq] at hCA9
  have hcs9_def : cs9 = { cpuAdvance cs8 2 with mem := store64Mem cs8.mem (cs8.reg 11#5) (cs8.reg 12#5) } := by rw [hcs9_our]; rfl
  have hCPc9 : cs9.pc = c3Base + BitVec.ofNat 64 12 := by
    rw [hcs9_def]; simp only [cpuAdvance, hCPc8]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 10 + BitVec.ofNat 64 2 = BitVec.ofNat 64 12 from by decide]
  have hCRa9 : cs9.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by rw [hcs9_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hCRa8
  have hCSp9 : cs9.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hcs9_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hCSp8
  have hOutNotC3 : ∀ i < 16, ¬Within (cs8.reg 11#5).toNat 8 (c3Base + BitVec.ofNat 64 i) := by
    intro i hi hw
    rw [hCA1_8] at hw
    have hw' : Within a.out 8 (c3Base + BitVec.ofNat 64 i) := by
      unfold Within at hw ⊢
      have hf := hEnt.2.2.2.1; unfold Fits at hf
      rwa [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out) (b := 2 ^ 64) (by omega)] at hw
    exact (hC3Props _ (by
      unfold Within
      have hnat : (c3Base + BitVec.ofNat 64 i).toNat = c3Base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat]; omega)).2.2.2 (hadmBase.writePerm _ hw').2
  have hCMem9_c3 : ∀ i < 16, cs9.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec := by
    intro i hi; rw [hcs9_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC3OutWin.noWrap _ (hOutNotC3 i hi)]
    rw [hCMem8_eq]; exact hCMem2_c3 i hi
  have hCMem9_c2 : ∀ i < 22, cs9.mem (c2Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i := by
    intro i hi; rw [hcs9_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC3OutWin.noWrap _ (fun hw => by
      rw [hCA1_8] at hw
      have hw' : Within a.out 8 (c2Base + BitVec.ofNat 64 i) := by
        unfold Within at hw ⊢; have hf := hEnt.2.2.2.1; unfold Fits at hf
        rwa [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out) (b := 2 ^ 64) (by omega)] at hw
      exact (hC2Props _ (by
        unfold Within
        have hnat : (c2Base + BitVec.ofNat 64 i).toNat = c2Base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hnat]; omega)).2.2.2 (hadmBase.writePerm _ hw').2)]
    rw [hCMem8_eq]; exact hCMem2_c2 i hi
  have hCMem9_sp64 : ∀ j < 8, cs9.mem (cs1.reg 2#5 + BitVec.ofNat 64 j) = (e.base + BitVec.ofNat 64 36).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hcs9_def]; dsimp only
    rw [store64Mem_outside _ _ _ hC3OutWin.noWrap _ (fun hw => by
      rw [hCA1_8] at hw
      have hw' : Within a.out 8 (cs1.reg 2#5 + BitVec.ofNat 64 j) := by
        unfold Within at hw ⊢; have hf := hEnt.2.2.2.1; unfold Fits at hf
        rwa [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out) (b := 2 ^ 64) (by omega)] at hw
      have hst : stack e (cs1.reg 2#5 + BitVec.ofNat 64 j) := hStack64_sub _ (by
        unfold Within
        have hnat : (cs1.reg 2#5 + BitVec.ofNat 64 j).toNat = (cs1.reg 2#5).toNat + j := by
          rw [BitVec.toNat_add, hCSp1_nat, BitVec.toNat_ofNat, show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hnat]; omega)
      exact (hadmBase.stackApart _ hst).2.2 hw')]
    rw [hCMem8_eq]; exact hCMem2_sp64 j hj
  -- Step 4 of c3: c.li a0, 0
  obtain ⟨mc10, hcw9, hCB10, hCA10⟩ :=
    c3Step_4 mc9 cs9 c3Base hCB9 hCA9' hC3Win hC3Align hC3ImgRead hCMem9_c3 hCPc9
  obtain ⟨cs10, hcs10_our⟩ : ∃ cs10, cs10 = cpuStep cs9 c3Inst4 := ⟨_, rfl⟩
  have hcs10_eq : cs10 = Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs9 c3Inst4 := by rw [hcs10_our]; rfl
  have hCA10' : StateAgrees e.canRead mc10 cs10 := by rwa [← hcs10_eq] at hCA10
  have hcs10_def : cs10 = cpuPut (cpuAdvance cs9 2) 10#5 0#64 := by rw [hcs10_our]; rfl
  have hCPc10 : cs10.pc = c3Base + BitVec.ofNat 64 14 := by
    rw [hcs10_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc9, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 12 + BitVec.ofNat 64 2 = BitVec.ofNat 64 14 from by decide]
  have hCRa10 : cs10.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by
    rw [hcs10_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCRa9
  have hCSp10 : cs10.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hcs10_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp9
  have hCA0_10 : cs10.reg 10#5 = 0#64 := by
    rw [hcs10_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
  have hCMem10_eq : cs10.mem = cs9.mem := by rw [hcs10_def, cpuPut_mem, cpuAdvance_mem]
  -- Step 5 of c3: c.jr ra
  have hCRa10_2 : (cs10.reg 1#5).toNat % 2 = 0 := by
    rw [hCRa10, BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (a := c2Base.toNat + 16) (b := 2 ^ 64) (by omega)]; omega
  obtain ⟨mc11, hcw10, hCB11, hCA11⟩ :=
    c3Step_5 mc10 cs10 c3Base hCB10 hCA10' hC3Win hC3Align hC3ImgRead (by simpa [hCMem10_eq] using hCMem9_c3) hCPc10 hCRa10_2
  obtain ⟨cs11, hcs11_our⟩ : ∃ cs11, cs11 = cpuStep cs10 c3Inst5 := ⟨_, rfl⟩
  have hcs11_eq : cs11 = Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs10 c3Inst5 := by rw [hcs11_our]; rfl
  have hCA11' : StateAgrees e.canRead mc11 cs11 := by rwa [← hcs11_eq] at hCA11
  have hcs11_def : cs11 = { cs10 with pc := cs10.reg 1#5 } := by rw [hcs11_our]; rfl
  have hCPc11 : cs11.pc = c2Base + BitVec.ofNat 64 16 := by rw [hcs11_def]; exact hCRa10
  have hCSp11 : cs11.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hcs11_def]; exact hCSp10
  have hCA0_11 : cs11.reg 10#5 = 0#64 := by rw [hcs11_def]; exact hCA0_10
  have hCMem11_eq : cs11.mem = cs9.mem := by rw [hcs11_def]; exact hCMem10_eq
  -- Step 5 of c2: c.ldsp ra, 0(sp)
  have hCSp11_win : RAMWindow (cs11.reg 2#5) 8 := by rw [hCSp11, ← hCSp1]; exact hC1Win
  have hCSp11_align : (cs11.reg 2#5).toNat % 8 = 0 := by rw [hCSp11, ← hCSp1]; exact hC1Align
  have hCSp11_span : canReadSpan e.canRead (cs11.reg 2#5) 8 = true := by
    rw [hCSp11, ← hCSp1]
    apply canReadSpan_of; intro j hj
    exact (hadmBase.stackPerm _ (hStack64_sub _ (by
      unfold Within
      have hnat : (cs1.reg 2#5 + BitVec.ofNat 64 j).toNat = (cs1.reg 2#5).toNat + j := by
        rw [BitVec.toNat_add, hCSp1_nat, BitVec.toNat_ofNat, show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat]; omega))).1
  obtain ⟨mc12, hcw11, hCB12, hCA12⟩ :=
    c2Step_5 mc11 cs11 c2Base hi3 lo3 hCB11 hCA11' hC2Win hC2Align hC2ImgRead (by simpa [hCMem11_eq] using hCMem9_c2) hCPc11 hCSp11_win hCSp11_align hCSp11_span
  obtain ⟨cs12, hcs12_our⟩ : ∃ cs12, cs12 = cpuStep cs11 c2Inst5 := ⟨_, rfl⟩
  have hcs12_eq : cs12 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs11 c2Inst5 := by rw [hcs12_our]; rfl
  have hCA12' : StateAgrees e.canRead mc12 cs12 := by rwa [← hcs12_eq] at hCA12
  have hcs12_def : cs12 = cpuPut (cpuAdvance cs11 2) 1#5 (read64Mem cs11.mem (cs11.reg 2#5)) := by rw [hcs12_our]; rfl
  have hCPc12 : cs12.pc = c2Base + BitVec.ofNat 64 18 := by
    rw [hcs12_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc11, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 16 + BitVec.ofNat 64 2 = BitVec.ofNat 64 18 from by decide]
  have hCRa12 : cs12.reg 1#5 = e.base + BitVec.ofNat 64 36 := by
    rw [hcs12_def, cpuPut_reg]; simp only [↓reduceIte, hCSp11, ← hCSp1, hCMem11_eq]
    exact read64Mem_of_bytes hCMem9_sp64
  have hCSp12 : cs12.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hcs12_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCSp11
  have hCA0_12 : cs12.reg 10#5 = 0#64 := by
    rw [hcs12_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA0_11
  have hCMem12_eq : cs12.mem = cs9.mem := by rw [hcs12_def, cpuPut_mem, cpuAdvance_mem, hCMem11_eq]
  -- Step 6 of c2: c.addi sp, 16
  obtain ⟨mc13, hcw12, hCB13, hCA13⟩ :=
    c2Step_6 mc12 cs12 c2Base hi3 lo3 hCB12 hCA12' hC2Win hC2Align hC2ImgRead (by simpa [hCMem12_eq] using hCMem9_c2) hCPc12
  obtain ⟨cs13, hcs13_our⟩ : ∃ cs13, cs13 = cpuStep cs12 c2Inst6 := ⟨_, rfl⟩
  have hcs13_eq : cs13 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs12 c2Inst6 := by rw [hcs13_our]; rfl
  have hCA13' : StateAgrees e.canRead mc13 cs13 := by rwa [← hcs13_eq] at hCA13
  have hcs13_def : cs13 = cpuPut (cpuAdvance cs12 2) 2#5 (cs12.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) := by rw [hcs13_our]; rfl
  have hCPc13 : cs13.pc = c2Base + BitVec.ofNat 64 20 := by
    rw [hcs13_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc12, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 18 + BitVec.ofNat 64 2 = BitVec.ofNat 64 20 from by decide]
  have hCRa13 : cs13.reg 1#5 = e.base + BitVec.ofNat 64 36 := by
    rw [hcs13_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCRa12
  have hCSp13 : cs13.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hcs13_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hCSp12]
    apply BitVec.eq_of_toNat_eq
    have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    have h48 : (48#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le h64, BitVec.toNat_sub_of_le h48,
      show ((0x10#6 : BitVec 6).signExtend 64 : BitVec 64) = 16#64 from by decide,
      show (48#64 : BitVec 64).toNat = 48 from rfl,
      show (64#64 : BitVec 64).toNat = 64 from rfl]
    simp only [BitVec.toNat_ofNat]; omega
  have hCA0_13 : cs13.reg 10#5 = 0#64 := by
    rw [hcs13_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hCA0_12
  have hCMem13_eq : cs13.mem = cs9.mem := by rw [hcs13_def, cpuPut_mem, cpuAdvance_mem, hCMem12_eq]
  -- Step 7 of c2: c.jr ra
  have hCRa13_2 : (cs13.reg 1#5).toNat % 2 = 0 := by
    rw [hCRa13, BitVec.toNat_add, show (36#64 : BitVec 64).toNat = 36 from rfl,
      Nat.mod_eq_of_lt (a := e.base.toNat + 36) (b := 2 ^ 64) (by omega)]; omega
  obtain ⟨f2Sail, hcw13, hCBF2, hCAF2⟩ :=
    c2Step_7 mc13 cs13 c2Base hi3 lo3 hCB13 hCA13' hC2Win hC2Align hC2ImgRead hC2Pad22 hC2Pad23
      (by simpa [hCMem13_eq] using hCMem9_c2) hCPc13 hCRa13_2
  obtain ⟨f2Cpu, hf2_our⟩ : ∃ f2Cpu, f2Cpu = cpuStep cs13 c2Inst7 := ⟨_, rfl⟩
  have hf2_eq : f2Cpu = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep cs13 c2Inst7 := by rw [hf2_our]; rfl
  have hCAF2' : StateAgrees e.canRead f2Sail f2Cpu := by rwa [← hf2_eq] at hCAF2
  have hf2_def : f2Cpu = { cs13 with pc := cs13.reg 1#5 } := by rw [hf2_our]; rfl
  have hPcF2 : f2Cpu.pc = e.base + BitVec.ofNat 64 36 := by rw [hf2_def]; exact hCRa13
  have hSpF2 : f2Cpu.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hf2_def]; exact hCSp13
  have hA0_F2 : f2Cpu.reg 10#5 = 0#64 := by rw [hf2_def]; exact hCA0_13
  let evs2 : List Event :=
    [mkEvent sInit c2Inst0, mkEvent cs1 c2Inst1, mkEvent cs2 c2Inst2, mkEvent cs3 (c2Inst3 hi3),
     mkEvent cs4 (c2Inst4 lo3), mkEvent cs5 c3Inst0, mkEvent cs6 c3Inst1, mkEvent cs7 c3Inst2,
     mkEvent cs8 c3Inst3, mkEvent cs9 c3Inst4, mkEvent cs10 c3Inst5, mkEvent cs11 c2Inst5,
     mkEvent cs12 c2Inst6, mkEvent cs13 c2Inst7]
  have wC2 : Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk e.canRead 0
      mInit sInit f2Sail f2Cpu evs2 := by
    apply Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.step (by rfl) (by rfl) hcw0 hcs1_eq hCA1'
    apply Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.step (by rfl) (by rfl) hcw1 hcs2_eq hCA2'
    apply Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.step (by rfl) (by rfl) hcw2 hcs3_eq hCA3'
    apply Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.step (by rfl) (by rfl) hcw3 hcs4_eq hCA4'
    apply Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.call (by rfl) hcw4 hcs5_eq hCA5'
    apply Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.step (by rfl) (by rfl) hcw5 hcs6_eq hCA6'
    apply Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.step (by rfl) (by rfl) hcw6 hcs7_eq hCA7'
    apply Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.step (by rfl) (by rfl) hcw7 hcs8_eq hCA8'
    apply Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.step (by rfl) (by rfl) hcw8 hcs9_eq hCA9'
    apply Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.step (by rfl) (by rfl) hcw9 hcs10_eq hCA10'
    apply Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.ret (by rfl) hcw10 hcs11_eq hCA11'
    apply Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.step (by rfl) (by rfl) hcw11 hcs12_eq hCA12'
    apply Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.step (by rfl) (by rfl) hcw12 hcs13_eq hCA13'
    exact Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk.done (by rfl) hcw13 hf2_eq hCAF2'
  obtain ⟨hMatch2, hRet2⟩ := hUnique2 ⟨f2Sail, f2Cpu⟩ (project e2 f2Cpu evs2) ⟨evs2, wC2, rfl⟩
  have hBool2Eq : HasCompoundingWithdrawalCredential.hasCompoundingBool sInit.mem a2 =
      HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ := by
    rw [HasCompoundingWithdrawalCredential.hasCompoundingBool_eq,
      HasCompoundingWithdrawalCredential.hasCompoundingBool_eq]
    dsimp only [a2]
    rw [hOutside48 (addr (a.validator + 48)) (hValDisj48 _ (by
      change Within a.validator 128 (addr (a.validator + 48))
      unfold Within; have hf := hEnt.2.1; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
  have hPresF2 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → f2Cpu.reg (BitVec.ofNat 5 r) = sInit.reg (BitVec.ofNat 5 r) := by
    intro r hr _
    exact hRet2.2 r hr
  have hOut2 : HoldsU64 f2Cpu.mem a.out
      (if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ then 1 else 0) := by
    have hu := hMatch2.result.2
    dsimp only [HasCompoundingWithdrawalCredential.spec, HasCompoundingWithdrawalCredential.result, project] at hu
    rw [hBool2Eq] at hu
    exact hu
  have hUnch2 : ∀ p, ¬Within a.out 8 p → ¬stack e2 p → f2Cpu.mem p = sInit.mem p := by
    intro p hnw hns
    have hu := hMatch2.unchanged p hnw (by simp [HasCompoundingWithdrawalCredential.spec]) hns
    exact hu
  have hEvs2Sp : ∀ ev ∈ evs2, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 64 := by
    intro ev hev
    have h48 : (48#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    have hsub48 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 48#64)).toNat ≤ 64 := by
      have hle : e.cpu.reg 2#5 - 48#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_sub_of_le h48]; omega)
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_sub_of_le h48, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
    have hsub64 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 64#64)).toNat ≤ 64 := by
      have hle : e.cpu.reg 2#5 - 64#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_sub_of_le h64]; omega)
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega
    simp only [evs2, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [mkEvent, hSpInit] using hsub48
    · simpa [mkEvent, hCSp1] using hsub64
    · simpa [mkEvent, hCSp2] using hsub64
    · simpa [mkEvent, hCSp3] using hsub64
    · simpa [mkEvent, hCSp4] using hsub64
    · simpa [mkEvent, hCSp5] using hsub64
    · simpa [mkEvent, hCSp6] using hsub64
    · simpa [mkEvent, hCSp7] using hsub64
    · simpa [mkEvent, hCSp8] using hsub64
    · simpa [mkEvent, hCSp9] using hsub64
    · simpa [mkEvent, hCSp10] using hsub64
    · simpa [mkEvent, hCSp11] using hsub64
    · simpa [mkEvent, hCSp12] using hsub64
    · simpa [mkEvent, hCSp13] using hsub48
  have hMemF2_ra : ∀ j < 8, f2Cpu.mem (sInit.reg 2#5 + 32#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
    intro j hj
    have hnat : (sInit.reg 2#5 + 32#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
      rw [BitVec.toNat_add, BitVec.toNat_add, hSpInit_nat, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hUnch2 _ (fun hw => by
      have hw' : Within a.out 8 (sInit.reg 2#5 + 32#64 + BitVec.ofNat 64 j) := hw
      have hst : stack e (sInit.reg 2#5 + 32#64 + BitVec.ofNat 64 j) := hFrame48SubStack _ (by unfold Within; rw [hSpInit_nat, hnat]; omega)
      exact (hadmBase.stackApart _ hst).2.2 hw')
      (fun hst2 => by unfold stack at hst2; dsimp only [e2] at hst2; have hs2 : (sInit.reg 2).toNat = (sInit.reg 2#5).toNat := rfl; rw [hs2, hSpInit_nat, hnat] at hst2; omega)]
    exact hMemInit_ra j hj
  have hMemF2_caller : ∀ i < 56, f2Cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi
    have him : image e (e.base + BitVec.ofNat 64 i) := by
      unfold image Within
      have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat, hText]; have hsz : bytes0.size = 56 := rfl; omega
    rw [hUnch2 _ (fun hw => hadmBase.dataApart _ hw him) (fun hst2 => (hadmBase.stackApart _ (hStack2SubStack _ hst2)).1 him)]
    exact hMemInit_caller i hi
  have hOutsideF2_64 : ∀ p, ¬Within a.out 8 p → ¬Within (e.cpu.reg 2#5 - 64#64).toNat 64 p → f2Cpu.mem p = m p := by
    intro p hnw hn64
    have hn16 : ¬stack e2 p := by
      intro hst2; unfold stack at hst2; dsimp only [e2] at hst2; have hs2 : (sInit.reg 2).toNat = (sInit.reg 2#5).toNat := rfl; rw [hs2, hSpInit_nat] at hst2
      apply hn64; unfold Within
      have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
      rw [BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega
    have hn48 : ¬Within (sInit.reg 2#5).toNat 48 p := by
      intro hw48; unfold Within at hw48; rw [hSpInit_nat] at hw48
      apply hn64; unfold Within
      have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
      rw [BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega
    rw [hUnch2 p hnw hn16, hOutside48 p hn48]
  exact ⟨mc1, mc2, mc3, mc4, mc5, mc6, mc7, mc8, mc9, mc10, mc11, mc12, mc13,
    cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9, cs10, cs11, cs12, cs13, f2Cpu, f2Sail, evs2,
    hcw0, hcw1, hcw2, hcw3, hcw4, hcw5, hcw6, hcw7, hcw8, hcw9, hcw10, hcw11, hcw12, hcw13,
    hCA1', hCA2', hCA3', hCA4', hCA5', hCA6', hCA7', hCA8', hCA9', hCA10', hCA11', hCA12', hCA13', hCAF2', hCBF2,
    hcs1_our, hcs2_our, hcs3_our, hcs4_our, hcs5_our, hcs6_our, hcs7_our, hcs8_our, hcs9_our,
    hcs10_our, hcs11_our, hcs12_our, hcs13_our, hf2_our, rfl,
    hCSp1, hCA0_5, hCA1_8, hCSp11, hCTarget4,
    hEvs2Sp, hPcF2, hSpF2, hA0_F2, hPresF2, hOut2, hMemF2_ra, hMemF2_caller, hOutsideF2_64⟩

set_option maxHeartbeats 2000000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e) (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ ms f evs,
      SailDWalk e.canRead 0 e.sail e.cpu ms f evs ∧
      evs.length = stepBound m a ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 64) ∧
      f.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      f.reg 10#5 = (Status.OK : Addr) ∧
      HoldsU64 f.mem a.out (if hasExecutionBool m a then 1 else 0) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem p = m p) ∧
      dataBytes e false evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])
        else
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])) ∧
      dataBytes e true evs = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) ∧
      calls e evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          ["lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential",
           "lantern_has_compounding_withdrawal_credential",
           "lantern_is_compounding_withdrawal_credential"]) := by
  obtain ⟨c1Base, c2Base, c3Base, hi1, lo1, hi2, lo2, hi3, lo3,
    m1, m2, m3, m4, m5, m6, m7, s1, s2, s3, s4, s5, s6, s7,
    hText, _hEntryOff, hCR, _hExecEq, hName1, hName2, hName3, hReloc2, hReloc3,
    hPlaced0, hBase4, hImgRead0, hC1Win, hC1Align, hC1Props, hMem7_c1,
    hC2Win, hC2Align, hC2Pad22, hC2Pad23, hC2Props, hC2Disj, hC13Disj,
    hC3Win, hC3Align, hC3Props, hSpRange, hNoWrapBase, hNoWrapC1, hNoWrapC2, hNoWrapC3,
    hs0, hs1, hs2, hs3, hs4, hs5, hs6,
    hAgree1, hAgree2, hAgree3, hAgree4, hAgree5, hAgree6, hAgree7, hBoard7,
    hPc7, hRa7, hSp7_eq, hA0_7, hA1_7,
    hSp1_eq, hSp2_eq, hSp3_eq, hSp4_eq, hSp5_eq, hSp6_eq,
    hSp7_nat, _hA1_7_nat,
    hMem7_val, hMem7_out, hMem7_ra, hMem7_c2, hMem7_c3, hMem7_caller, hOutside48,
    hTarget6, _hTarget6Mod, hPres7, hs1_def, hs2_def, hs3_def, hs4_def, hs5_def, hs6_def, hs7_def⟩ :=
    eval_caller_prefix e m a hfix hadmBase hEnt
  obtain ⟨m8, m9, m10, m11, m12, es1, es2, es3, es4, es5, f1Cpu, f1Sail, evs1,
    he1_0, he1_1, he1_2, he1_3, he1_4, he1_5,
    hA8, hA9, hA10, hA11, hA12, hAF1, hBF1,
    hes1_def, hes2_def, hes3_def, hes4_def, hes5_def, hf1_def,
    hes1_sp, hes2_sp, hes3_sp, hes4_sp, hes5_sp, hes3_a11,
    hevs1_def, hPcF1, hSpF1, hPresF1, hOut1,
    hMemF1_val, hMemF1_out, hMemF1_ra, hMemF1_c2, hMemF1_c3, hMemF1_caller, hOutsideF1_48⟩ :=
    eval_eth1_phase e m a hadmBase hEnt c1Base c2Base c3Base hi1 lo1 hi2 lo2 hi3 lo3
      m7 s7 hText hCR hBase4 hC1Win hC1Align hC1Props hC2Props hC3Props hNoWrapC2 hNoWrapC3
      hSpRange hNoWrapBase hBoard7 hAgree7 hPc7 hRa7 hSp7_eq hSp7_nat hA0_7 hA1_7
      hMem7_val hMem7_out hMem7_ra hMem7_c1 hMem7_c2 hMem7_c3 hMem7_caller hOutside48
  have hStackBound : e.bound = 64 := by simpa [spec] using hadmBase.stackBound
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := hadmBase.spAligned
  have h48le : (48#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have h32le : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have h64le : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hsub48 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 48#64)).toNat ≤ 64 := by
    have hle : e.cpu.reg 2#5 - 48#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_sub_of_le h48le]; omega)
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
  have hSpF1_nat : (f1Cpu.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 48 := by
    rw [hSpF1, BitVec.toNat_sub_of_le h48le]; rfl
  have hFrameSubStack : ∀ p, Within (e.cpu.reg 2#5 - 48#64).toNat 48 p → stack e p := by
    intro p hp; unfold stack; unfold Within at hp
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl] at hp
    rw [hr2, hStackBound]; omega
  have hStk_filt : ∀ (base : Addr), (∀ k < 8, stack e (base + BitVec.ofNat 64 k)) →
      ((List.range 8).map (fun k => base + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    intro base hbase
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    simp [hbase k hk]
  have hOut_ok : ∀ k < 8,
      !decide (stack e (addr a.out + BitVec.ofNat 64 k)) &&
      !decide (image e (addr a.out + BitVec.ofNat 64 k)) = true := by
    intro k hk
    have hw : spec.writable m a (addr a.out + BitVec.ofNat 64 k) :=
      addr_within_sub hEnt.2.2.2.1 (off := 0) (by omega) hk
    have hns : ¬stack e (addr a.out + BitVec.ofNat 64 k) := fun h => (hadmBase.stackApart _ h).2.2 hw
    have hni : ¬image e (addr a.out + BitVec.ofNat 64 k) := hadmBase.dataApart _ hw
    simp [hns, hni]
  have hS7_10_48 : s7.reg 10#5 + 48#64 = addr (a.validator + 48) := by
    rw [hA0_7]; apply BitVec.eq_of_toNat_eq
    have hf := hEnt.2.1; unfold Fits at hf
    rw [BitVec.toNat_add, addr, addr, show (48#64 : BitVec 64).toNat = 48 from rfl]
    simp only [BitVec.toNat_ofNat]; omega
  have hVal48_not_stk : ¬stack e (addr (a.validator + 48)) := by
    intro hst
    apply (hadmBase.stackApart _ hst).2.1
    change Within a.validator 128 (addr (a.validator + 48))
    unfold Within; have hf := hEnt.2.1; unfold Fits at hf
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.validator + 48) (b := 2 ^ 64) (by omega)]; omega
  have hStk_s1_32 : ∀ k < 8, stack e (s1.reg 2#5 + 32#64 + BitVec.ofNat 64 k) := by
    intro k hk; apply hFrameSubStack; unfold Within
    have hnat : (s1.reg 2#5 + 32#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 16 + k := by
      rw [BitVec.toNat_add, BitVec.toNat_add, hSp1_eq, BitVec.toNat_sub_of_le h48le,
        show (48#64 : BitVec 64).toNat = 48 from rfl, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
        show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
  have hStk_s2_0 : ∀ k < 8, stack e (s2.reg 2#5 + BitVec.ofNat 64 k) := by
    intro k hk; apply hFrameSubStack; unfold Within
    have hnat : (s2.reg 2#5 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 48 + k := by
      rw [BitVec.toNat_add, hSp2_eq, BitVec.toNat_sub_of_le h48le,
        show (48#64 : BitVec 64).toNat = 48 from rfl, BitVec.toNat_ofNat,
        show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega)]; omega
    rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
  have hStk_s3_8 : ∀ k < 8, stack e (s3.reg 2#5 + 8#64 + BitVec.ofNat 64 k) := by
    intro k hk; apply hFrameSubStack; unfold Within
    have hnat : (s3.reg 2#5 + 8#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 40 + k := by
      rw [BitVec.toNat_add, BitVec.toNat_add, hSp3_eq, BitVec.toNat_sub_of_le h48le,
        show (48#64 : BitVec 64).toNat = 48 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
        show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
  have hStk_es3_11 : ∀ k < 8, stack e (es3.reg 11#5 + BitVec.ofNat 64 k) := by
    intro k hk; apply hFrameSubStack; rw [hes3_a11]; unfold Within
    have hnat : (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 32 + k := by
      rw [BitVec.toNat_add, BitVec.toNat_sub_of_le h32le, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
        show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega)]; omega
    rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
  -- Step 13 (global): c.ldsp t0, 16(sp) at +0x12 (18)
  have hWinT0 : RAMWindow (f1Cpu.reg 2#5 + 16#64) 8 := by
    unfold RAMWindow
    have hnat : (f1Cpu.reg 2#5 + 16#64).toNat = (e.cpu.reg 2#5).toNat - 32 := by
      rw [BitVec.toNat_add, hSpF1_nat, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hnat]; omega
  have hAlignT0 : (f1Cpu.reg 2#5 + 16#64).toNat % 8 = 0 := by
    have hnat : (f1Cpu.reg 2#5 + 16#64).toNat = (e.cpu.reg 2#5).toNat - 32 := by
      rw [BitVec.toNat_add, hSpF1_nat, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hnat]; omega
  have hSpanT0 : canReadSpan e.canRead (f1Cpu.reg 2#5 + 16#64) 8 = true := by
    apply canReadSpan_of; intro j hj
    exact (hadmBase.stackPerm _ (hFrameSubStack _ (by
      unfold Within
      have hnat : (f1Cpu.reg 2#5 + 16#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 32 + j := by
        rw [BitVec.toNat_add, BitVec.toNat_add, hSpF1_nat, show (16#64 : BitVec 64).toNat = 16 from rfl, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega))).1
  obtain ⟨m14, hs13, hB14, hA14⟩ :=
    step_ldsp_t0 f1Sail f1Cpu e.base hi1 lo1 hi2 lo2 hBF1 hAF1 hPlaced0 hBase4 hImgRead0 hMemF1_caller hPcF1 hWinT0 hAlignT0 hSpanT0
  let s14 := cpuStep f1Cpu inst_ldsp_t0
  have hs14_def : s14 = cpuPut (cpuAdvance f1Cpu 2) 5#5 (read64Mem f1Cpu.mem (f1Cpu.reg 2#5 + 16#64)) := rfl
  have hPc14 : s14.pc = e.base + BitVec.ofNat 64 20 := by
    rw [hs14_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPcF1, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 18 + BitVec.ofNat 64 2 = BitVec.ofNat 64 20 from by decide]
  have hSp14 : s14.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
    rw [hs14_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSpF1
  have hMem14_eq : s14.mem = f1Cpu.mem := by rw [hs14_def, cpuPut_mem, cpuAdvance_mem]
  have hT0_14 : s14.reg 5#5 =
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1#64 else 0#64) := by
    rw [hs14_def, cpuPut_reg]
    simp (config := {decide := true}) only [↓reduceIte, hSpF1]
    have haddr32 : e.cpu.reg 2#5 - 48#64 + 16#64 = addr ((e.cpu.reg 2#5 - 32#64).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, BitVec.toNat_sub_of_le h48le, BitVec.toNat_sub_of_le h32le]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := (e.cpu.reg 2#5).toNat - 48 + 16) (b := 2 ^ 64) (by omega),
        Nat.mod_eq_of_lt (a := (e.cpu.reg 2#5).toNat - 32) (b := 2 ^ 64) (by omega)]
      omega
    have hfit32 : Fits (e.cpu.reg 2#5 - 32#64).toNat 8 := by
      unfold Fits; rw [BitVec.toNat_sub_of_le h32le, show (32#64 : BitVec 64).toNat = 32 from rfl]; omega
    rw [haddr32, Lantern.Proofs.RISCV64.SailData.Mem.read64Mem_eq_ofNat_u64At f1Cpu.mem _ hfit32, hOut1.2]
    by_cases hb : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true
    · simp [hb]
    · simp [hb]
  have hPres14 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    rcases (by simpa [lp64dPreservedRegs] using hr :
      r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
      r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne2
    all_goals
      rw [hs14_def, cpuPut_reg, cpuAdvance_reg]
      simp (config := {decide := true}) only [↓reduceIte]
      rw [hPresF1 _ hr hne2, hPres7 _ hr hne2]
  -- Step 14 (global): bne t0, x0, +22 at +0x14 (20)
  obtain ⟨m15, hs14, hB15, hA15⟩ :=
    step_bne m14 s14 e.base hi1 lo1 hi2 lo2 hB14 hA14 hPlaced0 hBase4 hImgRead0
      (by simpa [hMem14_eq] using hMemF1_caller) hPc14
  let s15 := cpuStep s14 inst_bne
  have hs15_def : s15 = { s14 with pc := if s14.reg 5#5 ≠ 0#64 then s14.pc + (22#13 : BitVec 13).signExtend 64 else (cpuAdvance s14 4).pc } := rfl
  have hSp15 : s15.reg 2#5 = e.cpu.reg 2#5 - 48#64 := hSp14
  have hT0_15 : s15.reg 5#5 =
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1#64 else 0#64) := hT0_14
  have hMem15_eq : s15.mem = f1Cpu.mem := hMem14_eq
  have hPres15 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s15.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := hPres14
  -- Case split on hasEth1Bool
  by_cases hEth1 : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true
  · -- Branch 1: hasEth1Bool = true -> bne taken -> e.base + 42
    have hPc15_T : s15.pc = e.base + BitVec.ofNat 64 42 := by
      rw [hs15_def]; dsimp only
      rw [hT0_14, hEth1]
      simp (config := {decide := true}) only [↓reduceIte,
        hPc14, BitVec.add_assoc,
        show (22#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 22 from by decide,
        show BitVec.ofNat 64 20 + BitVec.ofNat 64 22 = BitVec.ofNat 64 42 from by decide]
    -- Step 15: c.ldsp a1, 8(sp) at 42
    have hWinA1_15 : RAMWindow (s15.reg 2#5 + 8#64) 8 := by
      unfold RAMWindow
      have hnat : (s15.reg 2#5 + 8#64).toNat = (e.cpu.reg 2#5).toNat - 40 := by
        rw [BitVec.toNat_add, hSp15, BitVec.toNat_sub_of_le h48le,
          show (48#64 : BitVec 64).toNat = 48 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [hnat]; omega
    have hAlignA1_15 : (s15.reg 2#5 + 8#64).toNat % 8 = 0 := by
      have hnat : (s15.reg 2#5 + 8#64).toNat = (e.cpu.reg 2#5).toNat - 40 := by
        rw [BitVec.toNat_add, hSp15, BitVec.toNat_sub_of_le h48le,
          show (48#64 : BitVec 64).toNat = 48 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [hnat]; omega
    have hSpanA1_15 : canReadSpan e.canRead (s15.reg 2#5 + 8#64) 8 = true := by
      apply canReadSpan_of; intro j hj
      exact (hadmBase.stackPerm _ (hFrameSubStack _ (by
        unfold Within
        have hnat : (s15.reg 2#5 + 8#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 40 + j := by
          rw [BitVec.toNat_add, BitVec.toNat_add, hSp15, BitVec.toNat_sub_of_le h48le,
            show (48#64 : BitVec 64).toNat = 48 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl,
            BitVec.toNat_ofNat, show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega))).1
    have hw16_15 : readValue s15.mem s15.pc 2 = 0x65a2#16 := by
      rw [hPc15_T, read16_linked s15 e.base hi1 lo1 hi2 lo2 42 (by decide) (by simpa [hMem15_eq] using hMemF1_caller)]
      simp [linkedByte]; decide
    obtain ⟨m16, hs15, hB16, hA16⟩ :=
      step_ldsp_a1 m15 s15 e.base 42 (by decide) (by decide) hw16_15 hB15 hA15 hPlaced0 hBase4 hImgRead0 hPc15_T hWinA1_15 hAlignA1_15 hSpanA1_15
    let s16 := cpuStep s15 inst_ldsp_a1
    have hs16_def : s16 = cpuPut (cpuAdvance s15 2) 11#5 (read64Mem s15.mem (s15.reg 2#5 + 8#64)) := rfl
    have hPc16 : s16.pc = e.base + BitVec.ofNat 64 44 := by
      rw [hs16_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc15_T, ↓reduceIte]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 42 + BitVec.ofNat 64 2 = BitVec.ofNat 64 44 from by decide]
    have hSp16 : s16.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
      rw [hs16_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp15
    have hT0_16 : s16.reg 5#5 = 1#64 := by
      rw [hs16_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; rw [hT0_15, hEth1]; simp only [↓reduceIte]
    have hA1_16 : s16.reg 11#5 = addr a.out := by
      rw [hs16_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hSp15, hMem15_eq, ← hSp7_eq]
      exact read64Mem_of_bytes hMemF1_out
    have hMem16_eq : s16.mem = f1Cpu.mem := by rw [hs16_def, cpuPut_mem, cpuAdvance_mem, hMem15_eq]
    have hPres16 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s16.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2
      rcases (by simpa [lp64dPreservedRegs] using hr :
        r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
        r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne2
      all_goals
        rw [hs16_def, cpuPut_reg, cpuAdvance_reg]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hPres15 _ hr hne2
    -- Step 16: sd t0, 0(a1) at 44
    have hOutWin16 : RAMWindow (s16.reg 11#5) 8 := by
      rw [hA1_16]
      have hf := hEnt.2.2.2.1; unfold Fits at hf
      have hw0' : Within a.out 8 (addr a.out) := by
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out) (b := 2 ^ 64) (by omega)]; omega
      have hw7' : Within a.out 8 (addr (a.out + 7)) := by
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out + 7) (b := 2 ^ 64) (by omega)]; omega
      have hw0 := hCR _ (hadmBase.writePerm (addr a.out) hw0').1
      have hw7 := hCR _ (hadmBase.writePerm (addr (a.out + 7)) hw7').1
      unfold RAMWindow at hw0 hw7 ⊢
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out) (b := 2 ^ 64) (by omega)] at hw0 ⊢
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out + 7) (b := 2 ^ 64) (by omega)] at hw7
      omega
    have hOutAlign16 : (s16.reg 11#5).toNat % 8 = 0 := by
      rw [hA1_16]; have hf := hEnt.2.2.2.1; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a.out) (b := 2 ^ 64) (by omega)]
      exact hEnt.2.2.1
    obtain ⟨m17, hs16, hB17, hA17⟩ :=
      step_sd_t0_a1 m16 s16 e.base hi1 lo1 hi2 lo2 hB16 hA16 hPlaced0 hBase4 hImgRead0
        (by simpa [hMem16_eq] using hMemF1_caller) hPc16 hOutWin16 hOutAlign16
    let s17 := cpuStep s16 inst_sd_t0_a1
    have hs17_def : s17 = { cpuAdvance s16 4 with mem := store64Mem s16.mem (s16.reg 11#5) (s16.reg 5#5) } := rfl
    have hPc17 : s17.pc = e.base + BitVec.ofNat 64 48 := by
      rw [hs17_def]; simp only [cpuAdvance, hPc16]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 44 + BitVec.ofNat 64 4 = BitVec.ofNat 64 48 from by decide]
    have hSp17 : s17.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by rw [hs17_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp16
    have hPres17 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s17.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; rw [hs17_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hPres16 _ hr hne2
    have hOut17 : HoldsU64 s17.mem a.out 1 := by
      refine ⟨by omega, ?_⟩
      rw [hs17_def]; dsimp only
      rw [hA1_16, hT0_16]
      have hs64 : store64Mem s16.mem (addr a.out) 1#64 = Lantern.Proofs.RISCV64.SailData.Mem.store64Mem s16.mem (addr a.out) 1#64 := rfl
      rw [hs64]
      simpa using Lantern.Proofs.RISCV64.SailData.Mem.u64At_store64Mem s16.mem a.out 1#64 hEnt.2.2.2.1
    have hMem17_caller : ∀ i < 56, s17.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
      intro i hi; rw [hs17_def]; dsimp only
      rw [store64Mem_outside _ _ _ hOutWin16.noWrap _ (fun hw => by
        rw [hA1_16] at hw
        have hw' : Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
          unfold Within at hw ⊢; have hf := hEnt.2.2.2.1; unfold Fits at hf
          rwa [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw
        exact hadmBase.dataApart _ hw' (by
          unfold image Within
          have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, show i % 2 ^ 64 = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hnat, hText]; have hsz : bytes0.size = 56 := rfl; omega))]
      rw [hMem16_eq]; exact hMemF1_caller i hi
    have hMem17_ra : ∀ j < 8, s17.mem (s17.reg 2#5 + 32#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
      intro j hj
      have hpos : s17.reg 2#5 = s7.reg 2#5 := by rw [hSp17, ← hSp7_eq]
      rw [hpos, hs17_def]; dsimp only
      rw [store64Mem_outside _ _ _ hOutWin16.noWrap _ (fun hw => by
        rw [hA1_16] at hw
        have hw' : Within a.out 8 (s7.reg 2#5 + 32#64 + BitVec.ofNat 64 j) := by
          unfold Within at hw ⊢; have hf := hEnt.2.2.2.1; unfold Fits at hf
          rwa [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw
        have hst : stack e (s7.reg 2#5 + 32#64 + BitVec.ofNat 64 j) := hFrameSubStack _ (by
          unfold Within
          have hnat : (s7.reg 2#5 + 32#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
            rw [BitVec.toNat_add, BitVec.toNat_add, hSp7_nat,
              show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
              show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega)
        exact (hadmBase.stackApart _ hst).2.2 hw')]
      rw [hMem16_eq]; exact hMemF1_ra j hj
    have hOutside17 : ∀ p, ¬Within a.out 8 p → ¬stack e p → s17.mem p = m p := by
      intro p hnw hns; rw [hs17_def]; dsimp only
      rw [store64Mem_outside _ _ _ hOutWin16.noWrap _ (by
        rw [hA1_16]; unfold Within at hnw ⊢; have hf := hEnt.2.2.2.1; unfold Fits at hf
        rwa [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
      rw [hMem16_eq]; apply hOutsideF1_48 p
      intro hw48; apply hns; rw [hSp7_nat] at hw48
      apply hFrameSubStack; unfold Within at hw48 ⊢
      rw [BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
    -- Step 17: c.li a0, 0 at 48
    obtain ⟨m18, hs17, hB18, hA18⟩ :=
      step_li_a0 m17 s17 e.base hi1 lo1 hi2 lo2 hB17 hA17 hPlaced0 hBase4 hImgRead0 hMem17_caller hPc17
    let s18 := cpuStep s17 inst_li_a0
    have hs18_def : s18 = cpuPut (cpuAdvance s17 2) 10#5 0#64 := rfl
    have hPc18 : s18.pc = e.base + BitVec.ofNat 64 50 := by
      rw [hs18_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc17, ↓reduceIte]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 48 + BitVec.ofNat 64 2 = BitVec.ofNat 64 50 from by decide]
    have hSp18 : s18.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
      rw [hs18_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp17
    have hA0_18 : s18.reg 10#5 = 0#64 := by rw [hs18_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    have hMem18_eq : s18.mem = s17.mem := by rw [hs18_def, cpuPut_mem, cpuAdvance_mem]
    have hPres18 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s18.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2
      rcases (by simpa [lp64dPreservedRegs] using hr :
        r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
        r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne2
      all_goals
        rw [hs18_def, cpuPut_reg, cpuAdvance_reg]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hPres17 _ hr hne2
    -- Step 18: c.ldsp ra, 32(sp) at 50
    have hWinRa18 : RAMWindow (s18.reg 2#5 + 32#64) 8 := by
      unfold RAMWindow
      have hnat : (s18.reg 2#5 + 32#64).toNat = (e.cpu.reg 2#5).toNat - 16 := by
        rw [BitVec.toNat_add, hSp18, BitVec.toNat_sub_of_le h48le,
          show (48#64 : BitVec 64).toNat = 48 from rfl, show (32#64 : BitVec 64).toNat = 32 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [hnat]; omega
    have hAlignRa18 : (s18.reg 2#5 + 32#64).toNat % 8 = 0 := by
      have hnat : (s18.reg 2#5 + 32#64).toNat = (e.cpu.reg 2#5).toNat - 16 := by
        rw [BitVec.toNat_add, hSp18, BitVec.toNat_sub_of_le h48le,
          show (48#64 : BitVec 64).toNat = 48 from rfl, show (32#64 : BitVec 64).toNat = 32 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [hnat]; omega
    have hSpanRa18 : canReadSpan e.canRead (s18.reg 2#5 + 32#64) 8 = true := by
      apply canReadSpan_of; intro j hj
      exact (hadmBase.stackPerm _ (hFrameSubStack _ (by
        unfold Within
        have hnat : (s18.reg 2#5 + 32#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
          rw [BitVec.toNat_add, BitVec.toNat_add, hSp18, BitVec.toNat_sub_of_le h48le,
            show (48#64 : BitVec 64).toNat = 48 from rfl, show (32#64 : BitVec 64).toNat = 32 from rfl,
            BitVec.toNat_ofNat, show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega))).1
    have hw16_18 : readValue s18.mem s18.pc 2 = 0x7082#16 := by
      rw [hPc18, read16_linked s18 e.base hi1 lo1 hi2 lo2 50 (by decide) (by simpa [hMem18_eq] using hMem17_caller)]
      simp [linkedByte]; decide
    obtain ⟨m19, hs18, hB19, hA19⟩ :=
      step_ldsp_ra m18 s18 e.base 50 (by decide) (by decide) hw16_18 hB18 hA18 hPlaced0 hBase4 hImgRead0 hPc18 hWinRa18 hAlignRa18 hSpanRa18
    let s19 := cpuStep s18 inst_ldsp_ra
    have hs19_def : s19 = cpuPut (cpuAdvance s18 2) 1#5 (read64Mem s18.mem (s18.reg 2#5 + 32#64)) := rfl
    have hPc19 : s19.pc = e.base + BitVec.ofNat 64 52 := by
      rw [hs19_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc18, ↓reduceIte]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 50 + BitVec.ofNat 64 2 = BitVec.ofNat 64 52 from by decide]
    have hRa19 : s19.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs19_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hMem18_eq, hSp18, ← hSp17]
      exact read64Mem_of_bytes hMem17_ra
    have hSp19 : s19.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
      rw [hs19_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp18
    have hA0_19 : s19.reg 10#5 = 0#64 := by
      rw [hs19_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_18
    have hMem19_eq : s19.mem = s17.mem := by rw [hs19_def, cpuPut_mem, cpuAdvance_mem, hMem18_eq]
    have hPres19 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s19.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2
      rcases (by simpa [lp64dPreservedRegs] using hr :
        r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
        r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne2
      all_goals
        rw [hs19_def, cpuPut_reg, cpuAdvance_reg]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hPres18 _ hr hne2
    -- Step 19: c.addi16sp +48 at 52
    have hw16_19 : readValue s19.mem s19.pc 2 = 0x6145#16 := by
      rw [hPc19, read16_linked s19 e.base hi1 lo1 hi2 lo2 52 (by decide) (by simpa [hMem19_eq] using hMem17_caller)]
      simp [linkedByte]; decide
    obtain ⟨m20, hs19, hB20, hA20⟩ :=
      step_addi16sp_add m19 s19 e.base 52 (by decide) (by decide) hw16_19 hB19 hA19 hPlaced0 hBase4 hImgRead0 hPc19
    let s20 := cpuStep s19 inst_addi16sp_add
    have hs20_def : s20 = cpuPut (cpuAdvance s19 2) 2#5 (s19.reg 2#5 + (((3#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) := rfl
    have hPc20 : s20.pc = e.base + BitVec.ofNat 64 54 := by
      rw [hs20_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc19, ↓reduceIte]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 52 + BitVec.ofNat 64 2 = BitVec.ofNat 64 54 from by decide]
    have hRa20 : s20.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs20_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hRa19
    have hSp20 : s20.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs20_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hSp19]
      rw [show (((3#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64 : BitVec 64) = 48#64 from by decide]
      exact BitVec.sub_add_cancel (e.cpu.reg 2#5) 48#64
    have hA0_20 : s20.reg 10#5 = 0#64 := by
      rw [hs20_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_19
    have hMem20_eq : s20.mem = s17.mem := by rw [hs20_def, cpuPut_mem, cpuAdvance_mem, hMem19_eq]
    have hPres20 : ∀ r ∈ lp64dPreservedRegs, s20.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      rcases (by simpa [lp64dPreservedRegs] using hr :
        r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
        r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hSp20
      all_goals
        rw [hs20_def, cpuPut_reg, cpuAdvance_reg]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hPres19 _ hr (by decide)
    -- Step 20: c.jr ra at 54
    have hRa20_2 : (s20.reg 1#5).toNat % 2 = 0 := by rw [hRa20]; exact hadmBase.raEven
    have hw16_20 : readValue s20.mem s20.pc 2 = 0x8082#16 := by
      rw [hPc20, read16_linked s20 e.base hi1 lo1 hi2 lo2 54 (by decide) (by simpa [hMem20_eq] using hMem17_caller)]
      simp [linkedByte]; decide
    obtain ⟨m21, hs20, _hB21, hA21⟩ :=
      step_jr_ra m20 s20 e.base 54 (by decide) (by decide) hw16_20 hB20 hA20 hPlaced0 hBase4 hImgRead0 hPc20 hRa20_2
    let s21 := cpuStep s20 inst_jr_ra
    have hs21_def : s21 = { s20 with pc := s20.reg 1#5 } := rfl
    have hPc21 : s21.pc = e.cpu.reg 1#5 := by rw [hs21_def]; exact hRa20
    have hPres21 : ∀ r ∈ lp64dPreservedRegs, s21.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs21_def]; exact hPres20 r hr
    have hA0_21 : s21.reg 10#5 = (Status.OK : Addr) := by rw [hs21_def]; exact hA0_20
    have hOut21 : HoldsU64 s21.mem a.out (if hasExecutionBool m a then 1 else 0) := by
      rw [hasExecutionBool_eq_or, hEth1, Bool.true_or]; simp only [↓reduceIte]
      exact hOut17
    have hUnch21 : ∀ p, ¬Within a.out 8 p → ¬stack e p → s21.mem p = m p := by
      intro p hnw hns; rw [hs21_def]; dsimp only; rw [hMem20_eq]; exact hOutside17 p hnw hns
    let evs : List Event :=
      [mkEvent e.cpu inst_addi16sp_sub, mkEvent s1 inst_sdsp_4_1, mkEvent s2 inst_sdsp_0_10,
       mkEvent s3 inst_sdsp_1_11, mkEvent s4 inst_addi4spn, mkEvent s5 (inst_auipc hi1),
       mkEvent s6 (inst_jalr lo1),
       mkEvent s7 e1Inst0, mkEvent es1 e1Inst1, mkEvent es2 e1Inst2,
       mkEvent es3 e1Inst3, mkEvent es4 e1Inst4, mkEvent es5 e1Inst5,
       mkEvent f1Cpu inst_ldsp_t0, mkEvent s14 inst_bne,
       mkEvent s15 inst_ldsp_a1, mkEvent s16 inst_sd_t0_a1, mkEvent s17 inst_li_a0,
       mkEvent s18 inst_ldsp_ra, mkEvent s19 inst_addi16sp_add, mkEvent s20 inst_jr_ra]
    have hWalk : SailDWalk e.canRead 0 e.sail e.cpu m21 s21 evs := by
      apply SailDWalk.step (by rfl) (by rfl) hs0 hs1_def hAgree1
      apply SailDWalk.step (by rfl) (by rfl) hs1 hs2_def hAgree2
      apply SailDWalk.step (by rfl) (by rfl) hs2 hs3_def hAgree3
      apply SailDWalk.step (by rfl) (by rfl) hs3 hs4_def hAgree4
      apply SailDWalk.step (by rfl) (by rfl) hs4 hs5_def hAgree5
      apply SailDWalk.step (by rfl) (by rfl) hs5 hs6_def hAgree6
      apply SailDWalk.call (by rfl) hs6 hs7_def hAgree7
      apply SailDWalk.step (by rfl) (by rfl) he1_0 hes1_def hA8
      apply SailDWalk.step (by rfl) (by rfl) he1_1 hes2_def hA9
      apply SailDWalk.step (by rfl) (by rfl) he1_2 hes3_def hA10
      apply SailDWalk.step (by rfl) (by rfl) he1_3 hes4_def hA11
      apply SailDWalk.step (by rfl) (by rfl) he1_4 hes5_def hA12
      apply SailDWalk.ret (by rfl) he1_5 hf1_def hAF1
      apply SailDWalk.step (by rfl) (by rfl) hs13 hs14_def hA14
      apply SailDWalk.step (by rfl) (by rfl) hs14 hs15_def hA15
      apply SailDWalk.step (by rfl) (by rfl) hs15 hs16_def hA16
      apply SailDWalk.step (by rfl) (by rfl) hs16 hs17_def hA17
      apply SailDWalk.step (by rfl) (by rfl) hs17 hs18_def hA18
      apply SailDWalk.step (by rfl) (by rfl) hs18 hs19_def hA19
      apply SailDWalk.step (by rfl) (by rfl) hs19 hs20_def hA20
      exact SailDWalk.done (by rfl) hs20 hs21_def hA21
    have hLen : evs.length = stepBound m a := by
      dsimp only [evs, stepBound]; simp only [hEth1, ↓reduceIte]; rfl
    have hStkLe : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 64 := by
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [mkEvent]
      · simpa [mkEvent, hSp1_eq] using hsub48
      · simpa [mkEvent, hSp2_eq] using hsub48
      · simpa [mkEvent, hSp3_eq] using hsub48
      · simpa [mkEvent, hSp4_eq] using hsub48
      · simpa [mkEvent, hSp5_eq] using hsub48
      · simpa [mkEvent, hSp6_eq] using hsub48
      · simpa [mkEvent, hSp7_eq] using hsub48
      · simpa [mkEvent, hes1_sp] using hsub48
      · simpa [mkEvent, hes2_sp] using hsub48
      · simpa [mkEvent, hes3_sp] using hsub48
      · simpa [mkEvent, hes4_sp] using hsub48
      · simpa [mkEvent, hes5_sp] using hsub48
      · simpa [mkEvent, hSpF1] using hsub48
      · simpa [mkEvent, hSp14] using hsub48
      · simpa [mkEvent, hSp15] using hsub48
      · simpa [mkEvent, hSp16] using hsub48
      · simpa [mkEvent, hSp17] using hsub48
      · simpa [mkEvent, hSp18] using hsub48
      · simpa [mkEvent, hSp19] using hsub48
      · simp [mkEvent, hSp20]
    have hReads : dataBytes e false evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])
        else
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])) := by
      simp only [hEth1, ↓reduceIte]
      have hStk_f1_16 : ∀ k < 8, stack e (f1Cpu.reg 2#5 + 16#64 + BitVec.ofNat 64 k) := by
        intro k hk; apply hFrameSubStack; unfold Within
        have hnat : (f1Cpu.reg 2#5 + 16#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 32 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, hSpF1_nat, show (16#64 : BitVec 64).toNat = 16 from rfl, BitVec.toNat_ofNat,
            show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
      have hStk_s15_8 : ∀ k < 8, stack e (s15.reg 2#5 + 8#64 + BitVec.ofNat 64 k) := by
        intro k hk; apply hFrameSubStack; unfold Within
        have hnat : (s15.reg 2#5 + 8#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 40 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, hSp15, BitVec.toNat_sub_of_le h48le,
            show (48#64 : BitVec 64).toNat = 48 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
            show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
      have hStk_s18_32 : ∀ k < 8, stack e (s18.reg 2#5 + 32#64 + BitVec.ofNat 64 k) := by
        intro k hk; apply hFrameSubStack; unfold Within
        have hnat : (s18.reg 2#5 + 32#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 16 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, hSp18, BitVec.toNat_sub_of_le h48le,
            show (48#64 : BitVec 64).toNat = 48 from rfl, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
            show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
      simp (config := {decide := true}) only [dataBytes, evs, mkEvent, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
        List.filter_cons, List.filter_nil, List.filter_append, ↓reduceIte]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        DataAccess.addresses, List.filter_append]
      rw [hStk_filt _ hStk_f1_16, hStk_filt _ hStk_s15_8, hStk_filt _ hStk_s18_32, hS7_10_48]
      simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.append_nil]
      by_cases him : image e (addr (a.validator + 48)) <;> simp [him, hVal48_not_stk]
    have hWrites : dataBytes e true evs = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) := by
      simp (config := {decide := true}) only [dataBytes, evs, mkEvent, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
        List.filter_cons, List.filter_nil, List.filter_append, ↓reduceIte]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        DataAccess.addresses, List.filter_append]
      rw [hStk_filt _ hStk_s1_32, hStk_filt _ hStk_s2_0, hStk_filt _ hStk_s3_8, hStk_filt _ hStk_es3_11, hA1_16]
      simp only [List.nil_append]
      rw [List.filter_eq_self.mpr]
      intro p hp
      simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩
      exact hOut_ok k hk
    have hCalls : calls e evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          ["lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential",
           "lantern_has_compounding_withdrawal_credential",
           "lantern_is_compounding_withdrawal_credential"]) := by
      simp only [hEth1, ↓reduceIte]
      simp only [calls, evs, mkEvent, targetAt, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt,
        List.filterMap_cons, List.filterMap_nil, Option.map_none, Option.map_some]
      have hT6 : Sail.BitVec.update (s6.reg 1#5 + lo1.signExtend 64) 0 0#1 = c1Base := by
        rw [sail_update_even _ _hTarget6Mod, hTarget6]
      simp only [hT6, hName1]
    exact ⟨m21, s21, evs, hWalk, hLen, hStkLe, hPc21, hPres21, hA0_21, hOut21, hUnch21, hReads, hWrites, hCalls⟩
  · -- Branch 2: hasEth1Bool = false -> bne untaken -> e.base + 24
    have hEth1False : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = false := by
      cases hb : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩
      · rfl
      · exact absurd hb hEth1
    have hPc15_F : s15.pc = e.base + BitVec.ofNat 64 24 := by
      rw [hs15_def]; dsimp only
      rw [hT0_14, hEth1False]
      simp (config := {decide := true}) only [↓reduceIte,
        cpuAdvance, hPc14, BitVec.add_assoc,
        show BitVec.ofNat 64 20 + BitVec.ofNat 64 4 = BitVec.ofNat 64 24 from by decide]
    -- Step 15: c.ldsp a0, 0(sp) at 24
    have hWinA0_15 : RAMWindow (s15.reg 2#5) 8 := by
      unfold RAMWindow
      rw [hSp15, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
    have hAlignA0_15 : (s15.reg 2#5).toNat % 8 = 0 := by
      rw [hSp15, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
    have hSpanA0_15 : canReadSpan e.canRead (s15.reg 2#5) 8 = true := by
      apply canReadSpan_of; intro j hj
      exact (hadmBase.stackPerm _ (hFrameSubStack _ (by
        unfold Within
        have hnat : (s15.reg 2#5 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 48 + j := by
          rw [BitVec.toNat_add, hSp15, BitVec.toNat_sub_of_le h48le,
            show (48#64 : BitVec 64).toNat = 48 from rfl, BitVec.toNat_ofNat,
            show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega)]; omega
        rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega))).1
    obtain ⟨m16, hs15, hB16, hA16⟩ :=
      step_ldsp_a0 m15 s15 e.base hi1 lo1 hi2 lo2 hB15 hA15 hPlaced0 hBase4 hImgRead0
        (by simpa [hMem15_eq] using hMemF1_caller) hPc15_F hWinA0_15 hAlignA0_15 hSpanA0_15
    let s16 := cpuStep s15 inst_ldsp_a0
    have hs16_def : s16 = cpuPut (cpuAdvance s15 2) 10#5 (read64Mem s15.mem (s15.reg 2#5)) := rfl
    have hPc16 : s16.pc = e.base + BitVec.ofNat 64 26 := by
      rw [hs16_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc15_F, ↓reduceIte]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 24 + BitVec.ofNat 64 2 = BitVec.ofNat 64 26 from by decide]
    have hSp16 : s16.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
      rw [hs16_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp15
    have hA0_16 : s16.reg 10#5 = addr a.validator := by
      rw [hs16_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hSp15, hMem15_eq, ← hSp7_eq]
      exact read64Mem_of_bytes hMemF1_val
    have hMem16_eq : s16.mem = f1Cpu.mem := by rw [hs16_def, cpuPut_mem, cpuAdvance_mem, hMem15_eq]
    have hPres16 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s16.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2
      rcases (by simpa [lp64dPreservedRegs] using hr :
        r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
        r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne2
      all_goals
        rw [hs16_def, cpuPut_reg, cpuAdvance_reg]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hPres15 _ hr hne2
    -- Step 16: c.ldsp a1, 8(sp) at 26
    have hWinA1_16 : RAMWindow (s16.reg 2#5 + 8#64) 8 := by
      unfold RAMWindow
      have hnat : (s16.reg 2#5 + 8#64).toNat = (e.cpu.reg 2#5).toNat - 40 := by
        rw [BitVec.toNat_add, hSp16, BitVec.toNat_sub_of_le h48le,
          show (48#64 : BitVec 64).toNat = 48 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [hnat]; omega
    have hAlignA1_16 : (s16.reg 2#5 + 8#64).toNat % 8 = 0 := by
      have hnat : (s16.reg 2#5 + 8#64).toNat = (e.cpu.reg 2#5).toNat - 40 := by
        rw [BitVec.toNat_add, hSp16, BitVec.toNat_sub_of_le h48le,
          show (48#64 : BitVec 64).toNat = 48 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [hnat]; omega
    have hSpanA1_16 : canReadSpan e.canRead (s16.reg 2#5 + 8#64) 8 = true := by
      apply canReadSpan_of; intro j hj
      exact (hadmBase.stackPerm _ (hFrameSubStack _ (by
        unfold Within
        have hnat : (s16.reg 2#5 + 8#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 40 + j := by
          rw [BitVec.toNat_add, BitVec.toNat_add, hSp16, BitVec.toNat_sub_of_le h48le,
            show (48#64 : BitVec 64).toNat = 48 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
            show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega))).1
    have hw16_16 : readValue s16.mem s16.pc 2 = 0x65a2#16 := by
      rw [hPc16, read16_linked s16 e.base hi1 lo1 hi2 lo2 26 (by decide) (by simpa [hMem16_eq] using hMemF1_caller)]
      simp [linkedByte]; decide
    obtain ⟨m17, hs16, hB17, hA17⟩ :=
      step_ldsp_a1 m16 s16 e.base 26 (by decide) (by decide) hw16_16 hB16 hA16 hPlaced0 hBase4 hImgRead0 hPc16 hWinA1_16 hAlignA1_16 hSpanA1_16
    let s17 := cpuStep s16 inst_ldsp_a1
    have hs17_def : s17 = cpuPut (cpuAdvance s16 2) 11#5 (read64Mem s16.mem (s16.reg 2#5 + 8#64)) := rfl
    have hPc17 : s17.pc = e.base + BitVec.ofNat 64 28 := by
      rw [hs17_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc16, ↓reduceIte]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 26 + BitVec.ofNat 64 2 = BitVec.ofNat 64 28 from by decide]
    have hSp17 : s17.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
      rw [hs17_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp16
    have hA0_17 : s17.reg 10#5 = addr a.validator := by
      rw [hs17_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_16
    have hA1_17 : s17.reg 11#5 = addr a.out := by
      rw [hs17_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hSp16, hMem16_eq, ← hSp7_eq]
      exact read64Mem_of_bytes hMemF1_out
    have hMem17_eq : s17.mem = f1Cpu.mem := by rw [hs17_def, cpuPut_mem, cpuAdvance_mem, hMem16_eq]
    have hPres17 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s17.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2
      rcases (by simpa [lp64dPreservedRegs] using hr :
        r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
        r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne2
      all_goals
        rw [hs17_def, cpuPut_reg, cpuAdvance_reg]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hPres16 _ hr hne2
    -- Step 17: auipc ra, hi2 at 28
    have hw32_17 : readValue s17.mem s17.pc 4 = auipcWord hi2 := by
      rw [hPc17, read32_linked s17 e.base hi1 lo1 hi2 lo2 28 (by decide) (by simpa [hMem17_eq] using hMemF1_caller)]
      simpa [linkedByte] using word32_bytes_roundtrip (auipcWord hi2)
    have hnrvc_17 : isRVC (readValue s17.mem s17.pc 2) = false := by
      rw [hPc17, read16_linked s17 e.base hi1 lo1 hi2 lo2 28 (by decide) (by simpa [hMem17_eq] using hMemF1_caller)]
      simp only [linkedByte]; exact isRVC_of_low3 _ _ (auipc_low_mod4 hi2)
    obtain ⟨m18, hs17, hB18, hA18⟩ :=
      step_auipc m17 s17 e.base 28 (by decide) (by decide) hi2 hw32_17 hnrvc_17 hB17 hA17 hPlaced0 hBase4 hImgRead0 hPc17
    let s18 := cpuStep s17 (inst_auipc hi2)
    have hs18_def : s18 = cpuPut (cpuAdvance s17 4) 1#5 (s17.pc + (hi2 +++ 0#12).signExtend 64) := rfl
    have hPc18 : s18.pc = e.base + BitVec.ofNat 64 32 := by
      rw [hs18_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc17, ↓reduceIte]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 28 + BitVec.ofNat 64 4 = BitVec.ofNat 64 32 from by decide]
    have hSp18 : s18.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
      rw [hs18_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp17
    have hA0_18 : s18.reg 10#5 = addr a.validator := by
      rw [hs18_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_17
    have hA1_18 : s18.reg 11#5 = addr a.out := by
      rw [hs18_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1_17
    have hMem18_eq : s18.mem = f1Cpu.mem := by rw [hs18_def, cpuPut_mem, cpuAdvance_mem, hMem17_eq]
    have hTarget18 : s18.reg 1#5 + lo2.signExtend 64 = c2Base := by
      have hRa18 : s18.reg 1#5 = e.base + 28#64 + (hi2 +++ 0#12).signExtend 64 := by
        rw [hs18_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hPc17]
      rw [hRa18, signExtend_auipc_shift]; exact hReloc2
    have hTarget18Mod : (s18.reg 1#5 + lo2.signExtend 64).toNat % 2 = 0 := by rw [hTarget18]; omega
    have hPres18 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s18.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2
      rcases (by simpa [lp64dPreservedRegs] using hr :
        r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
        r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne2
      all_goals
        rw [hs18_def, cpuPut_reg, cpuAdvance_reg]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hPres17 _ hr hne2
    -- Step 18: jalr ra, lo2(ra) at 32
    have hw32_18 : readValue s18.mem s18.pc 4 = jalrWord lo2 := by
      rw [hPc18, read32_linked s18 e.base hi1 lo1 hi2 lo2 32 (by decide) (by simpa [hMem18_eq] using hMemF1_caller)]
      simp only [linkedByte]; exact word32_bytes_roundtrip (jalrWord lo2)
    have hnrvc_18 : isRVC (readValue s18.mem s18.pc 2) = false := by
      rw [hPc18, read16_linked s18 e.base hi1 lo1 hi2 lo2 32 (by decide) (by simpa [hMem18_eq] using hMemF1_caller)]
      simp only [linkedByte]; exact isRVC_of_low3 _ _ (jalr_low_mod4 lo2)
    obtain ⟨m19, hs18, hB19, hA19⟩ :=
      step_jalr m18 s18 e.base 32 (by decide) (by decide) lo2 hw32_18 hnrvc_18 hB18 hA18 hPlaced0 hBase4 hImgRead0 hPc18 hTarget18Mod
    let s19 := cpuStep s18 (inst_jalr lo2)
    have hs19_def : s19 = { cpuPut s18 1#5 (cpuAdvance s18 4).pc with
        pc := Sail.BitVec.update (s18.reg 1#5 + lo2.signExtend 64) 0 0#1 } := rfl
    have hPc19 : s19.pc = c2Base := by rw [hs19_def]; dsimp only; rw [sail_update_even _ hTarget18Mod, hTarget18]
    have hRa19 : s19.reg 1#5 = e.base + BitVec.ofNat 64 36 := by
      rw [hs19_def, cpu_with_pc_reg, cpuPut_reg]
      simp only [show ((1#5 : Reg) = 0) = False from by decide, ↓reduceIte, cpuAdvance, hPc18]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 32 + BitVec.ofNat 64 4 = BitVec.ofNat 64 36 from by decide]
    have hSp19 : s19.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
      rw [hs19_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp18
    have hSp19_nat : (s19.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 48 := by rw [hSp19, BitVec.toNat_sub_of_le h48le]; rfl
    have hA0_19 : s19.reg 10#5 = addr a.validator := by
      rw [hs19_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_18
    have hA1_19 : s19.reg 11#5 = addr a.out := by
      rw [hs19_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1_18
    have hMem19_eq : s19.mem = f1Cpu.mem := by rw [hs19_def, cpu_with_pc_mem, cpuPut_mem, hMem18_eq]
    have hPres19 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s19.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2
      rcases (by simpa [lp64dPreservedRegs] using hr :
        r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
        r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne2
      all_goals
        rw [hs19_def, cpu_with_pc_reg, cpuPut_reg]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hPres18 _ hr hne2
    -- Phase c2 (14 steps)
    obtain ⟨mc1, mc2, mc3, mc4, mc5, mc6, mc7, mc8, mc9, mc10, mc11, mc12, mc13,
      cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9, cs10, cs11, cs12, cs13, f2Cpu, f2Sail, evs2,
      hcw0, hcw1, hcw2, hcw3, hcw4, hcw5, hcw6, hcw7, hcw8, hcw9, hcw10, hcw11, hcw12, hcw13,
      hCA1, hCA2, hCA3, hCA4, hCA5, hCA6, hCA7, hCA8, hCA9, hCA10, hCA11, hCA12, hCA13, hCAF2, hCBF2,
      hcs1_def, hcs2_def, hcs3_def, hcs4_def, hcs5_def, hcs6_def, hcs7_def, hcs8_def, hcs9_def,
      hcs10_def, hcs11_def, hcs12_def, hcs13_def, hf2_def, hevs2_def,
      hcs1_sp, hcs5_a10, hcs8_a11, hcs11_sp, hcs4_target,
      hEvs2Sp, hPcF2, hSpF2, hA0_F2, hPresF2, hOut2,
      hMemF2_ra, hMemF2_caller, hOutsideF2_64⟩ :=
      eval_c2_phase e m a hadmBase hEnt c2Base c3Base hi1 lo1 hi2 lo2 hi3 lo3
        m19 s19 hText hCR hBase4 hName3 hReloc3 hC2Win hC2Align hC2Pad22 hC2Pad23 hC2Props
        (fun p hp => (hC2Disj p hp).2) hC3Win hC3Align hC3Props hNoWrapBase hNoWrapC2 hNoWrapC3 hSpRange
        hB19 hA19 hPc19 hRa19 hSp19 hSp19_nat hA0_19 hA1_19
        (by simpa [hMem19_eq, hSp19, ← hSp7_eq] using hMemF1_ra)
        (by simpa [hMem19_eq] using hMemF1_c2)
        (by simpa [hMem19_eq] using hMemF1_c3)
        (by simpa [hMem19_eq] using hMemF1_caller)
        (by intro p hp; rw [hMem19_eq]; apply hOutsideF1_48; rwa [hSp7_nat, ← hSp19_nat])
    have hSpF2_nat : (f2Cpu.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 48 := by
      rw [hSpF2, BitVec.toNat_sub_of_le h48le]; rfl
    have hPresF2' : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → f2Cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2; rw [hPresF2 r hr hne2, hPres19 r hr hne2]
    -- Step 33: c.ldsp ra, 32(sp) at 36
    have hWinRaF2 : RAMWindow (f2Cpu.reg 2#5 + 32#64) 8 := by
      unfold RAMWindow
      have hnat : (f2Cpu.reg 2#5 + 32#64).toNat = (e.cpu.reg 2#5).toNat - 16 := by
        rw [BitVec.toNat_add, hSpF2_nat, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hnat]; omega
    have hAlignRaF2 : (f2Cpu.reg 2#5 + 32#64).toNat % 8 = 0 := by
      have hnat : (f2Cpu.reg 2#5 + 32#64).toNat = (e.cpu.reg 2#5).toNat - 16 := by
        rw [BitVec.toNat_add, hSpF2_nat, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hnat]; omega
    have hSpanRaF2 : canReadSpan e.canRead (f2Cpu.reg 2#5 + 32#64) 8 = true := by
      apply canReadSpan_of; intro j hj
      exact (hadmBase.stackPerm _ (hFrameSubStack _ (by
        unfold Within
        have hnat : (f2Cpu.reg 2#5 + 32#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
          rw [BitVec.toNat_add, BitVec.toNat_add, hSpF2_nat, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
            show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega))).1
    have hw16_33 : readValue f2Cpu.mem f2Cpu.pc 2 = 0x7082#16 := by
      rw [hPcF2, read16_linked f2Cpu e.base hi1 lo1 hi2 lo2 36 (by decide) hMemF2_caller]; simp [linkedByte]; decide
    obtain ⟨m34, hs33, hB34, hA34⟩ :=
      step_ldsp_ra f2Sail f2Cpu e.base 36 (by decide) (by decide) hw16_33 hCBF2 hCAF2 hPlaced0 hBase4 hImgRead0 hPcF2 hWinRaF2 hAlignRaF2 hSpanRaF2
    let s34 := cpuStep f2Cpu inst_ldsp_ra
    have hs34_def : s34 = cpuPut (cpuAdvance f2Cpu 2) 1#5 (read64Mem f2Cpu.mem (f2Cpu.reg 2#5 + 32#64)) := rfl
    have hPc34 : s34.pc = e.base + BitVec.ofNat 64 38 := by
      rw [hs34_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPcF2, ↓reduceIte]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 36 + BitVec.ofNat 64 2 = BitVec.ofNat 64 38 from by decide]
    have hRa34 : s34.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs34_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hSpF2, ← hSp19]
      exact read64Mem_of_bytes hMemF2_ra
    have hSp34 : s34.reg 2#5 = e.cpu.reg 2#5 - 48#64 := by
      rw [hs34_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSpF2
    have hA0_34 : s34.reg 10#5 = 0#64 := by
      rw [hs34_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_F2
    have hMem34_eq : s34.mem = f2Cpu.mem := by rw [hs34_def, cpuPut_mem, cpuAdvance_mem]
    have hPres34 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s34.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr hne2
      rcases (by simpa [lp64dPreservedRegs] using hr :
        r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
        r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne2
      all_goals
        rw [hs34_def, cpuPut_reg, cpuAdvance_reg]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hPresF2' _ hr hne2
    -- Step 34: c.addi16sp +48 at 38
    have hw16_34 : readValue s34.mem s34.pc 2 = 0x6145#16 := by
      rw [hPc34, read16_linked s34 e.base hi1 lo1 hi2 lo2 38 (by decide) (by simpa [hMem34_eq] using hMemF2_caller)]; simp [linkedByte]; decide
    obtain ⟨m35, hs34, hB35, hA35⟩ :=
      step_addi16sp_add m34 s34 e.base 38 (by decide) (by decide) hw16_34 hB34 hA34 hPlaced0 hBase4 hImgRead0 hPc34
    let s35 := cpuStep s34 inst_addi16sp_add
    have hs35_def : s35 = cpuPut (cpuAdvance s34 2) 2#5 (s34.reg 2#5 + (((3#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) := rfl
    have hPc35 : s35.pc = e.base + BitVec.ofNat 64 40 := by
      rw [hs35_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc34, ↓reduceIte]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 38 + BitVec.ofNat 64 2 = BitVec.ofNat 64 40 from by decide]
    have hRa35 : s35.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs35_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hRa34
    have hSp35 : s35.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs35_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte, hSp34]
      rw [show (((3#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64 : BitVec 64) = 48#64 from by decide]
      exact BitVec.sub_add_cancel (e.cpu.reg 2#5) 48#64
    have hA0_35 : s35.reg 10#5 = 0#64 := by
      rw [hs35_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0_34
    have hMem35_eq : s35.mem = f2Cpu.mem := by rw [hs35_def, cpuPut_mem, cpuAdvance_mem, hMem34_eq]
    have hPres35 : ∀ r ∈ lp64dPreservedRegs, s35.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      rcases (by simpa [lp64dPreservedRegs] using hr :
        r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
        r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hSp35
      all_goals
        rw [hs35_def, cpuPut_reg, cpuAdvance_reg]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hPres34 _ hr (by decide)
    -- Step 35: c.jr ra at 40
    have hRa35_2 : (s35.reg 1#5).toNat % 2 = 0 := by rw [hRa35]; exact hadmBase.raEven
    have hw16_35 : readValue s35.mem s35.pc 2 = 0x8082#16 := by
      rw [hPc35, read16_linked s35 e.base hi1 lo1 hi2 lo2 40 (by decide) (by simpa [hMem35_eq] using hMemF2_caller)]; simp [linkedByte]; decide
    obtain ⟨m36, hs35, _hB36, hA36⟩ :=
      step_jr_ra m35 s35 e.base 40 (by decide) (by decide) hw16_35 hB35 hA35 hPlaced0 hBase4 hImgRead0 hPc35 hRa35_2
    let s36 := cpuStep s35 inst_jr_ra
    have hs36_def : s36 = { s35 with pc := s35.reg 1#5 } := rfl
    have hPc36 : s36.pc = e.cpu.reg 1#5 := by rw [hs36_def]; exact hRa35
    have hPres36 : ∀ r ∈ lp64dPreservedRegs, s36.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs36_def]; exact hPres35 r hr
    have hA0_36 : s36.reg 10#5 = (Status.OK : Addr) := by rw [hs36_def]; exact hA0_35
    have hOut36 : HoldsU64 s36.mem a.out (if hasExecutionBool m a then 1 else 0) := by
      rw [hasExecutionBool_eq_or, hEth1False, Bool.false_or]
      simpa [hs36_def, hMem35_eq] using hOut2
    have hUnch36 : ∀ p, ¬Within a.out 8 p → ¬stack e p → s36.mem p = m p := by
      intro p hnw hns
      rw [hs36_def]; dsimp only; rw [hMem35_eq]
      apply hOutsideF2_64 p hnw
      intro hn64; apply hns; unfold stack; unfold Within at hn64
      rw [BitVec.toNat_sub_of_le h64le, show (64#64 : BitVec 64).toNat = 64 from rfl] at hn64
      have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
      rw [hr2, hStackBound]; omega
    let evs : List Event :=
      [mkEvent e.cpu inst_addi16sp_sub, mkEvent s1 inst_sdsp_4_1, mkEvent s2 inst_sdsp_0_10,
       mkEvent s3 inst_sdsp_1_11, mkEvent s4 inst_addi4spn, mkEvent s5 (inst_auipc hi1),
       mkEvent s6 (inst_jalr lo1),
       mkEvent s7 e1Inst0, mkEvent es1 e1Inst1, mkEvent es2 e1Inst2,
       mkEvent es3 e1Inst3, mkEvent es4 e1Inst4, mkEvent es5 e1Inst5,
       mkEvent f1Cpu inst_ldsp_t0, mkEvent s14 inst_bne,
       mkEvent s15 inst_ldsp_a0, mkEvent s16 inst_ldsp_a1, mkEvent s17 (inst_auipc hi2), mkEvent s18 (inst_jalr lo2)] ++
      evs2 ++
      [mkEvent f2Cpu inst_ldsp_ra, mkEvent s34 inst_addi16sp_add, mkEvent s35 inst_jr_ra]
    have hWalkC2 : SailDWalk e.canRead 1 m19 s19 m36 s36
        (evs2 ++ [mkEvent f2Cpu inst_ldsp_ra, mkEvent s34 inst_addi16sp_add, mkEvent s35 inst_jr_ra]) := by
      rw [hevs2_def]
      dsimp only [List.cons_append, List.nil_append]
      apply SailDWalk.step (by rfl) (by rfl) hcw0 hcs1_def hCA1
      apply SailDWalk.step (by rfl) (by rfl) hcw1 hcs2_def hCA2
      apply SailDWalk.step (by rfl) (by rfl) hcw2 hcs3_def hCA3
      apply SailDWalk.step (by rfl) (by rfl) hcw3 hcs4_def hCA4
      apply SailDWalk.call (by rfl) hcw4 hcs5_def hCA5
      apply SailDWalk.step (by rfl) (by rfl) hcw5 hcs6_def hCA6
      apply SailDWalk.step (by rfl) (by rfl) hcw6 hcs7_def hCA7
      apply SailDWalk.step (by rfl) (by rfl) hcw7 hcs8_def hCA8
      apply SailDWalk.step (by rfl) (by rfl) hcw8 hcs9_def hCA9
      apply SailDWalk.step (by rfl) (by rfl) hcw9 hcs10_def hCA10
      apply SailDWalk.ret (by rfl) hcw10 hcs11_def hCA11
      apply SailDWalk.step (by rfl) (by rfl) hcw11 hcs12_def hCA12
      apply SailDWalk.step (by rfl) (by rfl) hcw12 hcs13_def hCA13
      apply SailDWalk.ret (by rfl) hcw13 hf2_def hCAF2
      apply SailDWalk.step (by rfl) (by rfl) hs33 hs34_def hA34
      apply SailDWalk.step (by rfl) (by rfl) hs34 hs35_def hA35
      exact SailDWalk.done (by rfl) hs35 hs36_def hA36
    have hWalk : SailDWalk e.canRead 0 e.sail e.cpu m36 s36 evs := by
      dsimp only [evs]
      rw [List.append_assoc]
      apply SailDWalk.step (by rfl) (by rfl) hs0 hs1_def hAgree1
      apply SailDWalk.step (by rfl) (by rfl) hs1 hs2_def hAgree2
      apply SailDWalk.step (by rfl) (by rfl) hs2 hs3_def hAgree3
      apply SailDWalk.step (by rfl) (by rfl) hs3 hs4_def hAgree4
      apply SailDWalk.step (by rfl) (by rfl) hs4 hs5_def hAgree5
      apply SailDWalk.step (by rfl) (by rfl) hs5 hs6_def hAgree6
      apply SailDWalk.call (by rfl) hs6 hs7_def hAgree7
      apply SailDWalk.step (by rfl) (by rfl) he1_0 hes1_def hA8
      apply SailDWalk.step (by rfl) (by rfl) he1_1 hes2_def hA9
      apply SailDWalk.step (by rfl) (by rfl) he1_2 hes3_def hA10
      apply SailDWalk.step (by rfl) (by rfl) he1_3 hes4_def hA11
      apply SailDWalk.step (by rfl) (by rfl) he1_4 hes5_def hA12
      apply SailDWalk.ret (by rfl) he1_5 hf1_def hAF1
      apply SailDWalk.step (by rfl) (by rfl) hs13 hs14_def hA14
      apply SailDWalk.step (by rfl) (by rfl) hs14 hs15_def hA15
      apply SailDWalk.step (by rfl) (by rfl) hs15 hs16_def hA16
      apply SailDWalk.step (by rfl) (by rfl) hs16 hs17_def hA17
      apply SailDWalk.step (by rfl) (by rfl) hs17 hs18_def hA18
      apply SailDWalk.call (by rfl) hs18 hs19_def hA19
      exact hWalkC2
    have hLen : evs.length = stepBound m a := by
      dsimp only [evs, stepBound]; simp only [hEth1False, Bool.false_eq_true, ↓reduceIte, hevs2_def]; rfl
    have hStkLe : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 64 := by
      intro ev hev
      simp only [evs, List.mem_append] at hev
      rcases hev with (hev | hev) | hev
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl
        · simp [mkEvent]
        · simpa [mkEvent, hSp1_eq] using hsub48
        · simpa [mkEvent, hSp2_eq] using hsub48
        · simpa [mkEvent, hSp3_eq] using hsub48
        · simpa [mkEvent, hSp4_eq] using hsub48
        · simpa [mkEvent, hSp5_eq] using hsub48
        · simpa [mkEvent, hSp6_eq] using hsub48
        · simpa [mkEvent, hSp7_eq] using hsub48
        · simpa [mkEvent, hes1_sp] using hsub48
        · simpa [mkEvent, hes2_sp] using hsub48
        · simpa [mkEvent, hes3_sp] using hsub48
        · simpa [mkEvent, hes4_sp] using hsub48
        · simpa [mkEvent, hes5_sp] using hsub48
        · simpa [mkEvent, hSpF1] using hsub48
        · simpa [mkEvent, hSp14] using hsub48
        · simpa [mkEvent, hSp15] using hsub48
        · simpa [mkEvent, hSp16] using hsub48
        · simpa [mkEvent, hSp17] using hsub48
        · simpa [mkEvent, hSp18] using hsub48
      · exact hEvs2Sp ev hev
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl
        · simpa [mkEvent, hSpF2] using hsub48
        · simpa [mkEvent, hSp34] using hsub48
        · simp [mkEvent, hSp35]
    have hReads : dataBytes e false evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])
        else
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])) := by
      simp only [hEth1False, Bool.false_eq_true, ↓reduceIte]
      have hStk_f1_16 : ∀ k < 8, stack e (f1Cpu.reg 2#5 + 16#64 + BitVec.ofNat 64 k) := by
        intro k hk; apply hFrameSubStack; unfold Within
        have hnat : (f1Cpu.reg 2#5 + 16#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 32 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, hSpF1_nat, show (16#64 : BitVec 64).toNat = 16 from rfl, BitVec.toNat_ofNat,
            show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
      have hStk_s15_0 : ∀ k < 8, stack e (s15.reg 2#5 + BitVec.ofNat 64 k) := by
        intro k hk; apply hFrameSubStack; unfold Within
        have hnat : (s15.reg 2#5 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 48 + k := by
          rw [BitVec.toNat_add, hSp15, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl, BitVec.toNat_ofNat,
            show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega)]; omega
        rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
      have hStk_s16_8 : ∀ k < 8, stack e (s16.reg 2#5 + 8#64 + BitVec.ofNat 64 k) := by
        intro k hk; apply hFrameSubStack; unfold Within
        have hnat : (s16.reg 2#5 + 8#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 40 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, hSp16, BitVec.toNat_sub_of_le h48le,
            show (48#64 : BitVec 64).toNat = 48 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
            show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
      have hStk_cs11_0 : ∀ k < 8, stack e (cs11.reg 2#5 + BitVec.ofNat 64 k) := by
        intro k hk; rw [hcs11_sp]; unfold stack
        have hnat : (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 64 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_sub_of_le h64le, show (64#64 : BitVec 64).toNat = 64 from rfl, BitVec.toNat_ofNat,
            show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega)]; omega
        have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
        rw [hnat, hr2, hStackBound]; omega
      have hStk_f2_32 : ∀ k < 8, stack e (f2Cpu.reg 2#5 + 32#64 + BitVec.ofNat 64 k) := by
        intro k hk; apply hFrameSubStack; unfold Within
        have hnat : (f2Cpu.reg 2#5 + 32#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 16 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_add, hSpF2_nat, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
            show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hnat, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
      dsimp only [evs]
      rw [hevs2_def]
      have hmk_c2_1 : mkEvent cs1 c2Inst1 = ⟨cs1.pc, cs1.reg 2#5, [⟨true, cs1.reg 2#5, 8⟩], none⟩ := rfl
      have hmk_c3_0 : mkEvent cs5 c3Inst0 = ⟨cs5.pc, cs5.reg 2#5, [⟨false, cs5.reg 10#5, 1⟩], none⟩ := rfl
      have hmk_c2_5 : mkEvent cs11 c2Inst5 = ⟨cs11.pc, cs11.reg 2#5, [⟨false, cs11.reg 2#5, 8⟩], none⟩ := rfl
      rw [hmk_c2_1, hmk_c3_0, hmk_c2_5]
      simp (config := {decide := true}) only [dataBytes, mkEvent, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.nil_append, dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
        DataAccess.addresses, List.filter_append, List.filter_cons, List.filter_nil, ↓reduceIte]
      rw [hStk_filt _ hStk_f1_16, hStk_filt _ hStk_s15_0, hStk_filt _ hStk_s16_8, hStk_filt _ hStk_cs11_0,
        hStk_filt _ hStk_f2_32, hS7_10_48, hcs5_a10]
      simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.append_nil]
      by_cases him : image e (addr (a.validator + 48)) <;> simp [him, hVal48_not_stk]
    have hWrites : dataBytes e true evs = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) := by
      have hStk_cs1_0 : ∀ k < 8, stack e (cs1.reg 2#5 + BitVec.ofNat 64 k) := by
        intro k hk; rw [hcs1_sp]; unfold stack
        have hnat : (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 64 + k := by
          rw [BitVec.toNat_add, BitVec.toNat_sub_of_le h64le, show (64#64 : BitVec 64).toNat = 64 from rfl, BitVec.toNat_ofNat,
            show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega)]; omega
        have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
        rw [hnat, hr2, hStackBound]; omega
      dsimp only [evs]
      rw [hevs2_def]
      have hmk_c2_1 : mkEvent cs1 c2Inst1 = ⟨cs1.pc, cs1.reg 2#5, [⟨true, cs1.reg 2#5, 8⟩], none⟩ := rfl
      have hmk_c3_0 : mkEvent cs5 c3Inst0 = ⟨cs5.pc, cs5.reg 2#5, [⟨false, cs5.reg 10#5, 1⟩], none⟩ := rfl
      have hmk_c2_5 : mkEvent cs11 c2Inst5 = ⟨cs11.pc, cs11.reg 2#5, [⟨false, cs11.reg 2#5, 8⟩], none⟩ := rfl
      rw [hmk_c2_1, hmk_c3_0, hmk_c2_5]
      simp (config := {decide := true}) only [dataBytes, mkEvent, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.nil_append, dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
        DataAccess.addresses, List.filter_append, List.filter_cons, List.filter_nil, ↓reduceIte]
      rw [hStk_filt _ hStk_s1_32, hStk_filt _ hStk_s2_0, hStk_filt _ hStk_s3_8, hStk_filt _ hStk_es3_11,
        hStk_filt _ hStk_cs1_0, hcs8_a11]
      simp only [List.nil_append, List.append_nil]
      rw [List.filter_eq_self.mpr]
      intro p hp
      simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩
      exact hOut_ok k hk
    have hCalls : calls e evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          ["lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential",
           "lantern_has_compounding_withdrawal_credential",
           "lantern_is_compounding_withdrawal_credential"]) := by
      simp only [hEth1False, Bool.false_eq_true, ↓reduceIte]
      have hT6 : Sail.BitVec.update (s6.reg 1#5 + lo1.signExtend 64) 0 0#1 = c1Base := by
        rw [sail_update_even _ _hTarget6Mod, hTarget6]
      have hT18 : Sail.BitVec.update (s18.reg 1#5 + lo2.signExtend 64) 0 0#1 = c2Base := by
        rw [sail_update_even _ hTarget18Mod, hTarget18]
      have hT_c2_4 : Sail.BitVec.update (cs4.reg 1#5 + lo3.signExtend 64) 0 0#1 = c3Base := by
        rw [sail_update_even _ (by rw [hcs4_target]; omega), hcs4_target]
      dsimp only [evs]
      rw [hevs2_def]
      dsimp only [c2Inst0, c2Inst1, c2Inst2, c2Inst3, c2Inst4, c2Inst5, c2Inst6, c2Inst7,
        c3Inst0, c3Inst1, c3Inst2, c3Inst3, c3Inst4, c3Inst5,
        e1Inst2, e1Inst3, inst_auipc, inst_jalr, inst_jr_ra, inst_li_a0]
      simp only [calls, mkEvent, targetAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt,
        List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Option.map_none, Option.map_some,
        List.append_nil]
      simp only [hT6, hT18, hT_c2_4, hName1, hName2, hName3]
      rfl
    exact ⟨m36, s36, evs, hWalk, hLen, hStkLe, hPc36, hPres36, hA0_36, hOut36, hUnch36, hReads, hWrites, hCalls⟩

private theorem foldl_max_le (xs : List Nat) (init bound : Nat)
    (hi : init ≤ bound) (hx : ∀ x ∈ xs, x ≤ bound) :
    xs.foldl max init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x rest ih =>
    apply ih
    · exact Nat.max_le.mpr ⟨hi, hx x (by simp)⟩
    · intro y hy; exact hx y (by simp [hy])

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
    split at hp
    · split at hp
      · simp at hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        left; change Within a.validator 128 _
        simpa only [BitVec.add_zero] using addr_within_sub hEnt.2.1 (off := 48) (by omega) (show 0 < 1 by omega)
    · simp only [List.mem_append] at hp
      rcases hp with hp | hp <;> (
        split at hp
        · simp at hp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp
          left; change Within a.validator 128 _
          simpa only [BitVec.add_zero] using addr_within_sub hEnt.2.1 (off := 48) (by omega) (show 0 < 1 by omega))
  · intro p hnw _ hns
    simp only [project]
    exact hMemUnch p hnw hns
  · intro _ p hst; cases hst
  · intro _; rfl
  · simp only [project, hCalls, spec]
    split
    · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; simp [hc]
    · intro c hc; exact hc
  · simp only [project, stackUse, spec]
    apply foldl_max_le _ 0 64 (by omega)
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨ev, hev, rfl⟩
    exact hStkLe ev hev
  · simp only [project, hLen, stepBound]; exact Nat.le_refl _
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
  have him : image e₁ (addr (a.validator + 48)) ↔ image e₂ (addr (a.validator + 48)) := by
    simp [image, hbase, htext]
  have hm48 : m₁ (addr (a.validator + 48)) = m₂ (addr (a.validator + 48)) := by
    apply hmemPub
    · show Within a.validator 128 (addr (a.validator + 48))
      unfold Within
      have hf := he1.2.1; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · intro h; cases h
  have hEth1Eq : HasEth1WithdrawalCredential.hasEth1Bool m₁ ⟨a.validator, a.out⟩ =
      HasEth1WithdrawalCredential.hasEth1Bool m₂ ⟨a.validator, a.out⟩ := by
    simp only [HasEth1WithdrawalCredential.hasEth1Bool_eq, hm48]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [project, hreads1, hreads2, hEth1Eq]
    rw [decide_eq_decide.mpr him]
  · simp only [project, hwrites1, hwrites2]
  · simp only [project, hcalls1, hcalls2, hEth1Eq]
  · rfl
  · simp only [project, hlen1, hlen2, stepBound, hEth1Eq]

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
    l[i]! = l[i]'hi := by
  simp [hi]

private def nvBase : Addr := 0x80000000#64
private def nvC1Base : Addr := 0x80000100#64
private def nvC2Base : Addr := 0x80000200#64
private def nvC3Base : Addr := 0x80000300#64
private def nvHi1 : BitVec 20 := 0#20
private def nvLo1 : BitVec 12 := 0x0f6#12
private def nvHi2 : BitVec 20 := 0#20
private def nvLo2 : BitVec 12 := 0x1e4#12
private def nvHi3 : BitVec 20 := 0#20
private def nvLo3 : BitVec 12 := 0x0f8#12
private def nvRa : Addr := 0x80000400#64
private def nvVal : Nat := 0x80001000
private def nvOut : Nat := 0x80001100
private def nvSp : Addr := 0x80002000#64
private def nvArgs : Args := ⟨nvVal, nvOut⟩

private def nvCallerBytes : List (BitVec 8) :=
  (List.range 56).map (linkedByte nvHi1 nvLo1 nvHi2 nvLo2)

private theorem nvCallerBytes_length : nvCallerBytes.length = 56 := by
  simp [nvCallerBytes]

private theorem nvCallerBytes_eq (i : Nat) (hi : i < 56) :
    nvCallerBytes[i]' (by rw [nvCallerBytes_length]; exact hi) = linkedByte nvHi1 nvLo1 nvHi2 nvLo2 i := by
  simp [nvCallerBytes]

private def nvC1Bytes : List (BitVec 8) :=
  (List.range 16).map (fun i => C1Bytes[i]!.toBitVec)

private theorem nvC1Bytes_length : nvC1Bytes.length = 16 := by simp [nvC1Bytes]

private theorem nvC1Bytes_eq (i : Nat) (hi : i < 16) :
    nvC1Bytes[i]' (by rw [nvC1Bytes_length]; exact hi) = C1Bytes[i]!.toBitVec := by
  simp [nvC1Bytes]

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
  if 0x80000000 ≤ n ∧ n < 0x80000000 + 56 then nvCallerBytes[n - 0x80000000]!
  else if 0x80000100 ≤ n ∧ n < 0x80000100 + 16 then nvC1Bytes[n - 0x80000100]!
  else if 0x80000200 ≤ n ∧ n < 0x80000200 + 22 then nvC2Bytes[n - 0x80000200]!
  else if 0x80000300 ≤ n ∧ n < 0x80000300 + 16 then nvC3Bytes[n - 0x80000300]!
  else 0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillBytes (fillBytes (fillBytes (fillZeros ∅ 0x80000000 0x2000)
    0x80000000 nvCallerBytes) 0x80000100 nvC1Bytes) 0x80000200 nvC2Bytes)
    0x80000300 nvC3Bytes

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
    ¬Within nvBase.toNat 56 (a + BitVec.ofNat 64 k) ∧
    ¬Within nvC1Base.toNat 16 (a + BitVec.ofNat 64 k) ∧
    ¬Within nvC2Base.toNat 24 (a + BitVec.ofNat 64 k) ∧
    ¬Within nvC3Base.toNat 16 (a + BitVec.ofNat 64 k))

private def nvCalleeName (p : Addr) : String :=
  if p = nvC1Base then "lantern_has_eth1_withdrawal_credential"
  else if p = nvC2Base then "lantern_has_compounding_withdrawal_credential"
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
      (fillBytes (fillBytes (fillBytes (fillZeros ∅ 0x80000000 0x2000) 0x80000000 nvCallerBytes) 0x80000100 nvC1Bytes) 0x80000200 nvC2Bytes)
      0x80000300 nvC3Bytes (p.toNat - 0x80000300) hlen
    rw [show 0x80000300 + (p.toNat - 0x80000300) = p.toNat by omega] at hit
    rw [hit]
    dsimp only [nvMem]
    have h0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 56) := by omega
    have h1' : ¬(0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 16) := by omega
    have h2 : ¬(0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 22) := by omega
    simp only [h0, h1', h2, h3, and_self, ↓reduceIte]
    exact congrArg some (list_getElem!_eq nvC3Bytes (p.toNat - 0x80000300) hlen).symm
  · rw [fillBytes_get?_miss _ 0x80000300 nvC3Bytes p.toNat (by rw [nvC3Bytes_length]; omega)]
    by_cases h2 : 0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 22
    · have hlen : p.toNat - 0x80000200 < nvC2Bytes.length := by rw [nvC2Bytes_length]; omega
      have hit := fillBytes_get?_hit
        (fillBytes (fillBytes (fillZeros ∅ 0x80000000 0x2000) 0x80000000 nvCallerBytes) 0x80000100 nvC1Bytes)
        0x80000200 nvC2Bytes (p.toNat - 0x80000200) hlen
      rw [show 0x80000200 + (p.toNat - 0x80000200) = p.toNat by omega] at hit
      rw [hit]
      dsimp only [nvMem]
      have h0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 56) := by omega
      have h1' : ¬(0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 16) := by omega
      simp only [h0, h1', h2, and_self, ↓reduceIte]
      exact congrArg some (list_getElem!_eq nvC2Bytes (p.toNat - 0x80000200) hlen).symm
    · rw [fillBytes_get?_miss _ 0x80000200 nvC2Bytes p.toNat (by rw [nvC2Bytes_length]; omega)]
      by_cases h1' : 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 16
      · have hlen : p.toNat - 0x80000100 < nvC1Bytes.length := by rw [nvC1Bytes_length]; omega
        have hit := fillBytes_get?_hit
          (fillBytes (fillZeros ∅ 0x80000000 0x2000) 0x80000000 nvCallerBytes)
          0x80000100 nvC1Bytes (p.toNat - 0x80000100) hlen
        rw [show 0x80000100 + (p.toNat - 0x80000100) = p.toNat by omega] at hit
        rw [hit]
        dsimp only [nvMem]
        have h0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 56) := by omega
        simp only [h0, h1', and_self, ↓reduceIte]
        exact congrArg some (list_getElem!_eq nvC1Bytes (p.toNat - 0x80000100) hlen).symm
      · rw [fillBytes_get?_miss _ 0x80000100 nvC1Bytes p.toNat (by rw [nvC1Bytes_length]; omega)]
        by_cases h0 : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 56
        · have hlen : p.toNat - 0x80000000 < nvCallerBytes.length := by rw [nvCallerBytes_length]; omega
          have hit := fillBytes_get?_hit
            (fillZeros ∅ 0x80000000 0x2000)
            0x80000000 nvCallerBytes (p.toNat - 0x80000000) hlen
          rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hit
          rw [hit]
          dsimp only [nvMem]
          simp only [h0, and_self, ↓reduceIte]
          exact congrArg some (list_getElem!_eq nvCallerBytes (p.toNat - 0x80000000) hlen).symm
        · rw [fillBytes_get?_miss _ 0x80000000 nvCallerBytes p.toNat (by rw [nvCallerBytes_length]; omega)]
          rw [fillZeros_get? ∅ 0x80000000 0x2000 p.toNat (by omega)]
          simp [nvMem, h0, h1', h2, h3]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBytesLen : bytes0.size = 56 := rfl
  have hC1Len : C1Bytes.size = 16 := rfl
  have hC2Len : C2Bytes.size = 22 := rfl
  have hC3Len : C3Bytes.size = 16 := rfl
  have hnvBase : nvBase.toNat = 0x80000000 := rfl
  have hnvC1 : nvC1Base.toNat = 0x80000100 := rfl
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
      bound := 64
      calleeName := nvCalleeName
      view := StateAgrees canReadPred nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase 56 ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi1 nvLo1 nvHi2 nvLo2 i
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
      nvC1Base, nvC2Base, nvC3Base, nvHi1, nvHi2, nvHi3, nvLo1, nvLo2, nvLo3,
      rfl, by simp [e, nvCalleeName],
      by simp [e, nvCalleeName, nvC1Base, nvC2Base],
      by simp [e, nvCalleeName, nvC1Base, nvC2Base, nvC3Base],
      by decide, by decide, by decide, rfl,
      by unfold RAMWindow; rw [hnvC1]; omega, by decide,
      fun p hp => by
        unfold Within at hp; rw [hnvC1] at hp
        refine ⟨decide_eq_true (by omega), ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2]; rw [hnvSp]; omega
        · simp only [e, image, Within, hBytesLen]; rw [hnvBase]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]
          intro ⟨_, _, h⟩
          have h0 := h 0 (by omega); simp only [BitVec.add_zero] at h0
          apply h0.2.1; unfold Within; rw [hnvC1]; exact hp,
      fun i hi => by
        have hi' : i < 16 := by simpa [hC1Len] using hi
        change nvMem (nvC1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec
        have hnat : (nvC1Base + BitVec.ofNat 64 i).toNat = 0x80000100 + i := by simp [nvC1Base]; omega
        dsimp only [nvMem]; rw [hnat]
        have h0 : ¬(0x80000000 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000000 + 56) := by omega
        have h1 : 0x80000100 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000100 + 16 := by omega
        simp only [h0, h1, and_self, ↓reduceIte]
        rw [show 0x80000100 + i - 0x80000100 = i by omega, list_getElem!_eq nvC1Bytes i (by rw [nvC1Bytes_length]; exact hi')]
        exact nvC1Bytes_eq i hi',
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
          apply h0.2.2.1; unfold Within; rw [hnvC2]; omega,
      fun p hp => by unfold Within at hp ⊢; rw [hnvC2] at hp; rw [hnvC1, hnvC3]; omega,
      fun p hp => by unfold Within at hp ⊢; rw [hnvC1] at hp; rw [hnvC3]; omega,
      fun i hi => by
        have hi' : i < 22 := by simpa [hC2Len] using hi
        change nvMem (nvC2Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte nvHi3 nvLo3 i
        have hnat : (nvC2Base + BitVec.ofNat 64 i).toNat = 0x80000200 + i := by simp [nvC2Base]; omega
        dsimp only [nvMem]; rw [hnat]
        have h0 : ¬(0x80000000 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000000 + 56) := by omega
        have h1 : ¬(0x80000100 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000100 + 16) := by omega
        have h2 : 0x80000200 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000200 + 22 := by omega
        simp only [h0, h1, h2, and_self, ↓reduceIte]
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
          apply h0.2.2.2; unfold Within; rw [hnvC3]; exact hp,
      fun i hi => by
        have hi' : i < 16 := by simpa [hC3Len] using hi
        change nvMem (nvC3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec
        have hnat : (nvC3Base + BitVec.ofNat 64 i).toNat = 0x80000300 + i := by simp [nvC3Base]; omega
        dsimp only [nvMem]; rw [hnat]
        have h0 : ¬(0x80000000 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000000 + 56) := by omega
        have h1 : ¬(0x80000100 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000100 + 16) := by omega
        have h2 : ¬(0x80000200 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000200 + 22) := by omega
        have h3 : 0x80000300 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000300 + 16 := by omega
        simp only [h0, h1, h2, h3, and_self, ↓reduceIte]
        rw [show 0x80000300 + i - 0x80000300 = i by omega, list_getElem!_eq nvC3Bytes i (by rw [nvC3Bytes_length]; exact hi')]
        exact nvC3Bytes_eq i hi'⟩
  · refine ⟨nvSail_board, nvSail_view,
      ⟨by unfold RAMWindow; rw [hnvBase]; omega, by decide, ?_⟩,
      ?_, fun _ => rfl, by simp [e, nvCpu, nvBase], by decide, ?_, ?_, by decide, rfl, ?_,
      by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hi' : i < 56 := by simpa [hBytesLen] using hi
      change nvMem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi1 nvLo1 nvHi2 nvLo2 i
      have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by simp [nvBase]; omega
      have h0 : 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + 56 := by omega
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
    · simp only [spec]; change 0x80000000 + 64 ≤ (nvCpu.reg 2).toNat ∧ (nvCpu.reg 2).toNat ≤ 0x100000000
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
      rw [hpk, hnvBase, hnvC1, hnvC2, hnvC3]; omega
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
      rw [hpk, hnvBase, hnvC1, hnvC2, hnvC3]; omega

end Witness
end Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential

namespace Lantern.RISCV64.lantern_has_execution_withdrawal_credential

abbrev machine : Lantern.Contract.Machine Lantern.Reference.HasExecutionWithdrawalCredential.Args :=
  Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.HasExecutionWithdrawalCredential.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.stepBound

theorem equal :
    Lantern.Reference.HasExecutionWithdrawalCredential.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.equal

theorem publicTrace :
    Lantern.Reference.HasExecutionWithdrawalCredential.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.HasExecutionWithdrawalCredential.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.nonVacuity

end Lantern.RISCV64.lantern_has_execution_withdrawal_credential
end
