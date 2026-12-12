import LanternReference.HasEth1WithdrawalCredential
import LanternReference.IsCompoundingWithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternReference.HasExecutionWithdrawalCredential
import LanternReference.GetMaxEffectiveBalance
import LanternReference.IsPartiallyWithdrawableValidator
import LanternModels.RISCV64.lantern_has_eth1_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_has_compounding_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_has_execution_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_get_max_effective_balanceImage
import LanternModels.RISCV64.lantern_is_partially_withdrawable_validatorImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_has_eth1_withdrawal_credential.Equal
import LanternProofs.RISCV64.lantern_has_compounding_withdrawal_credential.Equal
import LanternProofs.RISCV64.lantern_has_execution_withdrawal_credential.Equal
import LanternProofs.RISCV64.lantern_get_max_effective_balance.Equal

/-!
# Equality Proof: `lantern_is_partially_withdrawable_validator` on RISC-V (LP64D)

Genuine Sail-based formal verification for `lantern_is_partially_withdrawable_validator`
across `capella..deneb` (`bytes0`, 76 bytes, calls `lantern_has_eth1_withdrawal_credential`)
and `electra..gloas` (`bytes1`, 74 bytes + 2-byte fetch window pad, calls
`lantern_get_max_effective_balance` and `lantern_has_execution_withdrawal_credential`).
Zero `sorry`, zero axioms, zero `bv_decide`, zero `native_decide`.
-/

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_partially_withdrawable_validator

open LeanRV64D LeanRV64D.Functions
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_partially_withdrawable_validator
open Lantern.Reference
open Lantern.Reference.IsPartiallyWithdrawableValidator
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
private abbrev GmbBytes :=
  Lantern.Models.RISCV64.lantern_get_max_effective_balance.bytes0
private abbrev ExecBytes :=
  Lantern.Models.RISCV64.lantern_has_execution_withdrawal_credential.bytes0

def argsList (a : Args) : List Nat := [a.validator, a.balance, a.out]

def tailExtraSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  (if u64At m (a.validator + 80) = maxEffVal m a then 0 else 1) +
  (if maxEffVal m a < u64At m a.balance then 0 else 1)

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if 5 ≤ a.fork.number then
    26 +
      Lantern.RISCV64.lantern_get_max_effective_balance.stepBound m ⟨a.preset, a.validator, 0⟩ +
      Lantern.RISCV64.lantern_has_execution_withdrawal_credential.stepBound m ⟨a.validator, 0⟩ +
      tailExtraSteps m a
  else
    33 + tailExtraSteps m a

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| 0x00000097#32

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| 0x000080e7#32

def linkedByte0 (hi1 : BitVec 20) (lo1 : BitVec 12) (i : Nat) : BitVec 8 :=
  if 26 ≤ i ∧ i < 30 then (auipcWord hi1).extractLsb' (8 * (i - 26)) 8
  else if 30 ≤ i ∧ i < 34 then (jalrWord lo1).extractLsb' (8 * (i - 30)) 8
  else if 46 ≤ i ∧ i < 50 then (0x00638363#32 : BitVec 32).extractLsb' (8 * (i - 46)) 8
  else if 56 ≤ i ∧ i < 60 then (0x00736363#32 : BitVec 32).extractLsb' (8 * (i - 56)) 8
  else bytes0[i]!.toBitVec

def linkedByte1 (hiG : BitVec 20) (loG : BitVec 12) (hiE : BitVec 20) (loE : BitVec 12) (i : Nat) :
    BitVec 8 :=
  if 12 ≤ i ∧ i < 16 then (auipcWord hiG).extractLsb' (8 * (i - 12)) 8
  else if 16 ≤ i ∧ i < 20 then (jalrWord loG).extractLsb' (8 * (i - 16)) 8
  else if 24 ≤ i ∧ i < 28 then (auipcWord hiE).extractLsb' (8 * (i - 24)) 8
  else if 28 ≤ i ∧ i < 32 then (jalrWord loE).extractLsb' (8 * (i - 28)) 8
  else if 44 ≤ i ∧ i < 48 then (0x00638363#32 : BitVec 32).extractLsb' (8 * (i - 44)) 8
  else if 54 ≤ i ∧ i < 58 then (0x00736363#32 : BitVec 32).extractLsb' (8 * (i - 54)) 8
  else bytes1[i]!.toBitVec

private abbrev inst_addi16sp_sub : instruction := .Make_instruction_C (.C_ADDI16SP 60#6)
private abbrev inst_sdsp_48_ra : instruction := .Make_instruction_C (.C_SDSP (6#6, .Regidx 1#5))
private abbrev inst_sdsp_0_a0 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5))
private abbrev inst_sdsp_8_a1 : instruction := .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5))
private abbrev inst_sdsp_16_a2 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 12#5))

private abbrev inst_lui_t0 : instruction := .Make_instruction_U (.UTYPE (0x1dd#20, .Regidx 5#5, .LUI))
private abbrev inst_addi_t0 : instruction := .Make_instruction_I (.ITYPE (0xd65#12, .Regidx 5#5, .Regidx 5#5, .ADDI))
private abbrev inst_slli_t0 : instruction := .Make_instruction_C (.C_SLLI (14#6, .Regidx 5#5))
private abbrev inst_sdsp_24_t0 : instruction := .Make_instruction_C (.C_SDSP (3#6, .Regidx 5#5))
private abbrev inst_ldsp_0_a0 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5))
private abbrev inst_addi4spn_32 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 8#8))
private abbrev inst_addi4spn_24 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 6#8))

private abbrev inst_auipc (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
private abbrev inst_jalr (lo : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))

private abbrev inst_ldsp_8_a1 : instruction := .Make_instruction_C (.C_LDSP (1#6, .Regidx 11#5))
private abbrev inst_ldsp_32_t0 : instruction := .Make_instruction_C (.C_LDSP (4#6, .Regidx 5#5))
private abbrev inst_ldsp_24_t1 : instruction := .Make_instruction_C (.C_LDSP (3#6, .Regidx 6#5))
private abbrev inst_ld_80_t2 : instruction := .Make_instruction_L (.LOAD (80#12, .Regidx 10#5, .Regidx 7#5, false, 8))
private abbrev inst_beq : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 6#5, .Regidx 7#5, .BEQ))
private abbrev inst_li_t0_0 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 5#5))
private abbrev inst_ld_0_t2 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 7#5, false, 8))
private abbrev inst_bltu : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 7#5, .Regidx 6#5, .BLTU))
private abbrev inst_ldsp_16_a2 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 12#5))
private abbrev inst_sd_t0_a2 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8))
private abbrev inst_li_a0_0 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev inst_ldsp_48_ra : instruction := .Make_instruction_C (.C_LDSP (6#6, .Regidx 1#5))
private abbrev inst_addi16sp_add : instruction := .Make_instruction_C (.C_ADDI16SP 4#6)
private abbrev inst_jr_ra : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

def isCall : instruction → Bool :=
  Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isCall

def isRet : instruction → Bool :=
  Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.isRet

abbrev store64Mem := Lantern.Proofs.RISCV64.SailData.Mem.store64Mem


def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP 60#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (((60#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))
  | .Make_instruction_C (.C_ADDI16SP 4#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (((4#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))
  | .Make_instruction_C (.C_SDSP (6#6, .Regidx 1#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 48#64) (s.reg 1#5) }
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5) (s.reg 10#5) }
  | .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 8#64) (s.reg 11#5) }
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 12#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 16#64) (s.reg 12#5) }
  | .Make_instruction_C (.C_SDSP (3#6, .Regidx 5#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 24#64) (s.reg 5#5) }
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 (read64Mem s.mem (s.reg 2#5))
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 2#5 + 8#64))
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 2#5 + 16#64))
  | .Make_instruction_C (.C_LDSP (3#6, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 6#5 (read64Mem s.mem (s.reg 2#5 + 24#64))
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (read64Mem s.mem (s.reg 2#5 + 32#64))
  | .Make_instruction_C (.C_LDSP (6#6, .Regidx 1#5)) =>
      cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 48#64))
  | .Make_instruction_U (.UTYPE (0x1dd#20, .Regidx 5#5, .LUI)) =>
      cpuPut (cpuAdvance s 4) 5#5 (((0x1dd#20 : BitVec 20) +++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (0xd65#12, .Regidx 5#5, .Regidx 5#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 5#5 (s.reg 5#5 + (0xd65#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_SLLI (14#6, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (s.reg 5#5 <<< 14)
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 8#8)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 32#64)
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 6#8)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 24#64)
  | .Make_instruction_L (.LOAD (80#12, .Regidx 10#5, .Regidx 7#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 7#5 (read64Mem s.mem (s.reg 10#5 + (80#12 : BitVec 12).signExtend 64))
  | .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 7#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 7#5 (read64Mem s.mem (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64))
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 6#5, .Regidx 7#5, .BEQ)) =>
      { s with pc := if s.reg 7#5 = s.reg 6#5 then s.pc + (6#13 : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 7#5, .Regidx 6#5, .BLTU)) =>
      { s with pc := if (s.reg 6#5).toNat < (s.reg 7#5).toNat then s.pc + (6#13 : BitVec 13).signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 0#64
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 5#5) }
  -- `lantern_get_max_effective_balance` specific instructions (disjoint from caller & exec)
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
  -- Delegates to `lantern_has_execution_withdrawal_credential` (covers `exec`, `c1`, `c2`, `c3`, `AUIPC`, `JALR`, `C_JR`, `C_LI a0`)
  | i => Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s i

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (6#6, .Regidx 1#5)) =>
      [{ write := true, address := s.reg 2#5 + 48#64, bytes := 8 }]
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5)) =>
      [{ write := true, address := s.reg 2#5, bytes := 8 }]
  | .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5)) =>
      [{ write := true, address := s.reg 2#5 + 8#64, bytes := 8 }]
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 12#5)) =>
      [{ write := true, address := s.reg 2#5 + 16#64, bytes := 8 }]
  | .Make_instruction_C (.C_SDSP (3#6, .Regidx 5#5)) =>
      [{ write := true, address := s.reg 2#5 + 24#64, bytes := 8 }]
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5)) =>
      [{ write := false, address := s.reg 2#5, bytes := 8 }]
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 11#5)) =>
      [{ write := false, address := s.reg 2#5 + 8#64, bytes := 8 }]
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 12#5)) =>
      [{ write := false, address := s.reg 2#5 + 16#64, bytes := 8 }]
  | .Make_instruction_C (.C_LDSP (3#6, .Regidx 6#5)) =>
      [{ write := false, address := s.reg 2#5 + 24#64, bytes := 8 }]
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 5#5)) =>
      [{ write := false, address := s.reg 2#5 + 32#64, bytes := 8 }]
  | .Make_instruction_C (.C_LDSP (6#6, .Regidx 1#5)) =>
      [{ write := false, address := s.reg 2#5 + 48#64, bytes := 8 }]
  | .Make_instruction_L (.LOAD (80#12, .Regidx 10#5, .Regidx 7#5, false, 8)) =>
      [{ write := false, address := s.reg 10#5 + (80#12 : BitVec 12).signExtend 64, bytes := 8 }]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 7#5, false, 8)) =>
      [{ write := false, address := s.reg 11#5 + (0#12 : BitVec 12).signExtend 64, bytes := 8 }]
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8)) =>
      [{ write := true, address := s.reg 12#5, bytes := 8 }]
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 1#5)) => [⟨true, s.reg 2#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5)) => [⟨true, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 12#5)) => [⟨false, s.reg 2#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5)) => [⟨false, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3)) => [⟨true, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 1#5)) => [⟨false, s.reg 2#5 + 16#64, 8⟩]
  | i => Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.dataAccessesAt s i

def targetAt (s : CPU) : instruction → Option Addr :=
  Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt s

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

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

def HasImage0 (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  ∃ c1Base : Addr, ∃ hi1 : BitVec 20, ∃ lo1 : BitVec 12,
    relocations0 = [
      ⟨0x1a, "lantern_has_eth1_withdrawal_credential", "R_RISCV_CALL_PLT"⟩,
      ⟨0x2e, ".local+0x34", "R_RISCV_BRANCH"⟩,
      ⟨0x38, ".local+0x3e", "R_RISCV_BRANCH"⟩
    ] ∧
    e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential" ∧
    (e.base + 26#64 + (hi1.signExtend 64 <<< 12)) + lo1.signExtend 64 = c1Base ∧
    e.placed = (RAMWindow e.base 76 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte0 hi1 lo1 i) ∧
    RAMWindow c1Base 16 ∧ c1Base.toNat % 4 = 0 ∧
    (∀ p, Within c1Base.toNat 16 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
    (∀ i < C1Bytes.size, e.cpu.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec)

def HasImage1 (e : Env) : Prop :=
  e.textBytes = bytes1.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  ∃ gmbBase execBase c1Base c2Base c3Base : Addr,
    ∃ hiG hiE hiG2 hiE1 hiE2 hiC3 : BitVec 20,
    ∃ loG loE loG2 loE1 loE2 loC3 : BitVec 12,
      relocations1 = [
        ⟨0xc, "lantern_get_max_effective_balance", "R_RISCV_CALL_PLT"⟩,
        ⟨0x18, "lantern_has_execution_withdrawal_credential", "R_RISCV_CALL_PLT"⟩,
        ⟨0x2c, ".local+0x32", "R_RISCV_BRANCH"⟩,
        ⟨0x36, ".local+0x3c", "R_RISCV_BRANCH"⟩
      ] ∧
      e.calleeName gmbBase = "lantern_get_max_effective_balance" ∧
      e.calleeName execBase = "lantern_has_execution_withdrawal_credential" ∧
      e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential" ∧
      e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential" ∧
      e.calleeName c3Base = "lantern_is_compounding_withdrawal_credential" ∧
      (e.base + 12#64 + (hiG.signExtend 64 <<< 12)) + loG.signExtend 64 = gmbBase ∧
      (e.base + 24#64 + (hiE.signExtend 64 <<< 12)) + loE.signExtend 64 = execBase ∧
      (gmbBase + 8#64 + (hiG2.signExtend 64 <<< 12)) + loG2.signExtend 64 = c2Base ∧
      (execBase + 10#64 + (hiE1.signExtend 64 <<< 12)) + loE1.signExtend 64 = c1Base ∧
      (execBase + 28#64 + (hiE2.signExtend 64 <<< 12)) + loE2.signExtend 64 = c2Base ∧
      (c2Base + 8#64 + (hiC3.signExtend 64 <<< 12)) + loC3.signExtend 64 = c3Base ∧
      e.placed = (RAMWindow e.base 76 ∧ e.base.toNat % 4 = 0 ∧
        ∀ i < bytes1.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte1 hiG loG hiE loE i) ∧
      e.canRead (e.base + 74#64) 1 = true ∧ e.canRead (e.base + 75#64) 1 = true ∧
      RAMWindow gmbBase 52 ∧ gmbBase.toNat % 4 = 0 ∧
      (∀ p, Within gmbBase.toNat 52 p →
        e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
      (∀ i < GmbBytes.size,
        e.cpu.mem (gmbBase + BitVec.ofNat 64 i) =
          Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hiG2 loG2 i) ∧
      RAMWindow execBase 56 ∧ execBase.toNat % 4 = 0 ∧
      (∀ p, Within execBase.toNat 56 p →
        e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
      (∀ i < ExecBytes.size,
        e.cpu.mem (execBase + BitVec.ofNat 64 i) =
          Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte hiE1 loE1 hiE2 loE2 i) ∧
      RAMWindow c1Base 16 ∧ c1Base.toNat % 4 = 0 ∧
      (∀ p, Within c1Base.toNat 16 p →
        e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
      (∀ i < C1Bytes.size, e.cpu.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec) ∧
      RAMWindow c2Base 24 ∧ c2Base.toNat % 4 = 0 ∧
      e.canRead (c2Base + 22#64) 1 = true ∧ e.canRead (c2Base + 23#64) 1 = true ∧
      (∀ p, Within c2Base.toNat 22 p →
        e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
      (∀ i < C2Bytes.size,
        e.cpu.mem (c2Base + BitVec.ofNat 64 i) =
          Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hiC3 loC3 i) ∧
      RAMWindow c3Base 16 ∧ c3Base.toNat % 4 = 0 ∧
      (∀ p, Within c3Base.toNat 16 p →
        e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
      (∀ i < C3Bytes.size, e.cpu.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec) ∧
      (∀ p, Within gmbBase.toNat 52 p → ¬Within execBase.toNat 56 p ∧ ¬Within c1Base.toNat 16 p ∧ ¬Within c2Base.toNat 24 p ∧ ¬Within c3Base.toNat 16 p) ∧
      (∀ p, Within execBase.toNat 56 p → ¬Within c1Base.toNat 16 p ∧ ¬Within c2Base.toNat 24 p ∧ ¬Within c3Base.toNat 16 p) ∧
      (∀ p, Within c2Base.toNat 24 p → ¬Within c1Base.toNat 16 p ∧ ¬Within c3Base.toNat 16 p) ∧
      (∀ p, Within c1Base.toNat 16 p → ¬Within c3Base.toNat 16 p)

def VariantMatch (e : Env) (preset : Preset) (fork : Fork) : Prop :=
  ∃ v ∈ variants,
    v.preset = preset ∧
    v.fork = some fork ∧
    ((v.imageIdx = 0 ∧ HasImage0 e) ∨ (v.imageIdx = 1 ∧ HasImage1 e))

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.RISCV64.Contract.machine spec argsList (fun _ => True) with
    admissible := fun e m a =>
      (Lantern.Proofs.RISCV64.Contract.machine spec argsList (fun _ => True)).admissible e m a ∧
      VariantMatch e a.preset a.fork }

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
  have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat, Nat.shiftRight_eq_div_pow]
  have h97 : 0x97 < 4096 := by decide
  rw [show (2 ^ 12 : Nat) = 4096 from by decide, Nat.mul_comm hi20.toNat 4096,
    Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h97, Nat.zero_add,
    Nat.mod_eq_of_lt hlt]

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
  have hlt : lo12.toNat < 4096 := lo12.isLt
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, jalrWord_toNat, Nat.shiftRight_eq_div_pow]
  have h80 : 0x80e7 < 1048576 := by decide
  rw [show (2 ^ 20 : Nat) = 1048576 from by decide, Nat.mul_comm lo12.toNat 1048576,
    Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h80, Nat.zero_add,
    Nat.mod_eq_of_lt hlt]

private theorem auipc_ne_32 (hi20 : BitVec 20) :
    (auipcWord hi20 == 0x0100000F#32) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  have h0 : (0x0100000F#32 : BitVec 32).toNat % 4096 = 0xF := rfl
  rw [auipcWord_toNat, h0] at h; omega

private theorem auipc_ne_11_0 (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 11 0 == 0x017#12) = false := by
  rw [auipc_extract_lt12 hi20 11 0 (by omega) (by omega)]; rfl

private theorem auipc_ne_24595 (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 14 0 == 24595#15) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat] at h
  have h0 : 24595 % 2 ^ (14 - 0 + 1) % 4096 = 19 := by decide
  have h1 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ (14 - 0 + 1) % 4096 = 0x97 := by
    have : 2 ^ (14 - 0 + 1) = 4096 * 8 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 8)]; omega
  rw [h0, h1] at h; omega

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
    (ext_decode_compressed 0x7139#16).run s = .ok inst_addi16sp_sub s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_addi16sp_sub
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sdsp_48_ra (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xf806#16).run s = .ok inst_sdsp_48_ra s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_sdsp_48_ra
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sdsp_0_a0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe02a#16).run s = .ok inst_sdsp_0_a0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_sdsp_0_a0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sdsp_8_a1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe42e#16).run s = .ok inst_sdsp_8_a1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_sdsp_8_a1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sdsp_16_a2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe832#16).run s = .ok inst_sdsp_16_a2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_sdsp_16_a2
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lui_t0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x001dd2b7#32).run s = .ok inst_lui_t0 s := by
  unfold ext_decode encdec_backwards inst_lui_t0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_t0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0xd6528293#32).run s = .ok inst_addi_t0 s := by
  unfold ext_decode encdec_backwards inst_addi_t0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_slli_t0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x02ba#16).run s = .ok inst_slli_t0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_slli_t0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sdsp_24_t0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xec16#16).run s = .ok inst_sdsp_24_t0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_sdsp_24_t0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ldsp_0_a0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6502#16).run s = .ok inst_ldsp_0_a0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ldsp_0_a0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_addi4spn_32 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x100c#16).run s = .ok inst_addi4spn_32 s := by
  unfold ext_decode_compressed encdec_compressed_backwards encdec_creg_backwards inst_addi4spn_32
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_addi4spn_24 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x082c#16).run s = .ok inst_addi4spn_24 s := by
  unfold ext_decode_compressed encdec_compressed_backwards encdec_creg_backwards inst_addi4spn_24
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ldsp_8_a1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x65a2#16).run s = .ok inst_ldsp_8_a1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ldsp_8_a1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ldsp_32_t0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7282#16).run s = .ok inst_ldsp_32_t0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ldsp_32_t0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ldsp_24_t1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6362#16).run s = .ok inst_ldsp_24_t1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ldsp_24_t1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_80_t2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x05053383#32).run s = .ok inst_ld_80_t2 s := by
  unfold ext_decode encdec_backwards inst_ld_80_t2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, bool_bit_backwards, width_enc_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_beq (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00638363#32).run s = .ok inst_beq s := by
  unfold ext_decode encdec_backwards inst_beq
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_li_t0_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4281#16).run s = .ok inst_li_t0_0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_li_t0_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_0_t2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x0005b383#32).run s = .ok inst_ld_0_t2 s := by
  unfold ext_decode encdec_backwards inst_ld_0_t2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, bool_bit_backwards, width_enc_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00736363#32).run s = .ok inst_bltu s := by
  unfold ext_decode encdec_backwards inst_bltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_ldsp_16_a2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6642#16).run s = .ok inst_ldsp_16_a2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ldsp_16_a2
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd_t0_a2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00563023#32).run s = .ok inst_sd_t0_a2 s := by
  unfold ext_decode encdec_backwards inst_sd_t0_a2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, width_enc_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_li_a0_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok inst_li_a0_0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_li_a0_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ldsp_48_ra (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x70c2#16).run s = .ok inst_ldsp_48_ra s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ldsp_48_ra
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_addi16sp_add (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6121#16).run s = .ok inst_addi16sp_add s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_addi16sp_add
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_jr_ra (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok inst_jr_ra s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_jr_ra
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]


/-! ## Callee Instruction Decodes & Generic Step Lemmas -/

private abbrev e1Inst0 : instruction := .Make_instruction_L (.LOAD (0x030#12, .Regidx 10#5, .Regidx 12#5, true, 1))
private abbrev e1Inst1 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 12#5))
private abbrev e1Inst2 : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 12#5, .SLTIU))
private abbrev e1Inst3 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))

private abbrev c3Inst0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, true, 1))
private abbrev c3Inst1 : instruction := .Make_instruction_C (.C_ADDI (0x3e#6, .Regidx 12#5))

private abbrev c2Inst0 : instruction := .Make_instruction_C (.C_ADDI (0x30#6, .Regidx 2#5))
private abbrev c2Inst1 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5))
private abbrev c2Inst2 : instruction := .Make_instruction_I (.ITYPE (0x030#12, .Regidx 10#5, .Regidx 10#5, .ADDI))
private abbrev c2Inst5 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5))
private abbrev c2Inst6 : instruction := .Make_instruction_C (.C_ADDI (0x10#6, .Regidx 2#5))

private abbrev gmbInst0 : instruction := .Make_instruction_C (.C_ADDI (0x20#6, .Regidx 2#5))
private abbrev gmbInst1 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 1#5))
private abbrev gmbInst2 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5))
private abbrev gmbInst3 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 2#8))
private abbrev gmbInst6 : instruction := .Make_instruction_C (.C_LDSP (1#6, .Regidx 12#5))
private abbrev gmbInst7 : instruction := .Make_instruction_U (.UTYPE (0x001dd#20, .Regidx 13#5, .LUI))
private abbrev gmbInst8 : instruction := .Make_instruction_I (.ITYPE (0xd65#12, .Regidx 13#5, .Regidx 13#5, .ADDI))
private abbrev gmbInst9 : instruction := .Make_instruction_C (.C_SLLI (20#6, .Regidx 13#5))
private abbrev gmbInst10 : instruction := .Make_instruction_C (.C_BNEZ (6#8, .Cregidx 4#3))
private abbrev gmbInst11 : instruction := .Make_instruction_C (.C_SLLI (14#6, .Regidx 13#5))
private abbrev gmbInst12 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5))
private abbrev gmbInst13 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3))
private abbrev gmbInst15 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 1#5))
private abbrev gmbInst16 : instruction := .Make_instruction_C (.C_ADDI16SP 2#6)

private abbrev execInst0 : instruction := .Make_instruction_C (.C_ADDI16SP 61#6)
private abbrev execInst1 : instruction := .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5))
private abbrev execInst4 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 4#8))
private abbrev execInst7 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 5#5))
private abbrev execInst8 : instruction := .Make_instruction_B (.BTYPE (22#13, .Regidx 0#5, .Regidx 5#5, .BNE))
private abbrev execInst13 : instruction := .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5))
private abbrev execInst14 : instruction := .Make_instruction_C (.C_ADDI16SP 3#6)
private abbrev execInst16 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem e1Dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x03054603#32).run s = .ok e1Inst0 s := by
  unfold ext_decode encdec_backwards e1Inst0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem e1Dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x167d#16).run s = .ok e1Inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards e1Inst1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem e1Dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00163613#32).run s = .ok e1Inst2 s := by
  unfold ext_decode encdec_backwards e1Inst2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem e1Dec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe190#16).run s = .ok e1Inst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards e1Inst3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c3Dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00054603#32).run s = .ok c3Inst0 s := by
  unfold ext_decode encdec_backwards c3Inst0
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem c3Dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1679#16).run s = .ok c3Inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards c3Inst1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem c2Dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1141#16).run s = .ok c2Inst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards c2Inst0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem c2Dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe006#16).run s = .ok c2Inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards c2Inst1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c2Dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x03050513#32).run s = .ok c2Inst2 s := by
  unfold ext_decode encdec_backwards c2Inst2
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem c2Dec5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6082#16).run s = .ok c2Inst5 s := by
  unfold ext_decode_compressed encdec_compressed_backwards c2Inst5
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem c2Dec6 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0141#16).run s = .ok c2Inst6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards c2Inst6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem gmbDec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1101#16).run s = .ok gmbInst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards gmbInst0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem gmbDec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe806#16).run s = .ok gmbInst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards gmbInst1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem gmbDec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe02e#16).run s = .ok gmbInst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards gmbInst2
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem gmbDec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x002c#16).run s = .ok gmbInst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards gmbInst3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem gmbDec6 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6622#16).run s = .ok gmbInst6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards gmbInst6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem gmbDec7 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x001dd6b7#32).run s = .ok gmbInst7 s := by
  unfold ext_decode encdec_backwards gmbInst7
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem gmbDec8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0xd6568693#32).run s = .ok gmbInst8 s := by
  unfold ext_decode encdec_backwards gmbInst8
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem gmbDec9 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x06d2#16).run s = .ok gmbInst9 s := by
  unfold ext_decode_compressed encdec_compressed_backwards gmbInst9
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem gmbDec10 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe611#16).run s = .ok gmbInst10 s := by
  unfold ext_decode_compressed encdec_compressed_backwards gmbInst10
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem gmbDec11 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x06ba#16).run s = .ok gmbInst11 s := by
  unfold ext_decode_compressed encdec_compressed_backwards gmbInst11
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem gmbDec12 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6582#16).run s = .ok gmbInst12 s := by
  unfold ext_decode_compressed encdec_compressed_backwards gmbInst12
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem gmbDec13 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe194#16).run s = .ok gmbInst13 s := by
  unfold ext_decode_compressed encdec_compressed_backwards gmbInst13
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem gmbDec15 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x60c2#16).run s = .ok gmbInst15 s := by
  unfold ext_decode_compressed encdec_compressed_backwards gmbInst15
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem gmbDec16 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6105#16).run s = .ok gmbInst16 s := by
  unfold ext_decode_compressed encdec_compressed_backwards gmbInst16
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem execDec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7179#16).run s = .ok execInst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards execInst0
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem execDec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xf006#16).run s = .ok execInst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards execInst1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem execDec4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x080c#16).run s = .ok execInst4 s := by
  unfold ext_decode_compressed encdec_compressed_backwards execInst4
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem execDec7 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x62c2#16).run s = .ok execInst7 s := by
  unfold ext_decode_compressed encdec_compressed_backwards execInst7
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem execDec8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00029b63#32).run s = .ok execInst8 s := by
  unfold ext_decode encdec_backwards execInst8
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem execDec13 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7082#16).run s = .ok execInst13 s := by
  unfold ext_decode_compressed encdec_compressed_backwards execInst13
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem execDec14 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6145#16).run s = .ok execInst14 s := by
  unfold ext_decode_compressed encdec_compressed_backwards execInst14
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem execDec16 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x0055b023#32).run s = .ok execInst16 s := by
  unfold ext_decode encdec_backwards execInst16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b.bare, width_enc_backwards, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

/-! ## CPU, Memory, BitVec & Fetch Helpers -/

private theorem getLsbD_bvAppend {n m : Nat} (x : BitVec n) (y : BitVec m) (k : Nat) :
    (x.append y).getLsbD k = if k < m then y.getLsbD k else x.getLsbD (k - m) := by
  cases x; cases y; simp [BitVec.getLsbD_append]

private theorem signExtend_auipc_shift (hi20 : BitVec 20) :
    (hi20 +++ 0#12).signExtend 64 = hi20.signExtend 64 <<< 12 := by
  have hmsb : (hi20 +++ 0#12).msb = hi20.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    change (hi20.append 0#12).getLsbD 31 = hi20.getLsbD 19
    rw [getLsbD_bvAppend]; simp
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

private theorem cpu_with_pc_reg (s : CPU) (p : Addr) (r : Reg) :
    ({ s with pc := p } : CPU).reg r = s.reg r := rfl

private theorem cpu_with_pc_mem (s : CPU) (p : Addr) :
    ({ s with pc := p } : CPU).mem = s.mem := rfl

private theorem cpu_with_mem_reg (s : CPU) (m' : Lantern.Reference.Memory) (r : Reg) :
    ({ s with mem := m' } : CPU).reg r = s.reg r := rfl

private theorem cpuPut_reg_ne (s : CPU) {d r : Reg} {v : Addr} (h0 : r ≠ 0#5) (hne : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]; simp only [hne, ↓reduceIte]
  split
  · rename_i heq; exact absurd heq h0
  · rfl

private theorem cpuStep_auipc (s : CPU) (hi : BitVec 20) :
    cpuStep s (inst_auipc hi) =
      cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) := by
  simp only [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep]
  split <;> simp_all

private theorem cpuStep_jalr (s : CPU) (lo : BitVec 12) :
    cpuStep s (inst_jalr lo) =
      { cpuPut s 1#5 (cpuAdvance s 4).pc with
        pc := Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 } := by
  simp only [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep]

private theorem cpuStep_jr_ra (s : CPU) :
    cpuStep s inst_jr_ra = { s with pc := s.reg 1#5 } := rfl

private theorem cpuStep_li_a0_0 (s : CPU) :
    cpuStep s inst_li_a0_0 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl

private theorem lp64d_preserved_ne (r : Nat) (hr : r ∈ lp64dPreservedRegs) (hne2 : r ≠ 2) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧
    BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 7#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧
    BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne2
  all_goals decide

private theorem lp64d_preserved_not_one (r : Nat) (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 1#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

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

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} {k : Nat}
    (h : ∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a k = true := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    constructor
    · simpa only [BitVec.add_zero] using h 0 (Nat.zero_lt_succ k)
    · apply ih
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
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

private theorem ramWindow_sub_offset (sp : Addr) (hLow : 0x80000000 + 128 ≤ sp.toNat)
    (hHigh : sp.toNat ≤ 0x100000000) {k len : Nat} (hk : k ≤ 128) (hlen : len ≤ k) :
    RAMWindow (sp - BitVec.ofNat 64 k) len := by
  have hle : BitVec.ofNat 64 k ≤ sp := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  unfold RAMWindow
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem mod8_sub_of_mod8 (sp : Addr) (hsp : sp.toNat % 8 = 0) (hkLe : k ≤ sp.toNat)
    (hk64 : k < 2 ^ 64) (hk8 : k % 8 = 0) :
    (sp - BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have hle : BitVec.ofNat 64 k ≤ sp := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact hkLe)
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  obtain ⟨q1, hq1⟩ := Nat.dvd_of_mod_eq_zero hsp
  obtain ⟨q2, hq2⟩ := Nat.dvd_of_mod_eq_zero hk8
  rw [hq1, hq2, ← Nat.mul_sub]
  exact Nat.mul_mod_right 8 (q1 - q2)

private theorem read16_raw (s : CPU) (base : Addr) (bytes : ByteArray) (off : Nat)
    (hoff : off + 1 < bytes.size)
    (hCode : ∀ i < bytes.size, s.mem (base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((bytes[off + 1]!.toBitVec).append (bytes[off]!.toBitVec)) :=
  Lantern.Proofs.RISCV64.SailData.Mem.readValue_code_2 s base bytes.size (fun i => bytes[i]!.toBitVec) off hoff hCode

private theorem read32_raw (s : CPU) (base : Addr) (bytes : ByteArray) (off : Nat)
    (hoff : off + 3 < bytes.size)
    (hCode : ∀ i < bytes.size, s.mem (base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((bytes[off + 3]!.toBitVec).append (bytes[off + 2]!.toBitVec)).append
        (bytes[off + 1]!.toBitVec)).append (bytes[off]!.toBitVec)) :=
  Lantern.Proofs.RISCV64.SailData.Mem.readValue_code_4 s base bytes.size (fun i => bytes[i]!.toBitVec) off hoff hCode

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

private theorem read64Mem_of_bytes {m : Lantern.Reference.Memory} {base v : BitVec 64}
    (h : ∀ j < 8, m (base + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8) :
    read64Mem m base = v := by
  have b0 := h 0 (by omega); have b1 := h 1 (by omega)
  have b2 := h 2 (by omega); have b3 := h 3 (by omega)
  have b4 := h 4 (by omega); have b5 := h 5 (by omega)
  have b6 := h 6 (by omega); have b7 := h 7 (by omega)
  simp only [BitVec.add_zero] at b0
  dsimp only [read64Mem]
  rw [b0, b1, b2, b3, b4, b5, b6, b7]
  exact word64_bytes_roundtrip v

private theorem holdsU64_store64Mem (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    HoldsU64 (store64Mem m (addr a) v) a v.toNat :=
  ⟨v.isLt, Lantern.Proofs.RISCV64.SailData.Mem.u64At_store64Mem m a v hfit⟩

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

/-! ## Generic Sail Instruction Step Lemmas -/

private theorem step_c_gpr_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 2 ≤ textLen) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst exp : instruction) (rd : Reg) (val : Addr)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) rd val))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd val)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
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
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst exp rd val hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 hw16val hw16 hrvc inst hdec hret
  rw [← hCpuStep] at hagree'
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_c_sdsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 2 ≤ textLen) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (src : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (off12, .Regidx src, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst =
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + off12.signExtend 64) (s.reg src) })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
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
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src 2#5 off12 hWin hAlign hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 hw16val hw16 hrvc inst hdec hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_c_ldsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 2 ≤ textLen) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (rd : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + off12.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
  have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 2).pc) s
    2#5 rd off12 hboardNext (hAgree.regs.next _) hramNext hWin hAlign hSpanSp
  exact step_c_gpr_expanded m s base textLen off hoff hoff2 hw16val inst
    (.Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8)))
    rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64))
    hdec hw16 hrvc hexpand hexec hCpuStep hBoard hAgree hPlaced hBase2 hSpan2 hWin4 hSpan4 hPc

private theorem step_c_sd_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 2 ≤ textLen) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (src : Reg)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx src, .Regidx 11#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst =
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg src) })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 11#5) 8)
    (hAlign : (s.reg 11#5).toNat % 8 = 0) :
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
  have ha0 : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 11#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src 11#5 0#12 (by rwa [ha0]) (by rwa [ha0]) hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 hw16val hw16 hrvc inst hdec hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; dsimp only [store64Mem]; rw [ha0]; rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_c_bnez_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 2 ≤ textLen) (hoff2 : off % 2 = 0)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hw16 : readValue s.mem s.pc 2 = 0xe611#16)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some gmbInst10) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s gmbInst10) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  let exp : instruction := .Make_instruction_B (.BTYPE (12#13, .Regidx 0#5, .Regidx 12#5, .BNE))
  have hexp : (executeSupported gmbInst10).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  let pc' := (cpuAdvance s 2).pc
  have he := run_BTYPE_BNE (setNextPC m pc') s (hAgree.regs.next _)
    (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 12#5 0#5 12#13 (by decide) hm2
  have hz0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
  have he' : (executeSupported exp).run (setNextPC m pc') =
      .ok (.Retire_Success ()) (if decide (s.reg 12#5 ≠ 0#64) then setNextPC (setNextPC m pc') (s.pc + 12#64) else setNextPC m pc') := by
    rw [hz0] at he
    have hse : (12#13 : BitVec 13).signExtend 64 = 12#64 := rfl
    rw [hse] at he
    by_cases hc : s.reg 12#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch_expanded m s hAgree hBoard 2 gmbInst10 exp (decide (s.reg 12#5 ≠ 0#64)) (s.pc + 12#64) hexp he'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0xe611#16 hw16 (by decide) gmbInst10 (gmbDec10 m hBoard) hret
  have hcpu : { s with pc := if decide (s.reg 12#5 ≠ 0#64) = true then s.pc + 12#64 else pc' } = cpuStep s gmbInst10 := by
    dsimp only [cpuStep, gmbInst10, pc']
    by_cases hc : s.reg 12#5 ≠ 0#64 <;> simp [hc]
  rw [← hcpu]
  exact ⟨m', hstep, hb', hag'⟩

private theorem step_c_jr_ra_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 2 ≤ textLen) (hoff2 : off % 2 = 0)
    (hw16 : readValue s.mem s.pc 2 = 0x8082#16)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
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
    (fun _ => hSpan2) hSpan4 0x8082#16 hw16 (by decide) inst_jr_ra (dec_jr_ra m hBoard) hret
  rw [← cpuStep_jr_ra s] at hagree'
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_base_gpr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 4 ≤ textLen) (hoff2 : off % 2 = 0)
    (hw32val : BitVec 32) (inst : instruction) (rd : Reg) (val : Addr)
    (hdec : (ext_decode hw32val).run m = .ok inst m)
    (hw32 : readValue s.mem s.pc 4 = hw32val)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) rd val))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 4) rd val)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hImgRead : ∀ p, Within base.toNat textLen p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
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
    retire_gpr m s hAgree hBoard 4 inst rd val hexec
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
    hw32val hw32 hnrvc inst hdec hret
  rw [← hCpuStep] at hagree'
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_auipc_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 4 ≤ textLen) (hoff2 : off % 2 = 0)
    (hi : BitVec 20)
    (hw32 : readValue s.mem s.pc 4 = auipcWord hi)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hImgRead : ∀ p, Within base.toNat textLen p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (inst_auipc hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (inst_auipc hi)) := by
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#5 hi
  exact step_base_gpr m s base textLen off hoff hoff2 (auipcWord hi) (inst_auipc hi) 1#5
    (s.pc + (hi +++ 0#12).signExtend 64)
    (dec_auipc m hBoard hi) hw32 hnrvc hexec (cpuStep_auipc s hi) hBoard hAgree hPlaced hBase2 hImgRead hPc

private theorem step_jalr_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 4 ≤ textLen) (hoff2 : off % 2 = 0)
    (lo : BitVec 12)
    (hw32 : readValue s.mem s.pc 4 = jalrWord lo)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hImgRead : ∀ p, Within base.toNat textLen p → canRead p 1 = true)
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
    simpa [cpuStep_jalr, hMask] using hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_load64_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 4 ≤ textLen) (hoff2 : off % 2 = 0)
    (hw32val : BitVec 32) (inst : instruction) (imm : BitVec 12) (rbase rd : Reg)
    (hdec : (ext_decode hw32val).run m = .ok inst m)
    (hw32 : readValue s.mem s.pc 4 = hw32val)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hinst : inst = .Make_instruction_L (.LOAD (imm, .Regidx rbase, .Regidx rd, false, 8)))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rbase + imm.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hImgRead : ∀ p, Within base.toNat textLen p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg rbase + imm.signExtend 64) 8)
    (hAlign : (s.reg rbase + imm.signExtend 64).toNat % 8 = 0)
    (hSpanR : canReadSpan canRead (s.reg rbase + imm.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
  have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 4).pc) s
    rbase rd imm hboardNext (hAgree.regs.next _) hramNext hWin hAlign hSpanR
  rw [← hinst] at hexec
  exact step_base_gpr m s base textLen off hoff hoff2 hw32val inst rd
    (read64Mem s.mem (s.reg rbase + imm.signExtend 64))
    hdec hw32 hnrvc hexec hCpuStep hBoard hAgree hPlaced hBase2 hImgRead hPc

private theorem step_load8u_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 4 ≤ textLen) (hoff2 : off % 2 = 0)
    (hw32val : BitVec 32) (inst : instruction) (imm : BitVec 12) (rbase rd : Reg)
    (hdec : (ext_decode hw32val).run m = .ok inst m)
    (hw32 : readValue s.mem s.pc 4 = hw32val)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hinst : inst = .Make_instruction_L (.LOAD (imm, .Regidx rbase, .Regidx rd, true, 1)))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 4) rd ((s.mem (s.reg rbase + imm.signExtend 64)).zeroExtend 64))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hImgRead : ∀ p, Within base.toNat textLen p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg rbase + imm.signExtend 64) 1)
    (hRead : canRead (s.reg rbase + imm.signExtend 64) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
  have hSpan1 : canReadSpan canRead (s.reg rbase + imm.signExtend 64) 1 = true := by
    simp [canReadSpan, hRead]
  have hexec := execute_LOAD1_RAM (setNextPC m (cpuAdvance s 4).pc) s
    rbase rd imm true hboardNext (hAgree.regs.next _) hramNext hWin hSpan1
  rw [← hinst] at hexec
  exact step_base_gpr m s base textLen off hoff hoff2 hw32val inst rd
    ((s.mem (s.reg rbase + imm.signExtend 64)).zeroExtend 64)
    hdec hw32 hnrvc hexec hCpuStep hBoard hAgree hPlaced hBase2 hImgRead hPc

private theorem step_store64_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 4 ≤ textLen) (hoff2 : off % 2 = 0)
    (hw32val : BitVec 32) (inst : instruction) (src rbase : Reg)
    (hdec : (ext_decode hw32val).run m = .ok inst m)
    (hw32 : readValue s.mem s.pc 4 = hw32val)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hinst : inst = .Make_instruction_S (.STORE (0#12, .Regidx src, .Regidx rbase, 8)))
    (hCpuStep : cpuStep s inst = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg rbase) (s.reg src) })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hImgRead : ∀ p, Within base.toNat textLen p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg rbase) 8) (hAlign : (s.reg rbase).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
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
  have ha0 : s.reg rbase + (0#12 : BitVec 12).signExtend 64 = s.reg rbase := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8 m s hAgree hBoard src rbase 0#12 (by rwa [ha0]) (by rwa [ha0])
  rw [← hinst] at hret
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
    hw32val hw32 hnrvc inst hdec hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; dsimp only [store64Mem]; rw [ha0]; rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_btype_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 4 ≤ textLen) (hoff2 : off % 2 = 0)
    (hw32val : BitVec 32) (inst : instruction)
    (cond : Bool) (target : Addr)
    (hdec : (ext_decode hw32val).run m = .ok inst m)
    (hw32 : readValue s.mem s.pc 4 = hw32val)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s 4).pc) target
         else setNextPC m (cpuAdvance s 4).pc))
    (hCpuStep : cpuStep s inst = { s with pc := if cond then target else (cpuAdvance s 4).pc })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hImgRead : ∀ p, Within base.toNat textLen p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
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
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s hAgree hBoard 4 inst cond target hexec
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
    hw32val hw32 hnrvc inst hdec hret
  rw [← hCpuStep] at hag'
  exact ⟨m', hstep, hb', hag'⟩


/-! ## Trace, Stack & Event Projection Helpers -/

private theorem dataBytes_append (e : Env) (isW : Bool) (xs ys : List Event) :
    dataBytes e isW (xs ++ ys) = dataBytes e isW xs ++ dataBytes e isW ys := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

private theorem foldl_max_le (xs : List Nat) (init bound : Nat)
    (hi : init ≤ bound) (hx : ∀ x ∈ xs, x ≤ bound) :
    xs.foldl max init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    apply ih
    · exact Nat.max_le.mpr ⟨hi, hx x (by simp)⟩
    · intro y hy; exact hx y (by simp [hy])

private theorem foldl_max_ge_init (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left init x) (ih (max init x))

private theorem foldl_max_ge_mem (xs : List Nat) (init x : Nat) (hx : x ∈ xs) :
    x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hy
    · exact Nat.le_trans (Nat.le_max_right init x) (foldl_max_ge_init ys (max init x))
    · exact ih (max init y) hy

private theorem stackUse_eq_of_bound (e : Env) (evs : List Event) (B : Nat)
    (hle : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ B)
    (hhit : ∃ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat = B) :
    stackUse e evs = B := by
  apply Nat.le_antisymm
  · simp only [stackUse]
    apply foldl_max_le _ 0 B (Nat.zero_le B)
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨ev, hev, rfl⟩
    exact hle ev hev
  · rcases hhit with ⟨ev, hev, rfl⟩
    exact foldl_max_ge_mem (evs.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat) 0 _
      (List.mem_map.mpr ⟨ev, hev, rfl⟩)

private theorem read16_linked0 (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (off : Nat) (hoff : off + 1 < 76)
    (hCode : ∀ i < 76, s.mem (base + BitVec.ofNat 64 i) = linkedByte0 hi1 lo1 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((linkedByte0 hi1 lo1 (off + 1)).append (linkedByte0 hi1 lo1 off)) :=
  Lantern.Proofs.RISCV64.SailData.Mem.readValue_code_2 s base 76 (linkedByte0 hi1 lo1) off hoff hCode

private theorem read32_linked0 (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (off : Nat) (hoff : off + 3 < 76)
    (hCode : ∀ i < 76, s.mem (base + BitVec.ofNat 64 i) = linkedByte0 hi1 lo1 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((linkedByte0 hi1 lo1 (off + 3)).append (linkedByte0 hi1 lo1 (off + 2))).append
        (linkedByte0 hi1 lo1 (off + 1))).append (linkedByte0 hi1 lo1 off)) :=
  Lantern.Proofs.RISCV64.SailData.Mem.readValue_code_4 s base 76 (linkedByte0 hi1 lo1) off hoff hCode

private theorem read16_linked1 (s : CPU) (base : Addr)
    (hiG : BitVec 20) (loG : BitVec 12) (hiE : BitVec 20) (loE : BitVec 12)
    (off : Nat) (hoff : off + 1 < 74)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte1 hiG loG hiE loE i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((linkedByte1 hiG loG hiE loE (off + 1)).append (linkedByte1 hiG loG hiE loE off)) :=
  Lantern.Proofs.RISCV64.SailData.Mem.readValue_code_2 s base 74 (linkedByte1 hiG loG hiE loE) off hoff hCode

private theorem read32_linked1 (s : CPU) (base : Addr)
    (hiG : BitVec 20) (loG : BitVec 12) (hiE : BitVec 20) (loE : BitVec 12)
    (off : Nat) (hoff : off + 3 < 74)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte1 hiG loG hiE loE i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((linkedByte1 hiG loG hiE loE (off + 3)).append (linkedByte1 hiG loG hiE loE (off + 2))).append
        (linkedByte1 hiG loG hiE loE (off + 1))).append (linkedByte1 hiG loG hiE loE off)) :=
  Lantern.Proofs.RISCV64.SailData.Mem.readValue_code_4 s base 74 (linkedByte1 hiG loG hiE loE) off hoff hCode

private def tailByte (i : Nat) : BitVec 8 := linkedByte0 0#20 0#12 (34 + i)

private theorem linkedByte0_tail (hi1 : BitVec 20) (lo1 : BitVec 12) (i : Nat) (hi : i < 42) :
    linkedByte0 hi1 lo1 (34 + i) = tailByte i := by
  dsimp only [tailByte, linkedByte0]
  have h0 : ¬(26 ≤ 34 + i ∧ 34 + i < 30) := by omega
  have h1 : ¬(30 ≤ 34 + i ∧ 34 + i < 34) := by omega
  simp only [h0, h1, ↓reduceIte]

private theorem linkedByte1_tail (hiG : BitVec 20) (loG : BitVec 12) (hiE : BitVec 20) (loE : BitVec 12)
    (i : Nat) (hi : i < 42) :
    linkedByte1 hiG loG hiE loE (32 + i) = tailByte i := by
  dsimp only [tailByte, linkedByte0, linkedByte1]
  have h0 : ¬(12 ≤ 32 + i ∧ 32 + i < 16) := by omega
  have h1 : ¬(16 ≤ 32 + i ∧ 32 + i < 20) := by omega
  have h2 : ¬(24 ≤ 32 + i ∧ 32 + i < 28) := by omega
  have h3 : ¬(28 ≤ 32 + i ∧ 32 + i < 32) := by omega
  have h4 : ¬(26 ≤ 34 + i ∧ 34 + i < 30) := by omega
  have h5 : ¬(30 ≤ 34 + i ∧ 34 + i < 34) := by omega
  simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
  by_cases hb1 : 44 ≤ 32 + i ∧ 32 + i < 48
  · have hb1' : 46 ≤ 34 + i ∧ 34 + i < 50 := by omega
    simp only [hb1, hb1', and_self, ite_true, show 32 + i - 44 = 34 + i - 46 by omega]
  · have hb1' : ¬(46 ≤ 34 + i ∧ 34 + i < 50) := by omega
    simp only [hb1, hb1', ↓reduceIte]
    by_cases hb2 : 54 ≤ 32 + i ∧ 32 + i < 58
    · have hb2' : 56 ≤ 34 + i ∧ 34 + i < 60 := by omega
      simp only [hb2, hb2', and_self, ite_true, show 32 + i - 54 = 34 + i - 56 by omega]
    · have hb2' : ¬(56 ≤ 34 + i ∧ 34 + i < 60) := by omega
      simp only [hb2, hb2', ↓reduceIte]
      rcases (by omega :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
        i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨
        i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
        i = 40 ∨ i = 41) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem read16_tail (s : CPU) (base : Addr) (textLen tailOff off : Nat)
    (_hoff : tailOff + off + 1 < textLen) (hoffTail : off + 1 < 42)
    (hTail : ∀ i < 42, s.mem (base + BitVec.ofNat 64 (tailOff + i)) = tailByte i) :
    readValue s.mem (base + BitVec.ofNat 64 (tailOff + off)) 2 =
      ((tailByte (off + 1)).append (tailByte off)) := by
  have h0 := hTail off (by omega)
  have h1 := hTail (off + 1) hoffTail
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 (tailOff + off)) + 1#64 =
      base + BitVec.ofNat 64 (tailOff + (off + 1)) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]]
  rw [h0, h1]

private theorem read32_tail (s : CPU) (base : Addr) (textLen tailOff off : Nat)
    (_hoff : tailOff + off + 3 < textLen) (hoffTail : off + 3 < 42)
    (hTail : ∀ i < 42, s.mem (base + BitVec.ofNat 64 (tailOff + i)) = tailByte i) :
    readValue s.mem (base + BitVec.ofNat 64 (tailOff + off)) 4 =
      ((((tailByte (off + 3)).append (tailByte (off + 2))).append
        (tailByte (off + 1))).append (tailByte off)) := by
  have h0 := hTail off (by omega)
  have h1 := hTail (off + 1) (by omega)
  have h2 := hTail (off + 2) (by omega)
  have h3 := hTail (off + 3) hoffTail
  rw [readValue_four]
  dsimp only [read32Mem]
  rw [show (base + BitVec.ofNat 64 (tailOff + off)) + 1#64 = base + BitVec.ofNat 64 (tailOff + (off + 1)) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc],
      show (base + BitVec.ofNat 64 (tailOff + off)) + 2#64 = base + BitVec.ofNat 64 (tailOff + (off + 2)) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc],
      show (base + BitVec.ofNat 64 (tailOff + off)) + 3#64 = base + BitVec.ofNat 64 (tailOff + (off + 3)) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc],
      h0, h1, h2, h3]

private theorem read16_gmb (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 1 < 52)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hi lo (off + 1)).append
        (Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hi lo off)) :=
  Lantern.Proofs.RISCV64.SailData.Mem.readValue_code_2 s base 52
    (Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hi lo) off hoff hCode

private theorem read32_gmb (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 3 < 52)
    (hCode : ∀ i < 52, s.mem (base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hi lo (off + 3)).append
        (Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hi lo (off + 2))).append
          (Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hi lo (off + 1))).append
            (Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hi lo off)) :=
  Lantern.Proofs.RISCV64.SailData.Mem.readValue_code_4 s base 52
    (Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hi lo) off hoff hCode

private theorem read16_exec (s : CPU) (base : Addr)
    (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (off : Nat) (hoff : off + 1 < 56)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte hi1 lo1 hi2 lo2 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte hi1 lo1 hi2 lo2 (off + 1)).append
        (Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte hi1 lo1 hi2 lo2 off)) :=
  Lantern.Proofs.RISCV64.SailData.Mem.readValue_code_2 s base 56
    (Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte hi1 lo1 hi2 lo2) off hoff hCode

private theorem read32_exec (s : CPU) (base : Addr)
    (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (off : Nat) (hoff : off + 3 < 56)
    (hCode : ∀ i < 56, s.mem (base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte hi1 lo1 hi2 lo2 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte hi1 lo1 hi2 lo2 (off + 3)).append
        (Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte hi1 lo1 hi2 lo2 (off + 2))).append
          (Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte hi1 lo1 hi2 lo2 (off + 1))).append
            (Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte hi1 lo1 hi2 lo2 off)) :=
  Lantern.Proofs.RISCV64.SailData.Mem.readValue_code_4 s base 56
    (Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte hi1 lo1 hi2 lo2) off hoff hCode

private theorem read16_c2 (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 1 < 22)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi lo (off + 1)).append
        (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi lo off)) :=
  Lantern.Proofs.RISCV64.SailData.Mem.readValue_code_2 s base 22
    (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi lo) off hoff hCode

private theorem read32_c2 (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 3 < 22)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi lo (off + 3)).append
        (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi lo (off + 2))).append
          (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi lo (off + 1))).append
            (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi lo off)) :=
  Lantern.Proofs.RISCV64.SailData.Mem.readValue_code_4 s base 22
    (Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi lo) off hoff hCode

private theorem exec_store64Mem_eq :
    Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.store64Mem = store64Mem := rfl

private theorem c2_store64Mem_eq :
    Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.store64Mem = store64Mem := rfl

private theorem store64Mem_outside (m : Lantern.Reference.Memory) (base : Nat) (v : BitVec 64)
    (hfit : Fits base 8) (p : Address) (hnot : ¬Within base 8 p) :
    store64Mem m (addr base) v p = m p :=
  SailData.Mem.store64Mem_outside m base v hfit p hnot

private theorem store64Mem_byte (m : Lantern.Reference.Memory) (base : Nat) (v : BitVec 64)
    (hfit : Fits base 8) (j : Nat) (hj : j < 8) :
    store64Mem m (addr base) v (addr (base + j)) = v.extractLsb' (8 * j) 8 :=
  SailData.Mem.store64Mem_byte m base v hfit j hj

private theorem mask1_eq_of_even (x : Addr) (hx : x.toNat % 2 = 0) : x &&& ~~~(1 : Addr) = x := by
  have h0 : x[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hx]
  apply BitVec.eq_of_getElem_eq; intro i hi
  by_cases hne : i = 0
  · subst hne; simp [BitVec.getElem_and, h0]
  · have hnot : (18446744073709551614#64)[i] = true := by revert hi hne; revert i; decide
    simp [BitVec.getElem_and, hnot]

private theorem lp64d_preserved_ne2 (r : Nat) (hr : r ∈ lp64dPreservedRegs) (hne2 : r ≠ 2) :
    BitVec.ofNat 5 r ≠ 2#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne2
  all_goals decide

private theorem gmb_cpuStep_auipc (s : CPU) (hi : BitVec 20) :
    Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s (inst_auipc hi) =
      cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) := by
  simp only [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep,
    Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep]
  split <;> simp_all

/-! ## Callee Phase 1: `lantern_has_eth1_withdrawal_credential` (`c1`, 6 steps) -/

set_option maxHeartbeats 1500000 in
private theorem eval_c1_phase (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (c1Base retPc : Addr) (tmpOut : Nat)
    (hCR : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (_hC1Name : e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential")
    (hC1Win : RAMWindow c1Base 16) (hC1Align : c1Base.toNat % 4 = 0)
    (hC1Props : ∀ p, Within c1Base.toNat 16 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hMemInitC1 : ∀ i < 16, e.cpu.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec)
    (hTmpSub : ∀ p, Within tmpOut 8 p → stack e p)
    (hTmpAlign : tmpOut % 8 = 0) (hTmpFit : Fits tmpOut 8)
    (hTmpApartVal : Apart tmpOut 8 a.validator 128)
    (_hStackBound : e.bound = 128)
    (mIn : SailMachine) (sIn : CPU)
    (hBIn : ScalarBoard mIn) (hAIn : StateAgrees e.canRead mIn sIn)
    (hPcIn : sIn.pc = c1Base)
    (hRaIn : sIn.reg 1#5 = retPc) (hRaMod : retPc.toNat % 2 = 0)
    (hSpSub : (e.cpu.reg 2#5 - sIn.reg 2#5).toNat ≤ 128)
    (hSpRAM : 0x80000000 ≤ (sIn.reg 2#5).toNat ∧ (sIn.reg 2#5).toNat ≤ 0x100000000)
    (hSpAlign : (sIn.reg 2#5).toNat % 16 = 0)
    (hA0In : sIn.reg 10#5 = addr a.validator) (hA1In : sIn.reg 11#5 = addr tmpOut)
    (hNonStk : ∀ p, ¬stack e p → sIn.mem p = m p) :
    ∃ (fSail : SailMachine) (fCpu : CPU) (evs : List Event),
      (∀ d mEnd sEnd evsRest,
        SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
        SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest)) ∧
      (∀ d mEnd sEnd evsRest,
        Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
        Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest)) ∧
      ScalarBoard fSail ∧ StateAgrees e.canRead fSail fCpu ∧
      evs.length = 6 ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
      fCpu.pc = retPc ∧
      fCpu.reg 2#5 = sIn.reg 2#5 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r)) ∧
      HoldsU64 fCpu.mem tmpOut (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1 else 0) ∧
      (∀ p, ¬Within tmpOut 8 p → fCpu.mem p = sIn.mem p) ∧
      (∀ p, ¬stack e p → fCpu.mem p = m p) ∧
      dataBytes e false evs =
        (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] := by
  have hC1ImgRead : ∀ p, Within c1Base.toNat 16 p → e.canRead p 1 = true :=
    fun p hp => (hC1Props p hp).1
  have hC1Base2 : c1Base.toNat % 2 = 0 := by omega
  have hValFit : Fits a.validator 128 := hEnt.2.2.1
  have hC1Sz : C1Bytes.size = 16 := rfl
  have hMemC1 : ∀ i < C1Bytes.size, sIn.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec := by
    intro i hi
    have hi16 : i < 16 := by rw [hC1Sz] at hi; exact hi
    have hcw : Within c1Base.toNat 16 (c1Base + BitVec.ofNat 64 i) := by
      unfold Within
      have hnw := hC1Win.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hNonStk _ (hC1Props _ hcw).2.1]
    exact (hadmBase.memory _).symm.trans (hMemInitC1 i hi16)
  have ha48eq : addr a.validator + (0x030#12 : BitVec 12).signExtend 64 = addr (a.validator + 48) := by
    rw [show (0x030#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 48 from rfl]
    exact SailData.Mem.addr_add_nat a.validator 48 (by unfold Fits at hValFit; omega)
  have hVal48NotStk : ¬stack e (addr (a.validator + 48)) := fun hst => by
    apply (hadmBase.stackApart _ hst).2.1
    refine Or.inl ?_
    change Within a.validator 128 (addr (a.validator + 48))
    unfold Within; have hf := hValFit; unfold Fits at hf
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hVal48Read : e.canRead (sIn.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) 1 = true := by
    rw [hA0In, ha48eq]
    exact hadmBase.readPerm _ (by
      left; unfold Within; have hf := hValFit; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hVal48Win : RAMWindow (sIn.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) 1 :=
    hCR _ hVal48Read
  -- Step 0: +0 lbu a2, 48(a0)
  have hw32_0 : readValue sIn.mem sIn.pc 4 = 0x03054603#32 := by
    rw [show sIn.pc = c1Base + BitVec.ofNat 64 0 by simpa using hPcIn]
    rw [read32_raw sIn c1Base C1Bytes 0 (by decide) hMemC1]; simp [C1Bytes]; decide
  have hnrvc_0 : isRVC (readValue sIn.mem sIn.pc 2) = false := by
    rw [show sIn.pc = c1Base + BitVec.ofNat 64 0 by simpa using hPcIn]
    rw [read16_raw sIn c1Base C1Bytes 0 (by decide) hMemC1]; simp [C1Bytes]; decide
  have hc0 : cpuStep sIn e1Inst0 = cpuPut (cpuAdvance sIn 4) 12#5 ((sIn.mem (sIn.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64)).zeroExtend 64) := rfl
  obtain ⟨m1, hs0, hB1, hA1⟩ :=
    step_load8u_gen mIn sIn c1Base 16 0 (by decide) (by decide) 0x03054603#32 e1Inst0 0x030#12 10#5 12#5
      (e1Dec0 mIn hBIn) hw32_0 hnrvc_0 rfl hc0 hBIn hAIn hC1Win hC1Base2 hC1ImgRead (by simpa using hPcIn) hVal48Win hVal48Read
  obtain ⟨s1, hs_our0⟩ : ∃ s1, s1 = cpuStep sIn e1Inst0 := ⟨_, rfl⟩
  have hA1' : StateAgrees e.canRead m1 s1 := by rwa [← hs_our0] at hA1
  have hs1_def : s1 = cpuPut (cpuAdvance sIn 4) 12#5 ((sIn.mem (sIn.reg 10#5 + 48#64)).zeroExtend 64) := by rw [hs_our0]; rfl
  have hPc1 : s1.pc = c1Base + BitVec.ofNat 64 4 := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPcIn]
  have hSp1 : s1.reg 2#5 = sIn.reg 2#5 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hRa1 : s1.reg 1#5 = retPc := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRaIn
  have hA1_1 : s1.reg 11#5 = addr tmpOut := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1In
  have hMem1_eq : s1.mem = sIn.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  -- Step 1: +4 c.addi a2, -1
  have hWin4_1 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → RAMWindow s1.pc 4 := fun _ => by
    simpa only [← hPc1] using hC1Win.offset (k := 4) (size := 4) (by decide)
  have hSpan2_1 : canReadSpan e.canRead s1.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hC1ImgRead
    rw [hPc1, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hnw := hC1Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have hSpan4_1 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan e.canRead s1.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hC1ImgRead
    rw [hPc1, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hnw := hC1Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have hw16_1 : readValue s1.mem s1.pc 2 = 0x167d#16 := by
    rw [hPc1, read16_raw s1 c1Base C1Bytes 4 (by decide) (by simpa [hMem1_eq] using hMemC1)]; simp [C1Bytes]; decide
  let exp1 : instruction := .Make_instruction_I (.ITYPE ((0x3f#6 : BitVec 6).signExtend 12, .Regidx 12#5, .Regidx 12#5, .ADDI))
  have hexec1 : (executeSupported exp1).run (setNextPC m1 (cpuAdvance s1 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m1 (cpuAdvance s1 2).pc) 12#5 (s1.reg 12#5 + 0xffffffffffffffff#64)) := by
    simpa [exp1, show ((0x3f#6 : BitVec 6).signExtend 12).signExtend 64 = (0xffffffffffffffff#64 : Addr) from rfl] using
      exec_ITYPE (setNextPC m1 (cpuAdvance s1 2).pc) s1 (hA1'.regs.next _) ((0x3f#6 : BitVec 6).signExtend 12) 12#5 12#5 .ADDI
  have hc1_step : cpuStep s1 e1Inst1 = cpuPut (cpuAdvance s1 2) 12#5 (s1.reg 12#5 + 0xffffffffffffffff#64) := rfl
  obtain ⟨m2, hs1, hB2, hA2⟩ :=
    step_c_gpr_expanded m1 s1 c1Base 16 4 (by decide) (by decide) 0x167d#16 e1Inst1 exp1 12#5
      (s1.reg 12#5 + 0xffffffffffffffff#64) (e1Dec1 m1 hB1) hw16_1 (by decide) rfl hexec1 hc1_step
      hB1 hA1' hC1Win hC1Base2 hSpan2_1 hWin4_1 hSpan4_1 hPc1
  obtain ⟨s2, hs_our1⟩ : ∃ s2, s2 = cpuStep s1 e1Inst1 := ⟨_, rfl⟩
  have hA2' : StateAgrees e.canRead m2 s2 := by rwa [← hs_our1] at hA2
  have hs2_def : s2 = cpuPut (cpuAdvance s1 2) 12#5 (s1.reg 12#5 + 0xffffffffffffffff#64) := by rw [hs_our1]; rfl
  have hPc2 : s2.pc = c1Base + BitVec.ofNat 64 6 := by
    rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hPc1, BitVec.add_assoc]; rfl
  have hSp2 : s2.reg 2#5 = sIn.reg 2#5 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp1
  have hRa2 : s2.reg 1#5 = retPc := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRa1
  have hA1_2 : s2.reg 11#5 = addr tmpOut := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_1
  have hMem2_eq : s2.mem = sIn.mem := by rw [hs2_def, cpuPut_mem, cpuAdvance_mem, hMem1_eq]
  -- Step 2: +6 sltiu a2, a2, 1
  have hw32_2 : readValue s2.mem s2.pc 4 = 0x00163613#32 := by
    rw [hPc2, read32_raw s2 c1Base C1Bytes 6 (by decide) (by simpa [hMem2_eq] using hMemC1)]; simp [C1Bytes]; decide
  have hnrvc_2 : isRVC (readValue s2.mem s2.pc 2) = false := by
    rw [hPc2, read16_raw s2 c1Base C1Bytes 6 (by decide) (by simpa [hMem2_eq] using hMemC1)]; simp [C1Bytes]; decide
  have hexec2 : (executeSupported e1Inst2).run (setNextPC m2 (cpuAdvance s2 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m2 (cpuAdvance s2 4).pc) 12#5 (if (s2.reg 12#5).toNat < 1 then 1#64 else 0#64)) := by
    simpa [e1Inst2, show ((1#12 : BitVec 12).signExtend 64).toNat = 1 from rfl] using
      exec_ITYPE (setNextPC m2 (cpuAdvance s2 4).pc) s2 (hA2'.regs.next _) 1#12 12#5 12#5 .SLTIU
  have hc2_step : cpuStep s2 e1Inst2 =
      cpuPut (cpuAdvance s2 4) 12#5 (if (s2.reg 12#5).toNat < 1 then 1#64 else 0#64) := rfl
  obtain ⟨m3, hs2, hB3, hA3⟩ :=
    step_base_gpr m2 s2 c1Base 16 6 (by decide) (by decide) 0x00163613#32 e1Inst2 12#5
      (if (s2.reg 12#5).toNat < 1 then 1#64 else 0#64) (e1Dec2 m2 hB2) hw32_2 hnrvc_2 hexec2 hc2_step
      hB2 hA2' hC1Win hC1Base2 hC1ImgRead hPc2
  obtain ⟨s3, hs_our2⟩ : ∃ s3, s3 = cpuStep s2 e1Inst2 := ⟨_, rfl⟩
  have hA3' : StateAgrees e.canRead m3 s3 := by rwa [← hs_our2] at hA3
  have hs3_def : s3 = cpuPut (cpuAdvance s2 4) 12#5 (if (s2.reg 12#5).toNat < 1 then 1#64 else 0#64) := by rw [hs_our2]; rfl
  have hPc3 : s3.pc = c1Base + BitVec.ofNat 64 10 := by
    rw [hs3_def, cpuPut_pc, cpuAdvance_pc, hPc2, BitVec.add_assoc]; rfl
  have hSp3 : s3.reg 2#5 = sIn.reg 2#5 := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp2
  have hRa3 : s3.reg 1#5 = retPc := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRa2
  have hA1_3 : s3.reg 11#5 = addr tmpOut := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_2
  have hMem3_eq : s3.mem = sIn.mem := by rw [hs3_def, cpuPut_mem, cpuAdvance_mem, hMem2_eq]
  -- Step 3: +10 c.sd a2, 0(a1)
  have hWin4_3 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → RAMWindow s3.pc 4 := fun h => by
    have hm4 := mod4_of_aligned4 s3.pc h; have hnw := hC1Win.noWrap
    rw [hPc3, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hSpan2_3 : canReadSpan e.canRead s3.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hC1ImgRead
    rw [hPc3, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC1Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 10 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have hSpan4_3 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan e.canRead s3.pc 4 = true := fun h => by
    have hm4 := mod4_of_aligned4 s3.pc h; have hnw := hC1Win.noWrap
    rw [hPc3, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hw16_3 : readValue s3.mem s3.pc 2 = 0xe190#16 := by
    rw [hPc3, read16_raw s3 c1Base C1Bytes 10 (by decide) (by simpa [hMem3_eq] using hMemC1)]; simp [C1Bytes]; decide
  have hTmpWin : RAMWindow (s3.reg 11#5) 8 := by
    rw [hA1_3]
    exact ramWindow_of_canRead8 e.canRead hCR hTmpFit (fun j hj => (hadmBase.stackPerm _ (hTmpSub _ (by
      unfold Within; have htf : tmpOut + 8 ≤ 2 ^ 64 := hTmpFit
      rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : tmpOut < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : tmpOut + j < 2 ^ 64)]; omega))).1)
  have hTmpAlign3 : (s3.reg 11#5).toNat % 8 = 0 := by
    rw [hA1_3]; have htf : tmpOut + 8 ≤ 2 ^ 64 := hTmpFit
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tmpOut < 2 ^ 64)]; exact hTmpAlign
  have hc3_step : cpuStep s3 e1Inst3 =
      { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 11#5) (s3.reg 12#5) } := rfl
  obtain ⟨m4, hs3, hB4, hA4⟩ :=
    step_c_sd_gen m3 s3 c1Base 16 10 (by decide) (by decide) 0xe190#16 e1Inst3 12#5
      (e1Dec3 m3 hB3) hw16_3 (by decide) rfl hc3_step hB3 hA3' hC1Win hC1Base2 hSpan2_3 hWin4_3 hSpan4_3 hPc3 hTmpWin hTmpAlign3
  obtain ⟨s4, hs_our3⟩ : ∃ s4, s4 = cpuStep s3 e1Inst3 := ⟨_, rfl⟩
  have hA4' : StateAgrees e.canRead m4 s4 := by rwa [← hs_our3] at hA4
  have hs4_def : s4 = { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 11#5) (s3.reg 12#5) } := by rw [hs_our3]; rfl
  have hPc4 : s4.pc = c1Base + BitVec.ofNat 64 12 := by
    rw [hs4_def]; dsimp only; rw [cpuAdvance_pc, hPc3, BitVec.add_assoc]; rfl
  have hSp4 : s4.reg 2#5 = sIn.reg 2#5 := by
    rw [hs4_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp3
  have hRa4 : s4.reg 1#5 = retPc := by
    rw [hs4_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hRa3
  have hMem4_outside : ∀ p, ¬Within tmpOut 8 p → s4.mem p = sIn.mem p := by
    intro p hnw; rw [hs4_def]; dsimp only
    rw [hA1_3, store64Mem_outside s3.mem tmpOut (s3.reg 12#5) hTmpFit p hnw, hMem3_eq]
  have hMem4_c1 : ∀ i < C1Bytes.size, s4.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec := by
    intro i hi
    have hi16 : i < 16 := by rw [hC1Sz] at hi; exact hi
    have hcw : Within c1Base.toNat 16 (c1Base + BitVec.ofNat 64 i) := by
      unfold Within; have hnw := hC1Win.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hMem4_outside _ (fun hw => (hC1Props _ hcw).2.1 (hTmpSub _ hw))]
    exact hMemC1 i hi
  -- Step 4: +12 c.li a0, 0
  have hWin4_4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → RAMWindow s4.pc 4 := fun _ => by
    simpa only [← hPc4] using hC1Win.offset (k := 12) (size := 4) (by decide)
  have hSpan2_4 : canReadSpan e.canRead s4.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hC1ImgRead
    rw [hPc4, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC1Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 12 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have hSpan4_4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → canReadSpan e.canRead s4.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hC1ImgRead
    rw [hPc4, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC1Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 12 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have hw16_4 : readValue s4.mem s4.pc 2 = 0x4501#16 := by
    rw [hPc4, read16_raw s4 c1Base C1Bytes 12 (by decide) hMem4_c1]; simp [C1Bytes]; decide
  let exp4 : instruction := .Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hexec4 : (executeSupported exp4).run (setNextPC m4 (cpuAdvance s4 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m4 (cpuAdvance s4 2).pc) 10#5 0#64) := by
    have hz : s4.reg 0#5 = 0#64 := by simp [CPU.reg]
    simpa [exp4, show zreg = .Regidx 0#5 from rfl, hz] using
      exec_ITYPE (setNextPC m4 (cpuAdvance s4 2).pc) s4 (hA4'.regs.next _) 0#12 0#5 10#5 .ADDI
  obtain ⟨m5, hs4, hB5, hA5⟩ :=
    step_c_gpr_expanded m4 s4 c1Base 16 12 (by decide) (by decide) 0x4501#16 inst_li_a0_0 exp4 10#5 0#64
      (dec_li_a0_0 m4 hB4) hw16_4 (by decide) rfl hexec4 (cpuStep_li_a0_0 s4)
      hB4 hA4' hC1Win hC1Base2 hSpan2_4 hWin4_4 hSpan4_4 hPc4
  obtain ⟨s5, hs_our4⟩ : ∃ s5, s5 = cpuStep s4 inst_li_a0_0 := ⟨_, rfl⟩
  have hA5' : StateAgrees e.canRead m5 s5 := by rwa [← hs_our4] at hA5
  have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 10#5 0#64 := by rw [hs_our4]; exact cpuStep_li_a0_0 s4
  have hPc5 : s5.pc = c1Base + BitVec.ofNat 64 14 := by
    rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hPc4, BitVec.add_assoc]; rfl
  have hSp5 : s5.reg 2#5 = sIn.reg 2#5 := by
    rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp4
  have hRa5 : s5.reg 1#5 = retPc := by
    rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRa4
  have hA0_5 : s5.reg 10#5 = 0#64 := by rw [hs5_def, cpuPut_reg]; simp
  have hMem5_eq : s5.mem = s4.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem]
  have hMem5_c1 : ∀ i < C1Bytes.size, s5.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec := by
    intro i hi; rw [hMem5_eq]; exact hMem4_c1 i hi
  -- Step 5: +14 c.jr ra
  have hWin4_5 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → RAMWindow s5.pc 4 := fun h => by
    have hm4 := mod4_of_aligned4 s5.pc h; have hnw := hC1Win.noWrap
    rw [hPc5, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 14 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hSpan2_5 : canReadSpan e.canRead s5.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hC1ImgRead
    rw [hPc5, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC1Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 14 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have hSpan4_5 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → canReadSpan e.canRead s5.pc 4 = true := fun h => by
    have hm4 := mod4_of_aligned4 s5.pc h; have hnw := hC1Win.noWrap
    rw [hPc5, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 14 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hw16_5 : readValue s5.mem s5.pc 2 = 0x8082#16 := by
    rw [hPc5, read16_raw s5 c1Base C1Bytes 14 (by decide) hMem5_c1]; simp [C1Bytes]; decide
  have hRa5Mod : (s5.reg 1#5).toNat % 2 = 0 := by rw [hRa5]; exact hRaMod
  obtain ⟨fSail, hs5, hBF, hAF⟩ :=
    step_c_jr_ra_gen m5 s5 c1Base 16 14 (by decide) (by decide) hw16_5
      hB5 hA5' hC1Win hC1Base2 hSpan2_5 hWin4_5 hSpan4_5 hPc5 hRa5Mod
  obtain ⟨fCpu, hs_our5⟩ : ∃ fCpu, fCpu = cpuStep s5 inst_jr_ra := ⟨_, rfl⟩
  have hAF' : StateAgrees e.canRead fSail fCpu := by rwa [← hs_our5] at hAF
  have hf_def : fCpu = { s5 with pc := s5.reg 1#5 } := by rw [hs_our5]; exact cpuStep_jr_ra s5
  -- Compose with `lantern_has_eth1_withdrawal_credential.equal`
  let a1 : HasEth1WithdrawalCredential.Args := ⟨a.validator, tmpOut⟩
  let e1 : Env :=
    { sail := mIn
      cpu := sIn
      base := c1Base
      textBytes := 16
      entryOffset := 0
      bound := 0
      calleeName := e.calleeName
      view := StateAgrees e.canRead mIn sIn
      board := ScalarBoard mIn
      placed := RAMWindow c1Base 16 ∧ c1Base.toNat % 4 = 0 ∧
        ∀ i < C1Bytes.size, sIn.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec
      imageRead := ∀ p, Within c1Base.toNat 16 p → e.canRead p 1 = true
      canRead := e.canRead
      canWrite := e.canWrite
      execRun := Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.SailWalk e.canRead }
  have hfix1 : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.fixEnv e1 :=
    ⟨⟨none, .mainnet, some .capella, 0⟩,
      by simp [Lantern.Models.RISCV64.lantern_has_eth1_withdrawal_credential.variants],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCR, rfl⟩
  have hadm1 : Lantern.RISCV64.lantern_has_eth1_withdrawal_credential.machine.admissible e1 sIn.mem a1 := by
    refine ⟨hfix1, ?_⟩
    refine ⟨hBIn, hAIn, ⟨hC1Win, hC1Align, hMemC1⟩, hC1ImgRead, fun _ => rfl, by simp [e1, hPcIn],
      by simp [HasEth1WithdrawalCredential.argsList], ?_, ?_, hSpAlign, rfl, hSpRAM,
      by rw [show e1.cpu.reg 1 = sIn.reg 1#5 from rfl, hRaIn]; exact hRaMod,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp [HasEth1WithdrawalCredential.argsList] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact hA0In
      · exact hA1In
    · intro x hx
      simp [HasEth1WithdrawalCredential.argsList, a1] at hx
      rcases hx with rfl | rfl
      · exact hadmBase.argFit a.validator (by simp [argsList])
      · unfold Fits at hTmpFit; omega
    · intro p hst; simp [e1, stack] at hst; omega
    · intro p hw hi; exact (hC1Props p hi).2.1 (hTmpSub p hw)
    · intro p hst; simp [e1, stack] at hst; omega
    · intro p hr; exact hadmBase.readPerm p (Or.inl hr)
    · intro p hw; exact hadmBase.stackPerm p (hTmpSub p hw)
  have hEnt1 : HasEth1WithdrawalCredential.spec.entry sIn.mem a1 :=
    ⟨hEnt.2.1, hValFit, hTmpAlign, hTmpFit, hTmpApartVal⟩
  obtain ⟨⟨⟨_f1Sail', _f1Cpu'⟩, _r1, _hExec1⟩, hUnique1⟩ :=
    Lantern.RISCV64.lantern_has_eth1_withdrawal_credential.equal e1 sIn.mem a1 hEnt1 hadm1
  have hf_cal_eq : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep s5 inst_jr_ra = fCpu := by
    rw [hf_def]
    change { s5 with pc := s5.reg 1#5 &&& ~~~(1 : Addr) } = { s5 with pc := s5.reg 1#5 }
    rw [mask1_eq_of_even _ hRa5Mod]
  have hAF_e1 : StateAgrees e.canRead fSail
      (Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep s5 inst_jr_ra) := by
    rwa [hf_cal_eq]
  have h_e1_0 : s1 = Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep sIn e1Inst0 := by rw [hs_our0]; rfl
  have h_e1_1 : s2 = Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep s1 e1Inst1 := by rw [hs_our1]; rfl
  have h_e1_2 : s3 = Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep s2 e1Inst2 := by rw [hs_our2]; rfl
  have h_e1_3 : s4 = Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep s3 e1Inst3 := by rw [hs_our3]; rfl
  have h_e1_4 : s5 = Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep s4 inst_li_a0_0 := by rw [hs_our4]; rfl
  let evs1_cal : List Event :=
    [⟨sIn.pc, sIn.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt sIn e1Inst0, none⟩,
     ⟨s1.pc, s1.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt s1 e1Inst1, none⟩,
     ⟨s2.pc, s2.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt s2 e1Inst2, none⟩,
     ⟨s3.pc, s3.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt s3 e1Inst3, none⟩,
     ⟨s4.pc, s4.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt s4 inst_li_a0_0, none⟩,
     ⟨s5.pc, s5.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt s5 inst_jr_ra, none⟩]
  have hwC1 : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.SailWalk e.canRead mIn sIn
      fSail (Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep s5 inst_jr_ra) evs1_cal :=
    .step (fun h => by cases h) hs0 h_e1_0 hA1'
      (.step (fun h => by cases h) hs1 h_e1_1 hA2'
        (.step (fun h => by cases h) hs2 h_e1_2 hA3'
          (.step (fun h => by cases h) hs3 h_e1_3 hA4'
            (.step (fun h => by cases h) hs4 h_e1_4 hA5'
              (.last rfl hs5 rfl hAF_e1)))))
  obtain ⟨hMatch1, _⟩ := hUnique1 ⟨fSail, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep s5 inst_jr_ra⟩
    (project e1 (Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep s5 inst_jr_ra) evs1_cal)
    ⟨evs1_cal, hwC1, rfl⟩
  let evs : List Event :=
    [mkEvent sIn e1Inst0, mkEvent s1 e1Inst1, mkEvent s2 e1Inst2,
     mkEvent s3 e1Inst3, mkEvent s4 inst_li_a0_0, mkEvent s5 inst_jr_ra]
  have hWalkC1 : ∀ d mEnd sEnd evsRest,
      SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
      SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest) := by
    intro d mEnd sEnd evsRest hrest
    exact .step rfl rfl hs0 hs_our0 hA1'
      (.step rfl rfl hs1 hs_our1 hA2'
        (.step rfl rfl hs2 hs_our2 hA3'
          (.step rfl rfl hs3 hs_our3 hA4'
            (.step rfl rfl hs4 hs_our4 hA5'
              (.ret rfl hs5 hs_our5 hAF' hrest)))))
  have hs_ex0 : s1 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep sIn e1Inst0 := by rw [hs_our0]; rfl
  have hs_ex1 : s2 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s1 e1Inst1 := by rw [hs_our1]; rfl
  have hs_ex2 : s3 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s2 e1Inst2 := by rw [hs_our2]; rfl
  have hs_ex3 : s4 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s3 e1Inst3 := by rw [hs_our3]; rfl
  have hs_ex4 : s5 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s4 inst_li_a0_0 := by rw [hs_our4]; rfl
  have hs_ex5 : fCpu = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s5 inst_jr_ra := by
    rw [hf_def]; rfl
  have hWalkC1_exec : ∀ d mEnd sEnd evsRest,
      Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
      Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest) := by
    intro d mEnd sEnd evsRest hrest
    exact .step rfl rfl hs0 hs_ex0 hA1'
      (.step rfl rfl hs1 hs_ex1 hA2'
        (.step rfl rfl hs2 hs_ex2 hA3'
          (.step rfl rfl hs3 hs_ex3 hA4'
            (.step rfl rfl hs4 hs_ex4 hA5'
              (.ret rfl hs5 hs_ex5 hAF' hrest)))))
  have hBoolEq : HasEth1WithdrawalCredential.hasEth1Bool sIn.mem a1 =
      HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ := by
    rw [HasEth1WithdrawalCredential.hasEth1Bool_eq, HasEth1WithdrawalCredential.hasEth1Bool_eq]
    rw [hNonStk _ hVal48NotStk]
  have hOut : HoldsU64 fCpu.mem tmpOut (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1 else 0) := by
    have hu := hMatch1.result.2
    dsimp only [HasEth1WithdrawalCredential.spec, HasEth1WithdrawalCredential.result, project] at hu
    rw [hf_cal_eq, hBoolEq] at hu
    exact hu
  have hUnch : ∀ p, ¬Within tmpOut 8 p → fCpu.mem p = sIn.mem p := by
    intro p hnw; rw [hf_def, cpu_with_pc_mem, hMem5_eq]; exact hMem4_outside p hnw
  have hNonStkF : ∀ p, ¬stack e p → fCpu.mem p = m p := by
    intro p hns
    rw [hUnch p (fun hw => hns (hTmpSub p hw))]
    exact hNonStk p hns
  have hPcF : fCpu.pc = retPc := by rw [hf_def]; dsimp only; exact hRa5
  have hSpF : fCpu.reg 2#5 = sIn.reg 2#5 := by rw [hf_def, cpu_with_pc_reg]; exact hSp5
  have hA0F : fCpu.reg 10#5 = 0#64 := by rw [hf_def, cpu_with_pc_reg]; exact hA0_5
  have hPresF : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r) := by
    intro r hr
    by_cases hne2 : r = 2
    · subst hne2; exact hSpF
    · obtain ⟨hn0, _, _, _, _, hn10, _, hn12, _⟩ := lp64d_preserved_ne r hr hne2
      rw [hf_def, cpu_with_pc_reg]
      rw [hs5_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg,
        hs4_def, cpu_with_mem_reg, cpuAdvance_reg,
        hs3_def, cpuPut_reg_ne _ hn0 hn12, cpuAdvance_reg,
        hs2_def, cpuPut_reg_ne _ hn0 hn12, cpuAdvance_reg,
        hs1_def, cpuPut_reg_ne _ hn0 hn12, cpuAdvance_reg]
  have hStkLe : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hSpSub
    · simpa [mkEvent, hSp1] using hSpSub
    · simpa [mkEvent, hSp2] using hSpSub
    · simpa [mkEvent, hSp3] using hSpSub
    · simpa [mkEvent, hSp4] using hSpSub
    · simpa [mkEvent, hSp5] using hSpSub
  have hda0 : dataAccessesAt sIn e1Inst0 = [{ write := false, address := sIn.reg 10#5 + 48#64, bytes := 1 }] := rfl
  have hda1 : dataAccessesAt s1 e1Inst1 = [] := rfl
  have hda2 : dataAccessesAt s2 e1Inst2 = [] := rfl
  have hda3 : dataAccessesAt s3 e1Inst3 = [{ write := true, address := s3.reg 11#5, bytes := 8 }] := rfl
  have hda4 : dataAccessesAt s4 inst_li_a0_0 = [] := rfl
  have hda5 : dataAccessesAt s5 inst_jr_ra = [] := rfl
  have hReads : dataBytes e false evs =
      (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) := by
    have h48eq : sIn.reg 10#5 + 48#64 = addr (a.validator + 48) := by
      rw [hA0In, show (48#64 : BitVec 64) = (0x030#12 : BitVec 12).signExtend 64 from rfl, ha48eq]
    dsimp only [evs, dataBytes, mkEvent]
    rw [hda0, hda1, hda2, hda3, hda4, hda5, h48eq]
    by_cases him : image e (addr (a.validator + 48)) <;>
      simp [DataAccess.addresses, him, hVal48NotStk]
  have hWrites : dataBytes e true evs = [] := by
    have hTmpFilt : ∀ k < 8, stack e (s3.reg 11#5 + BitVec.ofNat 64 k) := by
      intro k hk; apply hTmpSub; rw [hA1_3]
      exact SailData.Mem.addr_within_sub hTmpFit (off := 0) (by omega) hk
    have hwAll : ((List.range 8).map (fun k => s3.reg 11#5 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]; intro p hp
      simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩; simp [hTmpFilt k hk]
    dsimp only [evs, dataBytes, mkEvent]
    rw [hda0, hda1, hda2, hda3, hda4, hda5]
    simp [DataAccess.addresses, hwAll]
  have hCalls : calls e evs = [] := by
    dsimp only [evs, calls, mkEvent, targetAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
    rfl
  exact ⟨fSail, fCpu, evs, hWalkC1, hWalkC1_exec, hBF, hAF', rfl, hStkLe, hPcF, hSpF, hA0F, hPresF,
    hOut, hUnch, hNonStkF, hReads, hWrites, hCalls⟩

/-! ## Callee Phase 2: `lantern_has_compounding_withdrawal_credential` (`c2` + `c3`, 14 steps) -/

set_option maxHeartbeats 1500000 in
private theorem eval_c2_phase (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (c2Base c3Base retPc : Addr) (hiC3 : BitVec 20) (loC3 : BitVec 12) (tmpOut : Nat)
    (hCR : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (_hC2Name : e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential")
    (hC3Name : e.calleeName c3Base = "lantern_is_compounding_withdrawal_credential")
    (hReloc3 : (c2Base + 8#64 + (hiC3.signExtend 64 <<< 12)) + loC3.signExtend 64 = c3Base)
    (hC2Win : RAMWindow c2Base 24) (hC2Align : c2Base.toNat % 4 = 0)
    (hC2Pad22 : e.canRead (c2Base + 22#64) 1 = true)
    (hC2Pad23 : e.canRead (c2Base + 23#64) 1 = true)
    (hC2Props : ∀ p, Within c2Base.toNat 22 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hC2Disj3 : ∀ p, Within c2Base.toNat 24 p → ¬Within c3Base.toNat 16 p)
    (hMemInitC2 : ∀ i < 22, e.cpu.mem (c2Base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hiC3 loC3 i)
    (hC3Win : RAMWindow c3Base 16) (hC3Align : c3Base.toNat % 4 = 0)
    (hC3Props : ∀ p, Within c3Base.toNat 16 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hMemInitC3 : ∀ i < 16, e.cpu.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)
    (hTmpSub : ∀ p, Within tmpOut 8 p → stack e p)
    (hTmpAlign : tmpOut % 8 = 0) (hTmpFit : Fits tmpOut 8)
    (hTmpApartVal : Apart tmpOut 8 a.validator 128)
    (_hStackBound : e.bound = 128)
    (mIn : SailMachine) (sIn : CPU)
    (hBIn : ScalarBoard mIn) (hAIn : StateAgrees e.canRead mIn sIn)
    (hPcIn : sIn.pc = c2Base)
    (hRaIn : sIn.reg 1#5 = retPc) (hRaMod : retPc.toNat % 2 = 0)
    (hSpSub : (e.cpu.reg 2#5).toNat - (sIn.reg 2#5).toNat ≤ 112)
    (hSpLe : (sIn.reg 2#5).toNat ≤ (e.cpu.reg 2#5).toNat)
    (hSpFrame : ∀ p, Within (sIn.reg 2#5 - 16#64).toNat 16 p → stack e p)
    (hTmpNotInFrame : ∀ p, Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 16#64).toNat 16 p)
    (hSpRAM : 0x80000000 + 16 ≤ (sIn.reg 2#5).toNat ∧ (sIn.reg 2#5).toNat ≤ 0x100000000)
    (hSpAlign : (sIn.reg 2#5).toNat % 16 = 0)
    (hA0In : sIn.reg 10#5 = addr a.validator) (hA1In : sIn.reg 11#5 = addr tmpOut)
    (hNonStk : ∀ p, ¬stack e p → sIn.mem p = m p) :
    ∃ (fSail : SailMachine) (fCpu : CPU) (evs : List Event),
      (∀ d mEnd sEnd evsRest,
        SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
        SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest)) ∧
      (∀ d mEnd sEnd evsRest,
        Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
        Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest)) ∧
      (∀ d mEnd sEnd evsRest,
        Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
        Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest)) ∧
      ScalarBoard fSail ∧ StateAgrees e.canRead fSail fCpu ∧
      evs.length = 14 ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
      (∃ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat = (e.cpu.reg 2#5 - (sIn.reg 2#5 - 16#64)).toNat) ∧
      fCpu.pc = retPc ∧
      fCpu.reg 2#5 = sIn.reg 2#5 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r)) ∧
      HoldsU64 fCpu.mem tmpOut (if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ then 1 else 0) ∧
      (∀ p, ¬Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 16#64).toNat 16 p → fCpu.mem p = sIn.mem p) ∧
      (∀ p, ¬stack e p → fCpu.mem p = m p) ∧
      dataBytes e false evs =
        (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ∧
      dataBytes e true evs = [] ∧
      calls e evs = [e.calleeName c3Base] := by
  have hC2ImgRead : ∀ p, Within c2Base.toNat 22 p → e.canRead p 1 = true := fun p hp => (hC2Props p hp).1
  have hC2Read24 : ∀ p, Within c2Base.toNat 24 p → e.canRead p 1 = true := fun p hp => by
    unfold Within at hp
    by_cases h22 : p.toNat < c2Base.toNat + 22
    · exact hC2ImgRead p ⟨hp.1, h22⟩
    · have hnw := hC2Win.noWrap
      rcases (by omega : p.toNat = c2Base.toNat + 22 ∨ p.toNat = c2Base.toNat + 23) with heq | heq
      · have hp22 : p = c2Base + 22#64 := BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 22 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)]; exact heq)
        rwa [hp22]
      · have hp23 : p = c2Base + 23#64 := BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 23 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)]; exact heq)
        rwa [hp23]
  have hC3ImgRead : ∀ p, Within c3Base.toNat 16 p → e.canRead p 1 = true := fun p hp => (hC3Props p hp).1
  have hC2Base2 : c2Base.toNat % 2 = 0 := by omega
  have hC3Base2 : c3Base.toNat % 2 = 0 := by omega
  have h16le : (16#64 : BitVec 64) ≤ sIn.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hSp16_nat : (sIn.reg 2#5 - 16#64).toNat = (sIn.reg 2#5).toNat - 16 := by
    rw [BitVec.toNat_sub_of_le h16le]; rfl
  have hSpSub' : (e.cpu.reg 2#5 - sIn.reg 2#5).toNat ≤ 128 := by
    have hle : sIn.reg 2#5 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr hSpLe
    rw [BitVec.toNat_sub_of_le hle]; omega
  have hSpSub128 : (e.cpu.reg 2#5 - (sIn.reg 2#5 - 16#64)).toNat ≤ 128 := by
    have hle : sIn.reg 2#5 - 16#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [hSp16_nat]; omega)
    rw [BitVec.toNat_sub_of_le hle, hSp16_nat]; omega
  have hC3Sz : C3Bytes.size = 16 := rfl
  have hMemC2_fn : ∀ {s : CPU}, (∀ p, ¬stack e p → s.mem p = m p) →
      ∀ i < 22, s.mem (c2Base + BitVec.ofNat 64 i) =
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hiC3 loC3 i := by
    intro s hns i hi
    have hcw : Within c2Base.toNat 22 (c2Base + BitVec.ofNat 64 i) := by
      unfold Within; have hnw := hC2Win.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hns _ (hC2Props _ hcw).2.1]
    exact (hadmBase.memory _).symm.trans (hMemInitC2 i hi)
  have hMemC3_fn : ∀ {s : CPU}, (∀ p, ¬stack e p → s.mem p = m p) →
      ∀ i < C3Bytes.size, s.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec := by
    intro s hns i hi
    have hi16 : i < 16 := by rw [hC3Sz] at hi; exact hi
    have hcw : Within c3Base.toNat 16 (c3Base + BitVec.ofNat 64 i) := by
      unfold Within; have hnw := hC3Win.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hns _ (hC3Props _ hcw).2.1]
    exact (hadmBase.memory _).symm.trans (hMemInitC3 i hi16)
  have hValFit : Fits a.validator 128 := hEnt.2.2.1
  have hVal48NotStk : ¬stack e (addr (a.validator + 48)) := fun hst => by
    apply (hadmBase.stackApart _ hst).2.1
    refine Or.inl ?_
    change Within a.validator 128 (addr (a.validator + 48))
    unfold Within; have hf := hValFit; unfold Fits at hf
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  -- Step 0: c2 +0 c.addi sp, -16 (0x1141)
  have hWin4_0 : is_aligned_vaddr (.Virtaddr sIn.pc) 4 = true → RAMWindow sIn.pc 4 := fun _ => by
    simpa only [← hPcIn, BitVec.add_zero] using hC2Win.offset (k := 0) (size := 4) (by decide)
  have hSpan2_0 : canReadSpan e.canRead sIn.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hC2ImgRead
    rw [hPcIn]; unfold Within; have hnw := hC2Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_0 : is_aligned_vaddr (.Virtaddr sIn.pc) 4 = true → canReadSpan e.canRead sIn.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hC2ImgRead
    rw [hPcIn]; unfold Within; have hnw := hC2Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_0 : readValue sIn.mem sIn.pc 2 = 0x1141#16 := by
    rw [show sIn.pc = c2Base + BitVec.ofNat 64 0 by simpa using hPcIn]
    rw [read16_c2 sIn c2Base hiC3 loC3 0 (by decide) (hMemC2_fn hNonStk)]
    simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  let exp0 : instruction := .Make_instruction_I (.ITYPE ((0x30#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexec0 : (executeSupported exp0).run (setNextPC mIn (cpuAdvance sIn 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC mIn (cpuAdvance sIn 2).pc) 2#5 (sIn.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64)) := by
    simpa [exp0, show ((0x30#6 : BitVec 6).signExtend 12).signExtend 64 = (0x30#6 : BitVec 6).signExtend 64 from rfl] using
      exec_ITYPE (setNextPC mIn (cpuAdvance sIn 2).pc) sIn (hAIn.regs.next _) ((0x30#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
  have hc0 : cpuStep sIn c2Inst0 = cpuPut (cpuAdvance sIn 2) 2#5 (sIn.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) := rfl
  obtain ⟨m1, hs0, hB1, hA1⟩ :=
    step_c_gpr_expanded mIn sIn c2Base 24 0 (by decide) (by decide) 0x1141#16 c2Inst0 exp0 2#5
      (sIn.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) (c2Dec0 mIn hBIn) hw16_0 (by decide) rfl hexec0 hc0
      hBIn hAIn hC2Win hC2Base2 hSpan2_0 hWin4_0 hSpan4_0 (by simpa using hPcIn)
  obtain ⟨s1, h_our0⟩ : ∃ s1, s1 = cpuStep sIn c2Inst0 := ⟨_, rfl⟩
  have hA1' : StateAgrees e.canRead m1 s1 := by rwa [← h_our0] at hA1
  have hs1_def : s1 = cpuPut (cpuAdvance sIn 2) 2#5 (sIn.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) := by rw [h_our0]; rfl
  have hPc1 : s1.pc = c2Base + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPcIn]
  have hSp1 : s1.reg 2#5 = sIn.reg 2#5 - 16#64 := by
    rw [hs1_def, cpuPut_reg, cpuAdvance_reg]
    simp only [show (2#5 = 0) = False from by decide, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show ((0x30#6 : BitVec 6).signExtend 64).toNat = 2 ^ 64 - 16 from rfl,
      BitVec.toNat_sub_of_le h16le, show (16#64 : BitVec 64).toNat = 16 from rfl]
    omega
  have hRa1 : s1.reg 1#5 = retPc := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRaIn
  have hA0_1 : s1.reg 10#5 = addr a.validator := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0In
  have hA1_1 : s1.reg 11#5 = addr tmpOut := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1In
  have hMem1_eq : s1.mem = sIn.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk1 : ∀ p, ¬stack e p → s1.mem p = m p := fun p hp => hMem1_eq ▸ hNonStk p hp
  -- Step 1: c2 +2 c.sdsp ra, 0(sp) (0xe006)
  have hWin4_1 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → RAMWindow s1.pc 4 := fun h => by
    have hm4 := mod4_of_aligned4 s1.pc h; have hnw := hC2Win.noWrap
    rw [hPc1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hSpan2_1 : canReadSpan e.canRead s1.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hC2ImgRead
    rw [hPc1, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC2Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_1 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan e.canRead s1.pc 4 = true := fun h => by
    have hm4 := mod4_of_aligned4 s1.pc h; have hnw := hC2Win.noWrap
    rw [hPc1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hw16_1 : readValue s1.mem s1.pc 2 = 0xe006#16 := by
    rw [hPc1, read16_c2 s1 c2Base hiC3 loC3 2 (by decide) (hMemC2_fn hNonStk1)]
    simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  have hSpWin1 : RAMWindow (s1.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp1]
    unfold RAMWindow; rw [hSp16_nat]; omega
  have hSpAlign1 : (s1.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp1, hSp16_nat]; omega
  have hc1_step : cpuStep s1 c2Inst1 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5) (s1.reg 1#5) } := rfl
  obtain ⟨m2, hs1, hB2, hA2⟩ :=
    step_c_sdsp_gen m1 s1 c2Base 24 2 (by decide) (by decide) 0xe006#16 c2Inst1 1#5 0#12
      (c2Dec1 m1 hB1) hw16_1 (by decide) rfl
      (by simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hc1_step)
      hB1 hA1' hC2Win hC2Base2 hSpan2_1 hWin4_1 hSpan4_1 hPc1 hSpWin1 hSpAlign1
  obtain ⟨s2, h_our1⟩ : ∃ s2, s2 = cpuStep s1 c2Inst1 := ⟨_, rfl⟩
  have hA2' : StateAgrees e.canRead m2 s2 := by rwa [← h_our1] at hA2
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5) (s1.reg 1#5) } := by rw [h_our1]; rfl
  have hPc2 : s2.pc = c2Base + BitVec.ofNat 64 4 := by
    rw [hs2_def]; dsimp only; rw [cpuAdvance_pc, hPc1, BitVec.add_assoc]; rfl
  have hSp2 : s2.reg 2#5 = sIn.reg 2#5 - 16#64 := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp1
  have hA0_2 : s2.reg 10#5 = addr a.validator := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_1
  have hA1_2 : s2.reg 11#5 = addr tmpOut := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA1_1
  have hMem2_ra : ∀ j < 8, s2.mem (sIn.reg 2#5 - 16#64 + BitVec.ofNat 64 j) = retPc.extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs2_def]; dsimp only
    have hfit : Fits (s1.reg 2#5).toNat 8 := by unfold Fits; rw [hSp1, hSp16_nat]; omega
    have haddr : sIn.reg 2#5 - 16#64 + BitVec.ofNat 64 j = addr ((s1.reg 2#5).toNat + j) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hSp1, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hsc : addr (s1.reg 2#5).toNat = s1.reg 2#5 :=
      BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have hst := store64Mem_byte s1.mem (s1.reg 2#5).toNat (s1.reg 1#5) hfit j hj
    rw [hsc] at hst; rw [haddr, hst, hRa1]
  have hMem2_outside : ∀ p, ¬Within (sIn.reg 2#5 - 16#64).toNat 16 p → s2.mem p = sIn.mem p := by
    intro p hnw; rw [hs2_def]; dsimp only
    have hfit : Fits (s1.reg 2#5).toNat 8 := by unfold Fits; rw [hSp1, hSp16_nat]; omega
    have hnw8 : ¬Within (s1.reg 2#5).toNat 8 p := by
      intro hw; apply hnw; unfold Within at hw ⊢; rw [hSp1, hSp16_nat] at hw; rw [hSp16_nat]; omega
    have hsc : addr (s1.reg 2#5).toNat = s1.reg 2#5 :=
      BitVec.eq_of_toNat_eq (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    rw [← hsc, store64Mem_outside s1.mem _ (s1.reg 1#5) hfit p hnw8, hMem1_eq]
  have hNonStk2 : ∀ p, ¬stack e p → s2.mem p = m p := fun p hns => by
    rw [hMem2_outside p (fun hw => hns (hSpFrame p hw)), hNonStk p hns]
  -- Step 2: c2 +4 addi a0, a0, 48 (0x03050513)
  have hw32_2 : readValue s2.mem s2.pc 4 = 0x03050513#32 := by
    rw [hPc2, read32_c2 s2 c2Base hiC3 loC3 4 (by decide) (hMemC2_fn hNonStk2)]
    simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  have hnrvc_2 : isRVC (readValue s2.mem s2.pc 2) = false := by
    rw [hPc2, read16_c2 s2 c2Base hiC3 loC3 4 (by decide) (hMemC2_fn hNonStk2)]
    simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  have hexec2 : (executeSupported c2Inst2).run (setNextPC m2 (cpuAdvance s2 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m2 (cpuAdvance s2 4).pc) 10#5 (s2.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64)) :=
    exec_ITYPE (setNextPC m2 (cpuAdvance s2 4).pc) s2 (hA2'.regs.next _) 0x030#12 10#5 10#5 .ADDI
  have hc2_step : cpuStep s2 c2Inst2 = cpuPut (cpuAdvance s2 4) 10#5 (s2.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) := rfl
  obtain ⟨m3, hs2, hB3, hA3⟩ :=
    step_base_gpr m2 s2 c2Base 24 4 (by decide) (by decide) 0x03050513#32 c2Inst2 10#5
      (s2.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) (c2Dec2 m2 hB2) hw32_2 hnrvc_2 hexec2 hc2_step
      hB2 hA2' hC2Win hC2Base2 hC2Read24 hPc2
  obtain ⟨s3, h_our2⟩ : ∃ s3, s3 = cpuStep s2 c2Inst2 := ⟨_, rfl⟩
  have hA3' : StateAgrees e.canRead m3 s3 := by rwa [← h_our2] at hA3
  have hs3_def : s3 = cpuPut (cpuAdvance s2 4) 10#5 (s2.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) := by rw [h_our2]; rfl
  have hPc3 : s3.pc = c2Base + BitVec.ofNat 64 8 := by
    rw [hs3_def, cpuPut_pc, cpuAdvance_pc, hPc2, BitVec.add_assoc]; rfl
  have hSp3 : s3.reg 2#5 = sIn.reg 2#5 - 16#64 := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp2
  have hA0_3 : s3.reg 10#5 = addr (a.validator + 48) := by
    rw [hs3_def, cpuPut_reg, cpuAdvance_reg]
    simp only [show (10#5 = 0) = False from by decide, ↓reduceIte, hA0_2,
      show (0x030#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 48 from rfl]
    exact SailData.Mem.addr_add_nat a.validator 48 (by unfold Fits at hValFit; omega)
  have hA1_3 : s3.reg 11#5 = addr tmpOut := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_2
  have hMem3_eq : s3.mem = s2.mem := by rw [hs3_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk3 : ∀ p, ¬stack e p → s3.mem p = m p := fun p hp => hMem3_eq ▸ hNonStk2 p hp
  -- Step 3: c2 +8 auipc ra, hiC3
  have hw32_3 : readValue s3.mem s3.pc 4 =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.auipcWord hiC3 := by
    rw [hPc3, read32_c2 s3 c2Base hiC3 loC3 8 (by decide) (hMemC2_fn hNonStk3)]
    simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]
    exact word32_bytes_roundtrip _
  have hw32_3' : readValue s3.mem s3.pc 4 = auipcWord hiC3 := hw32_3
  have hnrvc_3 : isRVC (readValue s3.mem s3.pc 2) = false := by
    rw [hPc3, read16_c2 s3 c2Base hiC3 loC3 8 (by decide) (hMemC2_fn hNonStk3)]
    simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]
    exact isRVC_of_low3 _ _ (auipc_low_mod4 hiC3)
  obtain ⟨m4, hs3, hB4, hA4⟩ :=
    step_auipc_gen m3 s3 c2Base 24 8 (by decide) (by decide) hiC3 hw32_3' hnrvc_3 hB3 hA3' hC2Win hC2Base2 hC2Read24 hPc3
  obtain ⟨s4, h_our3⟩ : ∃ s4, s4 = cpuStep s3 (inst_auipc hiC3) := ⟨_, rfl⟩
  have hA4' : StateAgrees e.canRead m4 s4 := by rwa [← h_our3] at hA4
  have hs4_def : s4 = cpuPut (cpuAdvance s3 4) 1#5 (s3.pc + (hiC3 +++ 0#12).signExtend 64) := by
    rw [h_our3]; exact cpuStep_auipc s3 hiC3
  have hPc4 : s4.pc = c2Base + BitVec.ofNat 64 12 := by
    rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hPc3, BitVec.add_assoc]; rfl
  have hSp4 : s4.reg 2#5 = sIn.reg 2#5 - 16#64 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp3
  have hA0_4 : s4.reg 10#5 = addr (a.validator + 48) := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_3
  have hA1_4 : s4.reg 11#5 = addr tmpOut := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_3
  have hRa4_add : s4.reg 1#5 + loC3.signExtend 64 = c3Base := by
    rw [hs4_def, cpuPut_reg, cpuAdvance_reg]
    simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, hPc3, signExtend_auipc_shift]
    exact hReloc3
  have hTarget4Mod : (s4.reg 1#5 + loC3.signExtend 64).toNat % 2 = 0 := by rw [hRa4_add]; exact hC3Base2
  have hMem4_eq : s4.mem = s2.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hMem3_eq]
  have hNonStk4 : ∀ p, ¬stack e p → s4.mem p = m p := fun p hp => hMem4_eq ▸ hNonStk2 p hp
  -- Step 4: c2 +12 jalr ra, loC3(ra)
  have hw32_4 : readValue s4.mem s4.pc 4 = jalrWord loC3 := by
    rw [hPc4, read32_c2 s4 c2Base hiC3 loC3 12 (by decide) (hMemC2_fn hNonStk4)]
    simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.jalrWord]
    exact word32_bytes_roundtrip _
  have hnrvc_4 : isRVC (readValue s4.mem s4.pc 2) = false := by
    rw [hPc4, read16_c2 s4 c2Base hiC3 loC3 12 (by decide) (hMemC2_fn hNonStk4)]
    simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.jalrWord]
    exact isRVC_of_low3 _ _ (jalr_low_mod4 loC3)
  obtain ⟨m5, hs4, hB5, hA5⟩ :=
    step_jalr_gen m4 s4 c2Base 24 12 (by decide) (by decide) loC3 hw32_4 hnrvc_4 hB4 hA4' hC2Win hC2Base2 hC2Read24 hPc4 hTarget4Mod
  obtain ⟨s5, h_our4⟩ : ∃ s5, s5 = cpuStep s4 (inst_jalr loC3) := ⟨_, rfl⟩
  have hA5' : StateAgrees e.canRead m5 s5 := by rwa [← h_our4] at hA5
  have hs5_def : s5 = { cpuPut s4 1#5 (cpuAdvance s4 4).pc with pc := Sail.BitVec.update (s4.reg 1#5 + loC3.signExtend 64) 0 0#1 } := by
    rw [h_our4]; exact cpuStep_jalr s4 loC3
  have hPc5 : s5.pc = c3Base := by rw [hs5_def]; dsimp only; rw [sail_update_even _ hTarget4Mod, hRa4_add]
  have hRa5 : s5.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by
    rw [hs5_def, cpu_with_pc_reg, cpuPut_reg, cpuAdvance_pc, hPc4]
    simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, BitVec.add_assoc]; rfl
  have hRa5Mod : (s5.reg 1#5).toNat % 2 = 0 := by
    rw [hRa5]; have hnw := hC2Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c2Base.toNat + 16 < 2 ^ 64)]; omega
  have hSp5 : s5.reg 2#5 = sIn.reg 2#5 - 16#64 := by rw [hs5_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hSp4
  have hA0_5 : s5.reg 10#5 = addr (a.validator + 48) := by rw [hs5_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA0_4
  have hA1_5 : s5.reg 11#5 = addr tmpOut := by rw [hs5_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA1_4
  have hMem5_eq : s5.mem = s2.mem := by rw [hs5_def, cpu_with_pc_mem, cpuPut_mem, hMem4_eq]
  have hNonStk5 : ∀ p, ¬stack e p → s5.mem p = m p := fun p hp => hMem5_eq ▸ hNonStk2 p hp
  -- Step 5..10: c3 (`0..14`, 6 steps)
  have hVal48Read : e.canRead (s5.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 1 = true := by
    rw [hA0_5, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact hadmBase.readPerm _ (by
      left; unfold Within; have hf := hValFit; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hVal48Win : RAMWindow (s5.reg 10#5 + (0#12 : BitVec 12).signExtend 64) 1 :=
    hCR _ hVal48Read
  -- Step 5: c3 +0 lbu a2, 0(a0)
  have hw32_5 : readValue s5.mem s5.pc 4 = 0x00054603#32 := by
    rw [show s5.pc = c3Base + BitVec.ofNat 64 0 by simpa using hPc5]
    rw [read32_raw s5 c3Base C3Bytes 0 (by decide) (hMemC3_fn hNonStk5)]; simp [C3Bytes]; decide
  have hnrvc_5 : isRVC (readValue s5.mem s5.pc 2) = false := by
    rw [show s5.pc = c3Base + BitVec.ofNat 64 0 by simpa using hPc5]
    rw [read16_raw s5 c3Base C3Bytes 0 (by decide) (hMemC3_fn hNonStk5)]; simp [C3Bytes]; decide
  have hc5 : cpuStep s5 c3Inst0 = cpuPut (cpuAdvance s5 4) 12#5 ((s5.mem (s5.reg 10#5)).zeroExtend 64) := rfl
  obtain ⟨m6, hs5, hB6, hA6⟩ :=
    step_load8u_gen m5 s5 c3Base 16 0 (by decide) (by decide) 0x00054603#32 c3Inst0 0#12 10#5 12#5
      (c3Dec0 m5 hB5) hw32_5 hnrvc_5 rfl
      (by simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hc5)
      hB5 hA5' hC3Win hC3Base2 hC3ImgRead (by simpa using hPc5) hVal48Win hVal48Read
  obtain ⟨s6, h_our5⟩ : ∃ s6, s6 = cpuStep s5 c3Inst0 := ⟨_, rfl⟩
  have hA6' : StateAgrees e.canRead m6 s6 := by rwa [← h_our5] at hA6
  have hs6_def : s6 = cpuPut (cpuAdvance s5 4) 12#5 ((s5.mem (s5.reg 10#5)).zeroExtend 64) := by rw [h_our5]; rfl
  have hPc6 : s6.pc = c3Base + BitVec.ofNat 64 4 := by
    rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hPc5]
  have hSp6 : s6.reg 2#5 = sIn.reg 2#5 - 16#64 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp5
  have hRa6 : s6.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRa5
  have hA1_6 : s6.reg 11#5 = addr tmpOut := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_5
  have hMem6_eq : s6.mem = s2.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hMem5_eq]
  have hNonStk6 : ∀ p, ¬stack e p → s6.mem p = m p := fun p hp => hMem6_eq ▸ hNonStk2 p hp
  -- Step 6: c3 +4 c.addi a2, -2 (0x1679)
  have hWin4_6 : is_aligned_vaddr (.Virtaddr s6.pc) 4 = true → RAMWindow s6.pc 4 := fun _ => by
    simpa only [← hPc6] using hC3Win.offset (k := 4) (size := 4) (by decide)
  have hSpan2_6 : canReadSpan e.canRead s6.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hC3ImgRead
    rw [hPc6, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC3Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_6 : is_aligned_vaddr (.Virtaddr s6.pc) 4 = true → canReadSpan e.canRead s6.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hC3ImgRead
    rw [hPc6, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC3Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_6 : readValue s6.mem s6.pc 2 = 0x1679#16 := by
    rw [hPc6, read16_raw s6 c3Base C3Bytes 4 (by decide) (hMemC3_fn hNonStk6)]; simp [C3Bytes]; decide
  let exp6 : instruction := .Make_instruction_I (.ITYPE ((0x3e#6 : BitVec 6).signExtend 12, .Regidx 12#5, .Regidx 12#5, .ADDI))
  have hexec6 : (executeSupported exp6).run (setNextPC m6 (cpuAdvance s6 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m6 (cpuAdvance s6 2).pc) 12#5 (s6.reg 12#5 + (0x3e#6 : BitVec 6).signExtend 64)) := by
    simpa [exp6, show ((0x3e#6 : BitVec 6).signExtend 12).signExtend 64 = (0x3e#6 : BitVec 6).signExtend 64 from rfl] using
      exec_ITYPE (setNextPC m6 (cpuAdvance s6 2).pc) s6 (hA6'.regs.next _) ((0x3e#6 : BitVec 6).signExtend 12) 12#5 12#5 .ADDI
  have hc6 : cpuStep s6 c3Inst1 = cpuPut (cpuAdvance s6 2) 12#5 (s6.reg 12#5 + (0x3e#6 : BitVec 6).signExtend 64) := rfl
  obtain ⟨m7, hs6, hB7, hA7⟩ :=
    step_c_gpr_expanded m6 s6 c3Base 16 4 (by decide) (by decide) 0x1679#16 c3Inst1 exp6 12#5
      (s6.reg 12#5 + (0x3e#6 : BitVec 6).signExtend 64) (c3Dec1 m6 hB6) hw16_6 (by decide) rfl hexec6 hc6
      hB6 hA6' hC3Win hC3Base2 hSpan2_6 hWin4_6 hSpan4_6 hPc6
  obtain ⟨s7, h_our6⟩ : ∃ s7, s7 = cpuStep s6 c3Inst1 := ⟨_, rfl⟩
  have hA7' : StateAgrees e.canRead m7 s7 := by rwa [← h_our6] at hA7
  have hs7_def : s7 = cpuPut (cpuAdvance s6 2) 12#5 (s6.reg 12#5 + (0x3e#6 : BitVec 6).signExtend 64) := by rw [h_our6]; rfl
  have hPc7 : s7.pc = c3Base + BitVec.ofNat 64 6 := by
    rw [hs7_def, cpuPut_pc, cpuAdvance_pc, hPc6, BitVec.add_assoc]; rfl
  have hSp7 : s7.reg 2#5 = sIn.reg 2#5 - 16#64 := by rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp6
  have hRa7 : s7.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRa6
  have hA1_7 : s7.reg 11#5 = addr tmpOut := by rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_6
  have hMem7_eq : s7.mem = s2.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem, hMem6_eq]
  have hNonStk7 : ∀ p, ¬stack e p → s7.mem p = m p := fun p hp => hMem7_eq ▸ hNonStk2 p hp
  -- Step 7: c3 +6 sltiu a2, a2, 1
  have hw32_7 : readValue s7.mem s7.pc 4 = 0x00163613#32 := by
    rw [hPc7, read32_raw s7 c3Base C3Bytes 6 (by decide) (hMemC3_fn hNonStk7)]; simp [C3Bytes]; decide
  have hnrvc_7 : isRVC (readValue s7.mem s7.pc 2) = false := by
    rw [hPc7, read16_raw s7 c3Base C3Bytes 6 (by decide) (hMemC3_fn hNonStk7)]; simp [C3Bytes]; decide
  have hexec7 : (executeSupported e1Inst2).run (setNextPC m7 (cpuAdvance s7 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m7 (cpuAdvance s7 4).pc) 12#5 (if (s7.reg 12#5).toNat < 1 then 1#64 else 0#64)) := by
    simpa [e1Inst2, show ((1#12 : BitVec 12).signExtend 64).toNat = 1 from rfl] using
      exec_ITYPE (setNextPC m7 (cpuAdvance s7 4).pc) s7 (hA7'.regs.next _) 1#12 12#5 12#5 .SLTIU
  have hc7 : cpuStep s7 e1Inst2 = cpuPut (cpuAdvance s7 4) 12#5 (if (s7.reg 12#5).toNat < 1 then 1#64 else 0#64) := rfl
  obtain ⟨m8, hs7, hB8, hA8⟩ :=
    step_base_gpr m7 s7 c3Base 16 6 (by decide) (by decide) 0x00163613#32 e1Inst2 12#5
      (if (s7.reg 12#5).toNat < 1 then 1#64 else 0#64) (e1Dec2 m7 hB7) hw32_7 hnrvc_7 hexec7 hc7
      hB7 hA7' hC3Win hC3Base2 hC3ImgRead hPc7
  obtain ⟨s8, h_our7⟩ : ∃ s8, s8 = cpuStep s7 e1Inst2 := ⟨_, rfl⟩
  have hA8' : StateAgrees e.canRead m8 s8 := by rwa [← h_our7] at hA8
  have hs8_def : s8 = cpuPut (cpuAdvance s7 4) 12#5 (if (s7.reg 12#5).toNat < 1 then 1#64 else 0#64) := by rw [h_our7]; rfl
  have hPc8 : s8.pc = c3Base + BitVec.ofNat 64 10 := by
    rw [hs8_def, cpuPut_pc, cpuAdvance_pc, hPc7, BitVec.add_assoc]; rfl
  have hSp8 : s8.reg 2#5 = sIn.reg 2#5 - 16#64 := by rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp7
  have hRa8 : s8.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRa7
  have hA1_8 : s8.reg 11#5 = addr tmpOut := by rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_7
  have hMem8_eq : s8.mem = s2.mem := by rw [hs8_def, cpuPut_mem, cpuAdvance_mem, hMem7_eq]
  have hNonStk8 : ∀ p, ¬stack e p → s8.mem p = m p := fun p hp => hMem8_eq ▸ hNonStk2 p hp
  -- Step 8: c3 +10 c.sd a2, 0(a1)
  have hWin4_8 : is_aligned_vaddr (.Virtaddr s8.pc) 4 = true → RAMWindow s8.pc 4 := fun h => by
    have hm4 := mod4_of_aligned4 s8.pc h; have hnw := hC3Win.noWrap
    rw [hPc8, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hSpan2_8 : canReadSpan e.canRead s8.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hC3ImgRead
    rw [hPc8, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC3Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 10 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_8 : is_aligned_vaddr (.Virtaddr s8.pc) 4 = true → canReadSpan e.canRead s8.pc 4 = true := fun h => by
    have hm4 := mod4_of_aligned4 s8.pc h; have hnw := hC3Win.noWrap
    rw [hPc8, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hw16_8 : readValue s8.mem s8.pc 2 = 0xe190#16 := by
    rw [hPc8, read16_raw s8 c3Base C3Bytes 10 (by decide) (hMemC3_fn hNonStk8)]; simp [C3Bytes]; decide
  have hTmpWin8 : RAMWindow (s8.reg 11#5) 8 := by
    rw [hA1_8]
    exact ramWindow_of_canRead8 e.canRead hCR hTmpFit (fun j hj => (hadmBase.stackPerm _ (hTmpSub _ (by
      unfold Within; have htf : tmpOut + 8 ≤ 2 ^ 64 := hTmpFit
      rw [BitVec.toNat_add, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : tmpOut < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : tmpOut + j < 2 ^ 64)]; omega))).1)
  have hTmpAlign8 : (s8.reg 11#5).toNat % 8 = 0 := by
    rw [hA1_8]; have htf : tmpOut + 8 ≤ 2 ^ 64 := hTmpFit
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tmpOut < 2 ^ 64)]; exact hTmpAlign
  have hc8 : cpuStep s8 e1Inst3 = { cpuAdvance s8 2 with mem := store64Mem s8.mem (s8.reg 11#5) (s8.reg 12#5) } := rfl
  obtain ⟨m9, hs8, hB9, hA9⟩ :=
    step_c_sd_gen m8 s8 c3Base 16 10 (by decide) (by decide) 0xe190#16 e1Inst3 12#5
      (e1Dec3 m8 hB8) hw16_8 (by decide) rfl hc8 hB8 hA8' hC3Win hC3Base2 hSpan2_8 hWin4_8 hSpan4_8 hPc8 hTmpWin8 hTmpAlign8
  obtain ⟨s9, h_our8⟩ : ∃ s9, s9 = cpuStep s8 e1Inst3 := ⟨_, rfl⟩
  have hA9' : StateAgrees e.canRead m9 s9 := by rwa [← h_our8] at hA9
  have hs9_def : s9 = { cpuAdvance s8 2 with mem := store64Mem s8.mem (s8.reg 11#5) (s8.reg 12#5) } := by rw [h_our8]; rfl
  have hPc9 : s9.pc = c3Base + BitVec.ofNat 64 12 := by
    rw [hs9_def]; dsimp only; rw [cpuAdvance_pc, hPc8, BitVec.add_assoc]; rfl
  have hSp9 : s9.reg 2#5 = sIn.reg 2#5 - 16#64 := by rw [hs9_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp8
  have hRa9 : s9.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by rw [hs9_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hRa8
  have hMem9_outside : ∀ p, ¬Within tmpOut 8 p → s9.mem p = s2.mem p := by
    intro p hnw; rw [hs9_def]; dsimp only
    rw [hA1_8, store64Mem_outside s8.mem tmpOut (s8.reg 12#5) hTmpFit p hnw, hMem8_eq]
  have hNonStk9 : ∀ p, ¬stack e p → s9.mem p = m p := fun p hns => by
    rw [hMem9_outside p (fun hw => hns (hTmpSub p hw))]; exact hNonStk2 p hns
  have hMem9_ra : ∀ j < 8, s9.mem (sIn.reg 2#5 - 16#64 + BitVec.ofNat 64 j) = retPc.extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hMem9_outside _ (fun hw => hTmpNotInFrame _ hw (by
      unfold Within; rw [BitVec.toNat_add, hSp16_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega))]
    exact hMem2_ra j hj
  -- Step 9: c3 +12 c.li a0, 0
  have hWin4_9 : is_aligned_vaddr (.Virtaddr s9.pc) 4 = true → RAMWindow s9.pc 4 := fun _ => by
    simpa only [← hPc9] using hC3Win.offset (k := 12) (size := 4) (by decide)
  have hSpan2_9 : canReadSpan e.canRead s9.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hC3ImgRead
    rw [hPc9, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC3Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 12 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_9 : is_aligned_vaddr (.Virtaddr s9.pc) 4 = true → canReadSpan e.canRead s9.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hC3ImgRead
    rw [hPc9, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC3Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 12 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_9 : readValue s9.mem s9.pc 2 = 0x4501#16 := by
    rw [hPc9, read16_raw s9 c3Base C3Bytes 12 (by decide) (hMemC3_fn hNonStk9)]; simp [C3Bytes]; decide
  let exp9 : instruction := .Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hexec9 : (executeSupported exp9).run (setNextPC m9 (cpuAdvance s9 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m9 (cpuAdvance s9 2).pc) 10#5 0#64) := by
    have hz : s9.reg 0#5 = 0#64 := by simp [CPU.reg]
    simpa [exp9, show zreg = .Regidx 0#5 from rfl, hz] using
      exec_ITYPE (setNextPC m9 (cpuAdvance s9 2).pc) s9 (hA9'.regs.next _) 0#12 0#5 10#5 .ADDI
  obtain ⟨m10, hs9, hB10, hA10⟩ :=
    step_c_gpr_expanded m9 s9 c3Base 16 12 (by decide) (by decide) 0x4501#16 inst_li_a0_0 exp9 10#5 0#64
      (dec_li_a0_0 m9 hB9) hw16_9 (by decide) rfl hexec9 (cpuStep_li_a0_0 s9)
      hB9 hA9' hC3Win hC3Base2 hSpan2_9 hWin4_9 hSpan4_9 hPc9
  obtain ⟨s10, h_our9⟩ : ∃ s10, s10 = cpuStep s9 inst_li_a0_0 := ⟨_, rfl⟩
  have hA10' : StateAgrees e.canRead m10 s10 := by rwa [← h_our9] at hA10
  have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 10#5 0#64 := by rw [h_our9]; exact cpuStep_li_a0_0 s9
  have hPc10 : s10.pc = c3Base + BitVec.ofNat 64 14 := by
    rw [hs10_def, cpuPut_pc, cpuAdvance_pc, hPc9, BitVec.add_assoc]; rfl
  have hSp10 : s10.reg 2#5 = sIn.reg 2#5 - 16#64 := by rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp9
  have hRa10 : s10.reg 1#5 = c2Base + BitVec.ofNat 64 16 := by rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRa9
  have hA0_10 : s10.reg 10#5 = 0#64 := by rw [hs10_def, cpuPut_reg]; simp
  have hMem10_eq : s10.mem = s9.mem := by rw [hs10_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk10 : ∀ p, ¬stack e p → s10.mem p = m p := fun p hp => hMem10_eq ▸ hNonStk9 p hp
  -- Step 10: c3 +14 c.jr ra
  have hWin4_10 : is_aligned_vaddr (.Virtaddr s10.pc) 4 = true → RAMWindow s10.pc 4 := fun h => by
    have hm4 := mod4_of_aligned4 s10.pc h; have hnw := hC3Win.noWrap
    rw [hPc10, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 14 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hSpan2_10 : canReadSpan e.canRead s10.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hC3ImgRead
    rw [hPc10, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC3Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 14 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_10 : is_aligned_vaddr (.Virtaddr s10.pc) 4 = true → canReadSpan e.canRead s10.pc 4 = true := fun h => by
    have hm4 := mod4_of_aligned4 s10.pc h; have hnw := hC3Win.noWrap
    rw [hPc10, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 14 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hw16_10 : readValue s10.mem s10.pc 2 = 0x8082#16 := by
    rw [hPc10, read16_raw s10 c3Base C3Bytes 14 (by decide) (hMemC3_fn hNonStk10)]; simp [C3Bytes]; decide
  have hRa10Mod : (s10.reg 1#5).toNat % 2 = 0 := by rw [hRa10, ← hRa5]; exact hRa5Mod
  obtain ⟨m11, hs10, hB11, hA11⟩ :=
    step_c_jr_ra_gen m10 s10 c3Base 16 14 (by decide) (by decide) hw16_10
      hB10 hA10' hC3Win hC3Base2 hSpan2_10 hWin4_10 hSpan4_10 hPc10 hRa10Mod
  obtain ⟨s11, h_our10⟩ : ∃ s11, s11 = cpuStep s10 inst_jr_ra := ⟨_, rfl⟩
  have hA11' : StateAgrees e.canRead m11 s11 := by rwa [← h_our10] at hA11
  have hs11_def : s11 = { s10 with pc := s10.reg 1#5 } := by rw [h_our10]; exact cpuStep_jr_ra s10
  have hPc11 : s11.pc = c2Base + BitVec.ofNat 64 16 := by rw [hs11_def]; dsimp only; exact hRa10
  have hSp11 : s11.reg 2#5 = sIn.reg 2#5 - 16#64 := by rw [hs11_def, cpu_with_pc_reg]; exact hSp10
  have hA0_11 : s11.reg 10#5 = 0#64 := by rw [hs11_def, cpu_with_pc_reg]; exact hA0_10
  have hMem11_eq : s11.mem = s9.mem := by rw [hs11_def, cpu_with_pc_mem, hMem10_eq]
  have hNonStk11 : ∀ p, ¬stack e p → s11.mem p = m p := fun p hp => hMem11_eq ▸ hNonStk9 p hp
  -- Step 11: c2 +16 c.ldsp ra, 0(sp) (0x6082)
  have hWin4_11 : is_aligned_vaddr (.Virtaddr s11.pc) 4 = true → RAMWindow s11.pc 4 := fun _ => by
    simpa only [← hPc11] using hC2Win.offset (k := 16) (size := 4) (by decide)
  have hSpan2_11 : canReadSpan e.canRead s11.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hC2ImgRead
    rw [hPc11, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC2Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_11 : is_aligned_vaddr (.Virtaddr s11.pc) 4 = true → canReadSpan e.canRead s11.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hC2ImgRead
    rw [hPc11, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC2Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_11 : readValue s11.mem s11.pc 2 = 0x6082#16 := by
    rw [hPc11, read16_c2 s11 c2Base hiC3 loC3 16 (by decide) (hMemC2_fn hNonStk11)]
    simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  have hSpWin11 : RAMWindow (s11.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp11]
    unfold RAMWindow; rw [hSp16_nat]; omega
  have hSpAlign11 : (s11.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp11, hSp16_nat]; omega
  have hSpSpan11 : canReadSpan e.canRead (s11.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp11]
    apply canReadSpan_of; intro j hj; apply (hadmBase.stackPerm _ (hSpFrame _ (by
      unfold Within; rw [BitVec.toNat_add, hSp16_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega))).1
  have hc11 : cpuStep s11 c2Inst5 = cpuPut (cpuAdvance s11 2) 1#5 (read64Mem s11.mem (s11.reg 2#5)) := rfl
  obtain ⟨m12, hs11, hB12, hA12⟩ :=
    step_c_ldsp_gen m11 s11 c2Base 24 16 (by decide) (by decide) 0x6082#16 c2Inst5 1#5 0#12
      (c2Dec5 m11 hB11) hw16_11 (by decide) rfl
      (by simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hc11)
      hB11 hA11' hC2Win hC2Base2 hSpan2_11 hWin4_11 hSpan4_11 hPc11 hSpWin11 hSpAlign11 hSpSpan11
  obtain ⟨s12, h_our11⟩ : ∃ s12, s12 = cpuStep s11 c2Inst5 := ⟨_, rfl⟩
  have hA12' : StateAgrees e.canRead m12 s12 := by rwa [← h_our11] at hA12
  have hs12_def : s12 = cpuPut (cpuAdvance s11 2) 1#5 (read64Mem s11.mem (s11.reg 2#5)) := by rw [h_our11]; rfl
  have hPc12 : s12.pc = c2Base + BitVec.ofNat 64 18 := by
    rw [hs12_def, cpuPut_pc, cpuAdvance_pc, hPc11, BitVec.add_assoc]; rfl
  have hSp12 : s12.reg 2#5 = sIn.reg 2#5 - 16#64 := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp11
  have hRa12 : s12.reg 1#5 = retPc := by
    rw [hs12_def, cpuPut_reg, cpuAdvance_reg]
    simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, hSp11, hMem11_eq]
    exact read64Mem_of_bytes hMem9_ra
  have hA0_12 : s12.reg 10#5 = 0#64 := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_11
  have hMem12_eq : s12.mem = s9.mem := by rw [hs12_def, cpuPut_mem, cpuAdvance_mem, hMem11_eq]
  have hNonStk12 : ∀ p, ¬stack e p → s12.mem p = m p := fun p hp => hMem12_eq ▸ hNonStk9 p hp
  -- Step 12: c2 +18 c.addi sp, +16 (0x0141)
  have hWin4_12 : is_aligned_vaddr (.Virtaddr s12.pc) 4 = true → RAMWindow s12.pc 4 := fun h => by
    have hm4 := mod4_of_aligned4 s12.pc h; have hnw := hC2Win.noWrap
    rw [hPc12, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 18 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hSpan2_12 : canReadSpan e.canRead s12.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hC2ImgRead
    rw [hPc12, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC2Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 18 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_12 : is_aligned_vaddr (.Virtaddr s12.pc) 4 = true → canReadSpan e.canRead s12.pc 4 = true := fun h => by
    have hm4 := mod4_of_aligned4 s12.pc h; have hnw := hC2Win.noWrap
    rw [hPc12, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 18 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hw16_12 : readValue s12.mem s12.pc 2 = 0x0141#16 := by
    rw [hPc12, read16_c2 s12 c2Base hiC3 loC3 18 (by decide) (hMemC2_fn hNonStk12)]
    simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  let exp12 : instruction := .Make_instruction_I (.ITYPE ((0x10#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexec12 : (executeSupported exp12).run (setNextPC m12 (cpuAdvance s12 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m12 (cpuAdvance s12 2).pc) 2#5 (s12.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64)) := by
    simpa [exp12, show ((0x10#6 : BitVec 6).signExtend 12).signExtend 64 = (0x10#6 : BitVec 6).signExtend 64 from rfl] using
      exec_ITYPE (setNextPC m12 (cpuAdvance s12 2).pc) s12 (hA12'.regs.next _) ((0x10#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
  have hc12 : cpuStep s12 c2Inst6 = cpuPut (cpuAdvance s12 2) 2#5 (s12.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) := rfl
  obtain ⟨m13, hs12, hB13, hA13⟩ :=
    step_c_gpr_expanded m12 s12 c2Base 24 18 (by decide) (by decide) 0x0141#16 c2Inst6 exp12 2#5
      (s12.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) (c2Dec6 m12 hB12) hw16_12 (by decide) rfl hexec12 hc12
      hB12 hA12' hC2Win hC2Base2 hSpan2_12 hWin4_12 hSpan4_12 hPc12
  obtain ⟨s13, h_our12⟩ : ∃ s13, s13 = cpuStep s12 c2Inst6 := ⟨_, rfl⟩
  have hA13' : StateAgrees e.canRead m13 s13 := by rwa [← h_our12] at hA13
  have hs13_def : s13 = cpuPut (cpuAdvance s12 2) 2#5 (s12.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) := by rw [h_our12]; rfl
  have hPc13 : s13.pc = c2Base + BitVec.ofNat 64 20 := by
    rw [hs13_def, cpuPut_pc, cpuAdvance_pc, hPc12, BitVec.add_assoc]; rfl
  have hSp13 : s13.reg 2#5 = sIn.reg 2#5 := by
    rw [hs13_def, cpuPut_reg, cpuAdvance_reg]
    simp only [show (2#5 = 0) = False from by decide, ↓reduceIte, hSp12,
      show (0x10#6 : BitVec 6).signExtend 64 = 16#64 from rfl]
    exact BitVec.sub_add_cancel (sIn.reg 2#5) 16#64
  have hRa13 : s13.reg 1#5 = retPc := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRa12
  have hA0_13 : s13.reg 10#5 = 0#64 := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_12
  have hMem13_eq : s13.mem = s9.mem := by rw [hs13_def, cpuPut_mem, cpuAdvance_mem, hMem12_eq]
  have hNonStk13 : ∀ p, ¬stack e p → s13.mem p = m p := fun p hp => hMem13_eq ▸ hNonStk9 p hp
  -- Step 13: c2 +20 c.jr ra (uses hC2Pad22, hC2Pad23)
  have hWin4_13 : is_aligned_vaddr (.Virtaddr s13.pc) 4 = true → RAMWindow s13.pc 4 := fun _ => by
    simpa only [← hPc13] using hC2Win.offset (k := 20) (size := 4) (by decide)
  have hSpan2_13 : canReadSpan e.canRead s13.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hC2ImgRead
    rw [hPc13, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hC2Win.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 20 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_13 : is_aligned_vaddr (.Virtaddr s13.pc) 4 = true → canReadSpan e.canRead s13.pc 4 = true := fun _ => by
    rw [hPc13]; apply canReadSpan_of; intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · apply hC2ImgRead; unfold Within; have hnw := hC2Win.noWrap
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 20 + 0 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    · apply hC2ImgRead; unfold Within; have hnw := hC2Win.noWrap
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 20 + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    · simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using hC2Pad22
    · simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using hC2Pad23
  have hw16_13 : readValue s13.mem s13.pc 2 = 0x8082#16 := by
    rw [hPc13, read16_c2 s13 c2Base hiC3 loC3 20 (by decide) (hMemC2_fn hNonStk13)]
    simp [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte]; decide
  have hRa13Mod : (s13.reg 1#5).toNat % 2 = 0 := by rw [hRa13]; exact hRaMod
  obtain ⟨fSail, hs13, hBF, hAF⟩ :=
    step_c_jr_ra_gen m13 s13 c2Base 24 20 (by decide) (by decide) hw16_13
      hB13 hA13' hC2Win hC2Base2 hSpan2_13 hWin4_13 hSpan4_13 hPc13 hRa13Mod
  obtain ⟨fCpu, h_our13⟩ : ∃ fCpu, fCpu = cpuStep s13 inst_jr_ra := ⟨_, rfl⟩
  have hAF' : StateAgrees e.canRead fSail fCpu := by rwa [← h_our13] at hAF
  have hf_def : fCpu = { s13 with pc := s13.reg 1#5 } := by rw [h_our13]; exact cpuStep_jr_ra s13
  have h_c2_0 : s1 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep sIn c2Inst0 := by rw [h_our0]; rfl
  have h_c2_1 : s2 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s1 c2Inst1 := by rw [h_our1]; rfl
  have h_c2_2 : s3 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s2 c2Inst2 := by rw [h_our2]; rfl
  have h_c2_3 : s4 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s3 (inst_auipc hiC3) := by rw [hs4_def]; rfl
  have h_c2_4 : s5 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s4 (inst_jalr loC3) := by rw [h_our4]; rfl
  have h_c2_5 : s6 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s5 c3Inst0 := by rw [h_our5]; rfl
  have h_c2_6 : s7 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s6 c3Inst1 := by rw [h_our6]; rfl
  have h_c2_7 : s8 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s7 e1Inst2 := by rw [h_our7]; rfl
  have h_c2_8 : s9 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s8 e1Inst3 := by rw [h_our8]; rfl
  have h_c2_9 : s10 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s9 inst_li_a0_0 := by rw [h_our9]; rfl
  have h_c2_10 : s11 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s10 inst_jr_ra := by rw [h_our10]; rfl
  have h_c2_11 : s12 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s11 c2Inst5 := by rw [h_our11]; rfl
  have h_c2_12 : s13 = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s12 c2Inst6 := by rw [h_our12]; rfl
  have h_c2_13 : fCpu = Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.cpuStep s13 inst_jr_ra := by
    rw [hf_def]; rfl
  -- Compose with `lantern_has_compounding_withdrawal_credential.equal`
  let a2 : HasCompoundingWithdrawalCredential.Args := ⟨a.validator, tmpOut⟩
  let e2 : Env :=
    { sail := mIn
      cpu := sIn
      base := c2Base
      textBytes := 22
      entryOffset := 0
      bound := 16
      calleeName := e.calleeName
      view := StateAgrees e.canRead mIn sIn
      board := ScalarBoard mIn
      placed := RAMWindow c2Base 24 ∧ c2Base.toNat % 4 = 0 ∧
        e.canRead (c2Base + 22#64) 1 = true ∧ e.canRead (c2Base + 23#64) 1 = true ∧
        ∀ i < 22, sIn.mem (c2Base + BitVec.ofNat 64 i) =
          Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hiC3 loC3 i
      imageRead := ∀ p, Within c2Base.toNat 22 p → e.canRead p 1 = true
      canRead := e.canRead
      canWrite := e.canWrite
      execRun := Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk e.canRead 0 }
  have hfix2 : Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.fixEnv e2 :=
    ⟨rfl, rfl, rfl, rfl, rfl, hCR, rfl, c3Base, hiC3, loC3,
      rfl, hC3Name, hReloc3, rfl, hC3Win, hC3Align,
      fun p hp => ⟨(hC3Props p hp).1,
        fun hst => (hC3Props p hp).2.1 (by
          have hsp : Within (sIn.reg 2#5 - 16#64).toNat 16 p := by
            unfold Within; change (sIn.reg 2).toNat - 16 ≤ p.toNat ∧ p.toNat < (sIn.reg 2).toNat at hst
            have hs2 : (sIn.reg 2).toNat = (sIn.reg 2#5).toNat := rfl
            rw [hs2] at hst; rw [hSp16_nat]; exact ⟨hst.1, by omega⟩
          exact hSpFrame p hsp),
        fun him => hC2Disj3 p (by unfold image Within at him; dsimp only [e2] at him; unfold Within; omega) hp,
        (hC3Props p hp).2.2.2⟩,
      hMemC3_fn hNonStk⟩
  have hadm2 : Lantern.RISCV64.lantern_has_compounding_withdrawal_credential.machine.admissible e2 sIn.mem a2 := by
    refine ⟨hfix2, ?_⟩
    refine ⟨hBIn, hAIn, ⟨hC2Win, hC2Align, hC2Pad22, hC2Pad23, hMemC2_fn hNonStk⟩, hC2ImgRead, fun _ => rfl,
      by simp [e2, hPcIn], by simp [HasCompoundingWithdrawalCredential.argsList], ?_, ?_, hSpAlign, rfl, hSpRAM,
      by rw [show e2.cpu.reg 1 = sIn.reg 1#5 from rfl, hRaIn]; exact hRaMod,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; simp [HasCompoundingWithdrawalCredential.argsList] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact hA0In
      · exact hA1In
    · intro x hx; simp [HasCompoundingWithdrawalCredential.argsList, a2] at hx
      rcases hx with rfl | rfl
      · exact hadmBase.argFit a.validator (by simp [argsList])
      · unfold Fits at hTmpFit; omega
    · intro p hst
      have hsp : Within (sIn.reg 2#5 - 16#64).toNat 16 p := by
        unfold Within; change (sIn.reg 2).toNat - 16 ≤ p.toNat ∧ p.toNat < (sIn.reg 2).toNat at hst
        have hs2 : (sIn.reg 2).toNat = (sIn.reg 2#5).toNat := rfl
        rw [hs2] at hst; rw [hSp16_nat]; exact ⟨hst.1, by omega⟩
      refine ⟨fun him => (hC2Props p him).2.1 (hSpFrame p hsp),
        fun hr => (hadmBase.stackApart p (hSpFrame p hsp)).2.1 (Or.inl hr),
        fun hw => hTmpNotInFrame p hw hsp⟩
    · intro p hw hi; exact (hC2Props p hi).2.1 (hTmpSub p hw)
    · intro p hst
      have hsp : Within (sIn.reg 2#5 - 16#64).toNat 16 p := by
        unfold Within; change (sIn.reg 2).toNat - 16 ≤ p.toNat ∧ p.toNat < (sIn.reg 2).toNat at hst
        have hs2 : (sIn.reg 2).toNat = (sIn.reg 2#5).toNat := rfl
        rw [hs2] at hst; rw [hSp16_nat]; exact ⟨hst.1, by omega⟩
      exact hadmBase.stackPerm p (hSpFrame p hsp)
    · intro p hr; exact hadmBase.readPerm p (Or.inl hr)
    · intro p hw; exact hadmBase.stackPerm p (hTmpSub p hw)
  have hEnt2 : HasCompoundingWithdrawalCredential.spec.entry sIn.mem a2 :=
    ⟨hEnt.2.1, hValFit, hTmpAlign, hTmpFit, hTmpApartVal⟩
  obtain ⟨⟨⟨_f2Sail', _f2Cpu'⟩, _r2, _hExec2⟩, hUnique2⟩ :=
    Lantern.RISCV64.lantern_has_compounding_withdrawal_credential.equal e2 sIn.mem a2 hEnt2 hadm2
  let evs2_cal : List Event :=
    [Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent sIn c2Inst0,
     Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent s1 c2Inst1,
     Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent s2 c2Inst2,
     Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent s3 (inst_auipc hiC3),
     Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent s4 (inst_jalr loC3),
     Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent s5 c3Inst0,
     Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent s6 c3Inst1,
     Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent s7 e1Inst2,
     Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent s8 e1Inst3,
     Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent s9 inst_li_a0_0,
     Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent s10 inst_jr_ra,
     Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent s11 c2Inst5,
     Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent s12 c2Inst6,
     Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.mkEvent s13 inst_jr_ra]
  have hwC2 : Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.SailDWalk e.canRead 0 mIn sIn
      fSail fCpu evs2_cal :=
    .step rfl rfl hs0 h_c2_0 hA1'
      (.step rfl rfl hs1 h_c2_1 hA2'
        (.step rfl rfl hs2 h_c2_2 hA3'
          (.step rfl rfl hs3 h_c2_3 hA4'
            (.call rfl hs4 h_c2_4 hA5'
              (.step rfl rfl hs5 h_c2_5 hA6'
                (.step rfl rfl hs6 h_c2_6 hA7'
                  (.step rfl rfl hs7 h_c2_7 hA8'
                    (.step rfl rfl hs8 h_c2_8 hA9'
                      (.step rfl rfl hs9 h_c2_9 hA10'
                        (.ret rfl hs10 h_c2_10 hA11'
                          (.step rfl rfl hs11 h_c2_11 hA12'
                            (.step rfl rfl hs12 h_c2_12 hA13'
                              (.done rfl hs13 h_c2_13 hAF')))))))))))))
  obtain ⟨hMatch2, _⟩ := hUnique2 ⟨fSail, fCpu⟩ (project e2 fCpu evs2_cal) ⟨evs2_cal, hwC2, rfl⟩
  let evs : List Event :=
    [mkEvent sIn c2Inst0, mkEvent s1 c2Inst1, mkEvent s2 c2Inst2, mkEvent s3 (inst_auipc hiC3),
     mkEvent s4 (inst_jalr loC3), mkEvent s5 c3Inst0, mkEvent s6 c3Inst1, mkEvent s7 e1Inst2,
     mkEvent s8 e1Inst3, mkEvent s9 inst_li_a0_0, mkEvent s10 inst_jr_ra,
     mkEvent s11 c2Inst5, mkEvent s12 c2Inst6, mkEvent s13 inst_jr_ra]
  have hWalkC2 : ∀ d mEnd sEnd evsRest,
      SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
      SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest) := by
    intro d mEnd sEnd evsRest hrest
    exact .step rfl rfl hs0 h_our0 hA1'
      (.step rfl rfl hs1 h_our1 hA2'
        (.step rfl rfl hs2 h_our2 hA3'
          (.step rfl rfl hs3 h_our3 hA4'
            (.call rfl hs4 h_our4 hA5'
              (.step rfl rfl hs5 h_our5 hA6'
                (.step rfl rfl hs6 h_our6 hA7'
                  (.step rfl rfl hs7 h_our7 hA8'
                    (.step rfl rfl hs8 h_our8 hA9'
                      (.step rfl rfl hs9 h_our9 hA10'
                        (.ret rfl hs10 h_our10 hA11'
                          (.step rfl rfl hs11 h_our11 hA12'
                            (.step rfl rfl hs12 h_our12 hA13'
                              (.ret rfl hs13 h_our13 hAF' hrest)))))))))))))
  have h_gmb_0 : s1 = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep sIn c2Inst0 := by rw [h_our0]; rfl
  have h_gmb_1 : s2 = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s1 c2Inst1 := by rw [h_our1]; rfl
  have h_gmb_2 : s3 = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s2 c2Inst2 := by rw [h_our2]; rfl
  have h_gmb_3 : s4 = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s3 (inst_auipc hiC3) := by rw [hs4_def, gmb_cpuStep_auipc]
  have h_gmb_4 : s5 = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s4 (inst_jalr loC3) := by rw [h_our4]; rfl
  have h_gmb_5 : s6 = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s5 c3Inst0 := by rw [h_our5]; rfl
  have h_gmb_6 : s7 = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s6 c3Inst1 := by rw [h_our6]; rfl
  have h_gmb_7 : s8 = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s7 e1Inst2 := by rw [h_our7]; rfl
  have h_gmb_8 : s9 = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s8 e1Inst3 := by rw [h_our8]; rfl
  have h_gmb_9 : s10 = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s9 inst_li_a0_0 := by rw [h_our9]; rfl
  have h_gmb_10 : s11 = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s10 inst_jr_ra := by rw [h_our10]; rfl
  have h_gmb_11 : s12 = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s11 c2Inst5 := by rw [h_our11]; rfl
  have h_gmb_12 : s13 = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s12 c2Inst6 := by rw [h_our12]; rfl
  have h_gmb_13 : fCpu = Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.cpuStep s13 inst_jr_ra := by
    rw [hf_def]; rfl
  have hWalkC2_gmb : ∀ d mEnd sEnd evsRest,
      Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
      Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest) := by
    intro d mEnd sEnd evsRest hrest
    exact .step rfl rfl hs0 h_gmb_0 hA1'
      (.step rfl rfl hs1 h_gmb_1 hA2'
        (.step rfl rfl hs2 h_gmb_2 hA3'
          (.step rfl rfl hs3 h_gmb_3 hA4'
            (.call rfl hs4 h_gmb_4 hA5'
              (.step rfl rfl hs5 h_gmb_5 hA6'
                (.step rfl rfl hs6 h_gmb_6 hA7'
                  (.step rfl rfl hs7 h_gmb_7 hA8'
                    (.step rfl rfl hs8 h_gmb_8 hA9'
                      (.step rfl rfl hs9 h_gmb_9 hA10'
                        (.ret rfl hs10 h_gmb_10 hA11'
                          (.step rfl rfl hs11 h_gmb_11 hA12'
                            (.step rfl rfl hs12 h_gmb_12 hA13'
                              (.ret rfl hs13 h_gmb_13 hAF' hrest)))))))))))))
  have h_ex_0 : s1 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep sIn c2Inst0 := by rw [h_our0]; rfl
  have h_ex_1 : s2 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s1 c2Inst1 := by rw [h_our1]; rfl
  have h_ex_2 : s3 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s2 c2Inst2 := by rw [h_our2]; rfl
  have h_ex_3 : s4 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s3 (inst_auipc hiC3) := by rw [hs4_def]; rfl
  have h_ex_4 : s5 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s4 (inst_jalr loC3) := by rw [h_our4]; rfl
  have h_ex_5 : s6 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s5 c3Inst0 := by rw [h_our5]; rfl
  have h_ex_6 : s7 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s6 c3Inst1 := by rw [h_our6]; rfl
  have h_ex_7 : s8 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s7 e1Inst2 := by rw [h_our7]; rfl
  have h_ex_8 : s9 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s8 e1Inst3 := by rw [h_our8]; rfl
  have h_ex_9 : s10 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s9 inst_li_a0_0 := by rw [h_our9]; rfl
  have h_ex_10 : s11 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s10 inst_jr_ra := by rw [h_our10]; rfl
  have h_ex_11 : s12 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s11 c2Inst5 := by rw [h_our11]; rfl
  have h_ex_12 : s13 = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s12 c2Inst6 := by rw [h_our12]; rfl
  have h_ex_13 : fCpu = Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep s13 inst_jr_ra := by
    rw [hf_def]; rfl
  have hWalkC2_exec : ∀ d mEnd sEnd evsRest,
      Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
      Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest) := by
    intro d mEnd sEnd evsRest hrest
    exact .step rfl rfl hs0 h_ex_0 hA1'
      (.step rfl rfl hs1 h_ex_1 hA2'
        (.step rfl rfl hs2 h_ex_2 hA3'
          (.step rfl rfl hs3 h_ex_3 hA4'
            (.call rfl hs4 h_ex_4 hA5'
              (.step rfl rfl hs5 h_ex_5 hA6'
                (.step rfl rfl hs6 h_ex_6 hA7'
                  (.step rfl rfl hs7 h_ex_7 hA8'
                    (.step rfl rfl hs8 h_ex_8 hA9'
                      (.step rfl rfl hs9 h_ex_9 hA10'
                        (.ret rfl hs10 h_ex_10 hA11'
                          (.step rfl rfl hs11 h_ex_11 hA12'
                            (.step rfl rfl hs12 h_ex_12 hA13'
                              (.ret rfl hs13 h_ex_13 hAF' hrest)))))))))))))
  have hBoolEq : HasCompoundingWithdrawalCredential.hasCompoundingBool sIn.mem a2 =
      HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ := by
    rw [HasCompoundingWithdrawalCredential.hasCompoundingBool_eq,
      HasCompoundingWithdrawalCredential.hasCompoundingBool_eq, hNonStk _ hVal48NotStk]
  have hOut : HoldsU64 fCpu.mem tmpOut (if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ then 1 else 0) := by
    have hu := hMatch2.result.2
    dsimp only [HasCompoundingWithdrawalCredential.spec, HasCompoundingWithdrawalCredential.result, project] at hu
    rwa [hBoolEq] at hu
  have hUnch : ∀ p, ¬Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 16#64).toNat 16 p → fCpu.mem p = sIn.mem p := by
    intro p hnw1 hnw2; rw [hf_def, cpu_with_pc_mem, hMem13_eq, hMem9_outside p hnw1, hMem2_outside p hnw2]
  have hNonStkF : ∀ p, ¬stack e p → fCpu.mem p = m p := fun p hns => by
    rw [hf_def, cpu_with_pc_mem, hMem13_eq]; exact hNonStk9 p hns
  have hPcF : fCpu.pc = retPc := by rw [hf_def]; dsimp only; exact hRa13
  have hSpF : fCpu.reg 2#5 = sIn.reg 2#5 := by rw [hf_def, cpu_with_pc_reg]; exact hSp13
  have hA0F : fCpu.reg 10#5 = 0#64 := by rw [hf_def, cpu_with_pc_reg]; exact hA0_13
  have hPresF : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r) := by
    intro r hr
    by_cases hne2 : r = 2
    · subst hne2; exact hSpF
    · obtain ⟨hn0, hn1, _, _, _, hn10, _, hn12, _⟩ := lp64d_preserved_ne r hr hne2
      have hn2 := lp64d_preserved_ne2 r hr hne2
      rw [hf_def, cpu_with_pc_reg]
      rw [hs13_def, cpuPut_reg_ne _ hn0 hn2, cpuAdvance_reg,
        hs12_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg,
        hs11_def, cpu_with_pc_reg,
        hs10_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg,
        hs9_def, cpu_with_mem_reg, cpuAdvance_reg,
        hs8_def, cpuPut_reg_ne _ hn0 hn12, cpuAdvance_reg,
        hs7_def, cpuPut_reg_ne _ hn0 hn12, cpuAdvance_reg,
        hs6_def, cpuPut_reg_ne _ hn0 hn12, cpuAdvance_reg,
        hs5_def, cpu_with_pc_reg, cpuPut_reg_ne _ hn0 hn1,
        hs4_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg,
        hs3_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg,
        hs2_def, cpu_with_mem_reg, cpuAdvance_reg,
        hs1_def, cpuPut_reg_ne _ hn0 hn2, cpuAdvance_reg]
  have hStkLe : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hSpSub'
    · simpa [mkEvent, hSp1] using hSpSub128
    · simpa [mkEvent, hSp2] using hSpSub128
    · simpa [mkEvent, hSp3] using hSpSub128
    · simpa [mkEvent, hSp4] using hSpSub128
    · simpa [mkEvent, hSp5] using hSpSub128
    · simpa [mkEvent, hSp6] using hSpSub128
    · simpa [mkEvent, hSp7] using hSpSub128
    · simpa [mkEvent, hSp8] using hSpSub128
    · simpa [mkEvent, hSp9] using hSpSub128
    · simpa [mkEvent, hSp10] using hSpSub128
    · simpa [mkEvent, hSp11] using hSpSub128
    · simpa [mkEvent, hSp12] using hSpSub128
    · simpa [mkEvent, hSp13] using hSpSub'
  have hStkHit : ∃ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat = (e.cpu.reg 2#5 - (sIn.reg 2#5 - 16#64)).toNat :=
    ⟨mkEvent s1 c2Inst1, by simp [evs], by simp [mkEvent, hSp1]⟩
  have hda0 : dataAccessesAt sIn c2Inst0 = [] := rfl
  have hda1 : dataAccessesAt s1 c2Inst1 = [{ write := true, address := s1.reg 2#5, bytes := 8 }] := rfl
  have hda2 : dataAccessesAt s2 c2Inst2 = [] := rfl
  have hda3 : dataAccessesAt s3 (inst_auipc hiC3) = [] := rfl
  have hda4 : dataAccessesAt s4 (inst_jalr loC3) = [] := rfl
  have hda5 : dataAccessesAt s5 c3Inst0 = [{ write := false, address := s5.reg 10#5, bytes := 1 }] := rfl
  have hda6 : dataAccessesAt s6 c3Inst1 = [] := rfl
  have hda7 : dataAccessesAt s7 e1Inst2 = [] := rfl
  have hda8 : dataAccessesAt s8 e1Inst3 = [{ write := true, address := s8.reg 11#5, bytes := 8 }] := rfl
  have hda9 : dataAccessesAt s9 inst_li_a0_0 = [] := rfl
  have hda10 : dataAccessesAt s10 inst_jr_ra = [] := rfl
  have hda11 : dataAccessesAt s11 c2Inst5 = [{ write := false, address := s11.reg 2#5, bytes := 8 }] := rfl
  have hda12 : dataAccessesAt s12 c2Inst6 = [] := rfl
  have hda13 : dataAccessesAt s13 inst_jr_ra = [] := rfl
  have hReads : dataBytes e false evs =
      (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) := by
    have h48eq : s5.reg 10#5 = addr (a.validator + 48) := hA0_5
    have hStk11 : ∀ k < 8, stack e (s11.reg 2#5 + BitVec.ofNat 64 k) := by
      intro k hk; apply hSpFrame; rw [hSp11]
      unfold Within; rw [BitVec.toNat_add, hSp16_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    have hF11 : ((List.range 8).map (fun k => s11.reg 2#5 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]; intro p hp; simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩; simp [hStk11 k hk]
    dsimp only [evs, dataBytes, mkEvent]
    rw [hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, hda8, hda9, hda10, hda11, hda12, hda13, h48eq]
    by_cases him : image e (addr (a.validator + 48)) <;>
      simp [DataAccess.addresses, hF11, him, hVal48NotStk]
  have hWrites : dataBytes e true evs = [] := by
    have hStk1 : ∀ k < 8, stack e (s1.reg 2#5 + BitVec.ofNat 64 k) := by
      intro k hk; apply hSpFrame; rw [hSp1]
      unfold Within; rw [BitVec.toNat_add, hSp16_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    have hF1 : ((List.range 8).map (fun k => s1.reg 2#5 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]; intro p hp; simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩; simp [hStk1 k hk]
    have hTmpFilt : ∀ k < 8, stack e (s8.reg 11#5 + BitVec.ofNat 64 k) := by
      intro k hk; apply hTmpSub; rw [hA1_8]
      exact SailData.Mem.addr_within_sub hTmpFit (off := 0) (by omega) hk
    have hF8 : ((List.range 8).map (fun k => s8.reg 11#5 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]; intro p hp; simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩; simp [hTmpFilt k hk]
    dsimp only [evs, dataBytes, mkEvent]
    rw [hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, hda8, hda9, hda10, hda11, hda12, hda13]
    simp [DataAccess.addresses, hF1, hF8]
  have hCalls : calls e evs = [e.calleeName c3Base] := by
    have hTc3 : Sail.BitVec.update (s4.reg 1#5 + loC3.signExtend 64) 0 0#1 = c3Base := by
      rw [sail_update_even _ hTarget4Mod, hRa4_add]
    dsimp only [evs, calls, mkEvent, targetAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
    simp only [List.filterMap_cons, List.filterMap_nil, Option.map_none, Option.map_some, hTc3]
  exact ⟨fSail, fCpu, evs, hWalkC2, hWalkC2_gmb, hWalkC2_exec, hBF, hAF', rfl, hStkLe, hStkHit,
    hPcF, hSpF, hA0F, hPresF, hOut, hUnch, hNonStkF, hReads, hWrites, hCalls⟩


/-! ## Callee Phase 3: `lantern_get_max_effective_balance` (`gmb`, 31 or 34 steps) -/

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem signExtend_20_12 :
    ((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64 + (0xd65#12 : BitVec 12).signExtend 64 = 0x1dcd65#64 := by
  decide

private theorem val_comp_shift : (0x1dcd65#64 : BitVec 64) <<< 20 = 2048000000000#64 := by decide
private theorem val_noncomp_shift : (0x1dcd65#64 : BitVec 64) <<< 14 = 32000000000#64 := by decide

private theorem step_c_slli_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (textLen : Nat)
    (off : Nat) (hoff : off + 2 ≤ textLen) (hoff2 : off % 2 = 0)
    (shamt : BitVec 6) (hw16val : BitVec 16) (inst : instruction) (rd : Reg)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx rd, .Regidx rd, .SLLI))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (s.reg rd <<< shamt.toNat))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base textLen) (hBase2 : base.toNat % 2 = 0)
    (hSpan2 : canReadSpan canRead s.pc 2 = true)
    (hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4)
    (hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hexec := exec_SHIFTIOP (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) shamt rd rd .SLLI
  dsimp only at hexec
  exact step_c_gpr_expanded m s base textLen off hoff hoff2 hw16val inst
    (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx rd, .Regidx rd, .SLLI)))
    rd (s.reg rd <<< shamt.toNat) hdec hw16 hrvc hexpand hexec hCpuStep
    hBoard hAgree hPlaced hBase2 hSpan2 hWin4 hSpan4 hPc

set_option maxHeartbeats 1500000 in
private theorem eval_gmb_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (gmbBase retPc : Addr) (hiC2 : BitVec 20) (loC2 : BitVec 12)
    (tmpOut : Nat) (spGmb : Addr)
    (_hCR : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hGmbWin : RAMWindow gmbBase 52) (hGmbAlign : gmbBase.toNat % 4 = 0)
    (hGmbProps : ∀ p, Within gmbBase.toNat 52 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hMemInitGmb : ∀ i < 52, e.cpu.mem (gmbBase + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hiC2 loC2 i)
    (hTmpSub : ∀ p, Within tmpOut 8 p → stack e p)
    (hTmpAlign : tmpOut % 8 = 0) (hTmpFit : Fits tmpOut 8)
    (hTmpNotInFrame : ∀ p, Within tmpOut 8 p → ¬Within spGmb.toNat 32 p)
    (hSpSub : (e.cpu.reg 2#5).toNat - spGmb.toNat ≤ 112)
    (hSp32Le : spGmb.toNat + 32 ≤ (e.cpu.reg 2#5).toNat)
    (hSpFrame : ∀ p, Within spGmb.toNat 32 p → stack e p)
    (hSpRAM : 0x80000000 ≤ spGmb.toNat ∧ spGmb.toNat + 32 ≤ 0x100000000)
    (hSpAlign : spGmb.toNat % 16 = 0)
    (hRaMod : retPc.toNat % 2 = 0)
    (mM : SailMachine) (sM : CPU)
    (hBM : ScalarBoard mM) (hAM : StateAgrees e.canRead mM sM)
    (hPcM : sM.pc = gmbBase + BitVec.ofNat 64 40)
    (hSpM : sM.reg 2#5 = spGmb)
    (hA3M : sM.reg 13#5 = BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator))
    (hMemOutM : ∀ j < 8, sM.mem (spGmb + BitVec.ofNat 64 j) = (addr tmpOut).extractLsb' (8 * j) 8)
    (hMemRaM : ∀ j < 8, sM.mem (spGmb + 16#64 + BitVec.ofNat 64 j) = retPc.extractLsb' (8 * j) 8)
    (hNonStkM : ∀ p, ¬stack e p → sM.mem p = m p) :
    ∃ (fSail : SailMachine) (fCpu : CPU) (evs : List Event),
      (∀ d mEnd sEnd evsRest,
        SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
        SailDWalk e.canRead (d + 1) mM sM mEnd sEnd (evs ++ evsRest)) ∧
      ScalarBoard fSail ∧ StateAgrees e.canRead fSail fCpu ∧
      evs.length = 6 ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
      fCpu.pc = retPc ∧
      fCpu.reg 2#5 = spGmb + 32#64 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fCpu.reg (BitVec.ofNat 5 r) = sM.reg (BitVec.ofNat 5 r)) ∧
      HoldsU64 fCpu.mem tmpOut (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) ∧
      (∀ p, ¬Within tmpOut 8 p → fCpu.mem p = sM.mem p) ∧
      (∀ p, ¬stack e p → fCpu.mem p = m p) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] := by
  have hGmbImgRead : ∀ p, Within gmbBase.toNat 52 p → e.canRead p 1 = true := fun p hp => (hGmbProps p hp).1
  have hGmbBase2 : gmbBase.toNat % 2 = 0 := by omega
  have hMemGmb : ∀ {s : CPU}, (∀ p, ¬stack e p → s.mem p = m p) →
      ∀ i < 52, s.mem (gmbBase + BitVec.ofNat 64 i) =
        Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hiC2 loC2 i := by
    intro s hns i hi
    have hgw : Within gmbBase.toNat 52 (gmbBase + BitVec.ofNat 64 i) := by
      unfold Within; have hnw := hGmbWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hns _ (hGmbProps _ hgw).2.1]
    exact (hadmBase.memory _).symm.trans (hMemInitGmb i hi)
  have hSpSub128 : (e.cpu.reg 2#5 - spGmb).toNat ≤ 128 := by
    have hle : spGmb ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by omega)
    rw [BitVec.toNat_sub_of_le hle]; omega
  have hSp32_nat : (spGmb + 32#64).toNat = spGmb.toNat + 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hSp16_nat : (spGmb + 16#64).toNat = spGmb.toNat + 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hSpAdd32Sub : (e.cpu.reg 2#5 - (spGmb + 32#64)).toNat ≤ 128 := by
    have hle : spGmb + 32#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [hSp32_nat]; omega)
    rw [BitVec.toNat_sub_of_le hle, hSp32_nat]; omega
  have hSpFrameSub : ∀ {off len : Nat}, off + len ≤ 32 →
      ∀ p, Within (spGmb.toNat + off) len p → stack e p := by
    intro off len hle p hp; apply hSpFrame
    unfold Within at hp ⊢; omega
  -- Step +40: c.ldsp a1, 0(sp) (gmbInst12 = 0x6582)
  have hWin4_0 : is_aligned_vaddr (.Virtaddr sM.pc) 4 = true → RAMWindow sM.pc 4 := fun _ => by
    simpa only [← hPcM] using hGmbWin.offset (k := 40) (size := 4) (by decide)
  have hSpan2_0 : canReadSpan e.canRead sM.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPcM, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 40 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_0 : is_aligned_vaddr (.Virtaddr sM.pc) 4 = true → canReadSpan e.canRead sM.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPcM, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 40 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_0 : readValue sM.mem sM.pc 2 = 0x6582#16 := by
    rw [hPcM, read16_gmb sM gmbBase hiC2 loC2 40 (by decide) (hMemGmb hNonStkM)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  have hSpanSp0 : canReadSpan e.canRead (sM.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSpM]
    apply canReadSpan_of; intro j hj
    exact (hadmBase.stackPerm _ (hSpFrameSub (off := 0) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega))).1
  have hWinSp0 : RAMWindow (sM.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSpM]
    unfold RAMWindow; omega
  have hAlignSp0 : (sM.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSpM]; omega
  have hcpu0 : cpuStep sM gmbInst12 = cpuPut (cpuAdvance sM 2) 11#5 (read64Mem sM.mem (sM.reg 2#5 + (0#12 : BitVec 12).signExtend 64)) := by
    simp [cpuStep, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl]
  obtain ⟨m1, hs0, hB1, hA1⟩ :=
    step_c_ldsp_gen mM sM gmbBase 52 40 (by decide) (by decide) 0x6582#16 gmbInst12 11#5 0#12
      (gmbDec12 mM hBM) hw16_0 (by decide) rfl hcpu0
      hBM hAM hGmbWin hGmbBase2 hSpan2_0 hWin4_0 hSpan4_0 hPcM hWinSp0 hAlignSp0 hSpanSp0
  obtain ⟨s1, h_our0⟩ : ∃ s1, s1 = cpuStep sM gmbInst12 := ⟨_, rfl⟩
  have hA1' : StateAgrees e.canRead m1 s1 := by rwa [← h_our0] at hA1
  have hs1_def : s1 = cpuPut (cpuAdvance sM 2) 11#5 (read64Mem sM.mem (sM.reg 2#5)) := by
    rw [h_our0]; rfl
  have hPc1 : s1.pc = gmbBase + BitVec.ofNat 64 42 := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPcM, BitVec.add_assoc]; rfl
  have hSp1 : s1.reg 2#5 = spGmb := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSpM
  have hA1_1 : s1.reg 11#5 = addr tmpOut := by
    rw [hs1_def, cpuPut_reg]; simp only [show (11#5 = 0) = False from by decide, ↓reduceIte, hSpM]
    exact read64Mem_of_bytes (fun j hj => hMemOutM j hj)
  have hA3_1 : s1.reg 13#5 = BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) := by
    rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA3M
  have hMem1_eq : s1.mem = sM.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk1 : ∀ p, ¬stack e p → s1.mem p = m p := fun p hp => hMem1_eq ▸ hNonStkM p hp
  -- Step +42: c.sd a3, 0(a1) (gmbInst13 = 0xe194)
  have hWin4_1 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → RAMWindow s1.pc 4 := fun h => by
    have hm4 : s1.pc.toNat % 4 = 0 := mod4_of_aligned4 s1.pc h
    have hnw := hGmbWin.noWrap
    rw [hPc1, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 42 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hSpan2_1 : canReadSpan e.canRead s1.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc1, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 42 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_1 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan e.canRead s1.pc 4 = true := fun h => by
    have hm4 : s1.pc.toNat % 4 = 0 := mod4_of_aligned4 s1.pc h
    have hnw := hGmbWin.noWrap
    rw [hPc1, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 42 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hw16_1 : readValue s1.mem s1.pc 2 = 0xe194#16 := by
    rw [hPc1, read16_gmb s1 gmbBase hiC2 loC2 42 (by decide) (hMemGmb hNonStk1)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  have hTmpWin1 : RAMWindow (s1.reg 11#5) 8 := by
    have ha0 : (addr tmpOut).toNat = tmpOut := by
      dsimp only [addr]; rw [BitVec.toNat_ofNat, show tmpOut % 2 ^ 64 = tmpOut from Nat.mod_eq_of_lt (by unfold Fits at hTmpFit; omega)]
    have ha7 : (addr (tmpOut + 7)).toNat = tmpOut + 7 := by
      dsimp only [addr]; rw [BitVec.toNat_ofNat, show (tmpOut + 7) % 2 ^ 64 = tmpOut + 7 from Nat.mod_eq_of_lt (by unfold Fits at hTmpFit; omega)]
    rw [hA1_1]; unfold RAMWindow; rw [ha0]
    have h0 := hTmpSub (addr tmpOut) (by unfold Within; rw [ha0]; omega)
    have h7 := hTmpSub (addr (tmpOut + 7)) (by unfold Within; rw [ha7]; omega)
    unfold stack at h0 h7; rw [ha0] at h0; rw [ha7] at h7
    have hsr := hadmBase.stackRAM
    have hsb : spec.stackBound .riscv64 m a = 128 := rfl
    rw [hsb] at hsr
    have heqb : e.bound = 128 := by simpa [spec] using hadmBase.stackBound
    omega
  have hTmpAlign1 : (s1.reg 11#5).toNat % 8 = 0 := by
    rw [hA1_1]; dsimp only [addr]; rw [BitVec.toNat_ofNat, show tmpOut % 2 ^ 64 = tmpOut from Nat.mod_eq_of_lt (by unfold Fits at hTmpFit; omega)]; exact hTmpAlign
  obtain ⟨m2, hs1, hB2, hA2⟩ :=
    step_c_sd_gen m1 s1 gmbBase 52 42 (by decide) (by decide) 0xe194#16 gmbInst13 13#5
      (gmbDec13 m1 hB1) hw16_1 (by decide) rfl rfl hB1 hA1' hGmbWin hGmbBase2 hSpan2_1 hWin4_1 hSpan4_1 hPc1
      hTmpWin1 hTmpAlign1
  obtain ⟨s2, h_our1⟩ : ∃ s2, s2 = cpuStep s1 gmbInst13 := ⟨_, rfl⟩
  have hA2' : StateAgrees e.canRead m2 s2 := by rwa [← h_our1] at hA2
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 11#5) (s1.reg 13#5) } := by
    rw [h_our1]; rfl
  have hPc2 : s2.pc = gmbBase + BitVec.ofNat 64 44 := by
    rw [hs2_def, cpuAdvance_pc, hPc1, BitVec.add_assoc]; rfl
  have hSp2 : s2.reg 2#5 = spGmb := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp1
  have hMem2_outside : ∀ p, ¬Within tmpOut 8 p → s2.mem p = sM.mem p := fun p hnw => by
    rw [hs2_def]; dsimp only; rw [hA1_1, store64Mem_outside _ _ _ hTmpFit p hnw, hMem1_eq]
  have hNonStk2 : ∀ p, ¬stack e p → s2.mem p = m p := fun p hns => by
    rw [hMem2_outside p (fun hw => hns (hTmpSub p hw)), hNonStkM p hns]
  have hMem2_holds : HoldsU64 s2.mem tmpOut (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) := by
    rw [hs2_def]; dsimp only; rw [hA1_1, hA3_1]
    have hlt := GetMaxEffectiveBalance.maxEffectiveBalance_lt a.preset m a.validator
    have htn : (BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator)).toNat =
        GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact ⟨hlt, (SailData.Mem.u64At_store64Mem s1.mem tmpOut _ hTmpFit).trans htn⟩
  -- Step +44: c.li a0, 0 (inst_li_a0_0 = 0x4501)
  have hWin4_2 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → RAMWindow s2.pc 4 := fun _ => by
    simpa only [← hPc2] using hGmbWin.offset (k := 44) (size := 4) (by decide)
  have hSpan2_2 : canReadSpan e.canRead s2.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc2, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 44 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_2 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan e.canRead s2.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc2, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 44 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_2 : readValue s2.mem s2.pc 2 = 0x4501#16 := by
    rw [hPc2, read16_gmb s2 gmbBase hiC2 loC2 44 (by decide) (hMemGmb hNonStk2)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  have hexec2 : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))).run
      (setNextPC m2 (cpuAdvance s2 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m2 (cpuAdvance s2 2).pc) 10#5 0#64) := by
    have h := exec_ITYPE (setNextPC m2 (cpuAdvance s2 2).pc) s2 (hA2'.regs.next _) 0#12 0#5 10#5 .ADDI
    dsimp only at h
    simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl,
      show CPU.reg s2 0#5 = 0#64 from by simp [CPU.reg]] using h
  obtain ⟨m3, hs2, hB3, hA3⟩ :=
    step_c_gpr_expanded m2 s2 gmbBase 52 44 (by decide) (by decide) 0x4501#16 inst_li_a0_0
      (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
      10#5 0#64 (dec_li_a0_0 m2 hB2) hw16_2 (by decide) rfl hexec2 rfl
      hB2 hA2' hGmbWin hGmbBase2 hSpan2_2 hWin4_2 hSpan4_2 hPc2
  obtain ⟨s3, h_our2⟩ : ∃ s3, s3 = cpuStep s2 inst_li_a0_0 := ⟨_, rfl⟩
  have hA3' : StateAgrees e.canRead m3 s3 := by rwa [← h_our2] at hA3
  have hs3_def : s3 = cpuPut (cpuAdvance s2 2) 10#5 0#64 := by rw [h_our2]; exact cpuStep_li_a0_0 s2
  have hPc3 : s3.pc = gmbBase + BitVec.ofNat 64 46 := by
    rw [hs3_def, cpuPut_pc, cpuAdvance_pc, hPc2, BitVec.add_assoc]; rfl
  have hSp3 : s3.reg 2#5 = spGmb := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp2
  have hA0_3 : s3.reg 10#5 = 0#64 := by rw [hs3_def, cpuPut_reg]; rfl
  have hMem3_eq : s3.mem = s2.mem := by rw [hs3_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk3 : ∀ p, ¬stack e p → s3.mem p = m p := fun p hp => hMem3_eq ▸ hNonStk2 p hp
  -- Step +46: c.ldsp ra, 16(sp) (gmbInst15 = 0x60c2)
  have hWin4_3 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → RAMWindow s3.pc 4 := fun h => by
    have hm4 : s3.pc.toNat % 4 = 0 := mod4_of_aligned4 s3.pc h
    have hnw := hGmbWin.noWrap
    rw [hPc3, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 46 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hSpan2_3 : canReadSpan e.canRead s3.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc3, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 46 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_3 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan e.canRead s3.pc 4 = true := fun h => by
    have hm4 : s3.pc.toNat % 4 = 0 := mod4_of_aligned4 s3.pc h
    have hnw := hGmbWin.noWrap
    rw [hPc3, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 46 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hw16_3 : readValue s3.mem s3.pc 2 = 0x60c2#16 := by
    rw [hPc3, read16_gmb s3 gmbBase hiC2 loC2 46 (by decide) (hMemGmb hNonStk3)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  have hSpanSp3 : canReadSpan e.canRead (s3.reg 2#5 + (16#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hSp3]
    apply canReadSpan_of; intro j hj
    exact (hadmBase.stackPerm _ (hSpFrameSub (off := 16) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add, hSp16_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega))).1
  have hWinSp3 : RAMWindow (s3.reg 2#5 + (16#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hSp3]
    unfold RAMWindow; rw [hSp16_nat]; omega
  have hAlignSp3 : (s3.reg 2#5 + (16#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hSp3, hSp16_nat]; omega
  have hcpu3 : cpuStep s3 gmbInst15 = cpuPut (cpuAdvance s3 2) 1#5 (read64Mem s3.mem (s3.reg 2#5 + (16#12 : BitVec 12).signExtend 64)) := by
    simp [cpuStep, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl]
  obtain ⟨m4, hs3, hB4, hA4⟩ :=
    step_c_ldsp_gen m3 s3 gmbBase 52 46 (by decide) (by decide) 0x60c2#16 gmbInst15 1#5 16#12
      (gmbDec15 m3 hB3) hw16_3 (by decide) rfl hcpu3
      hB3 hA3' hGmbWin hGmbBase2 hSpan2_3 hWin4_3 hSpan4_3 hPc3 hWinSp3 hAlignSp3 hSpanSp3
  obtain ⟨s4, h_our3⟩ : ∃ s4, s4 = cpuStep s3 gmbInst15 := ⟨_, rfl⟩
  have hA4' : StateAgrees e.canRead m4 s4 := by rwa [← h_our3] at hA4
  have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 1#5 (read64Mem s3.mem (s3.reg 2#5 + 16#64)) := by
    rw [h_our3]; rfl
  have hPc4 : s4.pc = gmbBase + BitVec.ofNat 64 48 := by
    rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hPc3, BitVec.add_assoc]; rfl
  have hSp4 : s4.reg 2#5 = spGmb := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp3
  have hA0_4 : s4.reg 10#5 = 0#64 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_3
  have hRa4 : s4.reg 1#5 = retPc := by
    rw [hs4_def, cpuPut_reg]; simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, hSp3]
    apply read64Mem_of_bytes; intro j hj
    rw [hMem3_eq, hMem2_outside _ (fun hw => hTmpNotInFrame _ hw (by
      unfold Within; rw [BitVec.toNat_add, hSp16_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega))]
    exact hMemRaM j hj
  have hMem4_eq : s4.mem = s2.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hMem3_eq]
  have hNonStk4 : ∀ p, ¬stack e p → s4.mem p = m p := fun p hp => hMem4_eq ▸ hNonStk2 p hp
  -- Step +48: c.addi16sp 32 (gmbInst16 = 0x6105)
  have hWin4_4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → RAMWindow s4.pc 4 := fun _ => by
    simpa only [← hPc4] using hGmbWin.offset (k := 48) (size := 4) (by decide)
  have hSpan2_4 : canReadSpan e.canRead s4.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc4, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → canReadSpan e.canRead s4.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc4, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_4 : readValue s4.mem s4.pc 2 = 0x6105#16 := by
    rw [hPc4, read16_gmb s4 gmbBase hiC2 loC2 48 (by decide) (hMemGmb hNonStk4)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  have hexec4 : (executeSupported (.Make_instruction_I (.ITYPE ((2#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI)))).run
      (setNextPC m4 (cpuAdvance s4 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m4 (cpuAdvance s4 2).pc) 2#5
        (s4.reg 2#5 + (((2#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))) := by
    have h := exec_ITYPE (setNextPC m4 (cpuAdvance s4 2).pc) s4 (hA4'.regs.next _)
      ((2#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
    dsimp only at h; exact h
  obtain ⟨m5, hs4, hB5, hA5⟩ :=
    step_c_gpr_expanded m4 s4 gmbBase 52 48 (by decide) (by decide) 0x6105#16 gmbInst16
      (.Make_instruction_I (.ITYPE ((2#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI)))
      2#5 (s4.reg 2#5 + (((2#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))
      (gmbDec16 m4 hB4) hw16_4 (by decide) rfl hexec4 rfl
      hB4 hA4' hGmbWin hGmbBase2 hSpan2_4 hWin4_4 hSpan4_4 hPc4
  obtain ⟨s5, h_our4⟩ : ∃ s5, s5 = cpuStep s4 gmbInst16 := ⟨_, rfl⟩
  have hA5' : StateAgrees e.canRead m5 s5 := by rwa [← h_our4] at hA5
  have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 2#5 (s4.reg 2#5 + 32#64) := by
    rw [h_our4]; rfl
  have hPc5 : s5.pc = gmbBase + BitVec.ofNat 64 50 := by
    rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hPc4, BitVec.add_assoc]; rfl
  have hSp5 : s5.reg 2#5 = spGmb + 32#64 := by
    rw [hs5_def, cpuPut_reg]; simp only [show (2#5 = 0) = False from by decide, ↓reduceIte, hSp4]
  have hA0_5 : s5.reg 10#5 = 0#64 := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_4
  have hRa5 : s5.reg 1#5 = retPc := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRa4
  have hMem5_eq : s5.mem = s2.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hMem4_eq]
  have hNonStk5 : ∀ p, ¬stack e p → s5.mem p = m p := fun p hp => hMem5_eq ▸ hNonStk2 p hp
  -- Step +50: c.jr ra (inst_jr_ra = 0x8082)
  have hWin4_5 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → RAMWindow s5.pc 4 := fun h => by
    have hm4 : s5.pc.toNat % 4 = 0 := mod4_of_aligned4 s5.pc h
    have hnw := hGmbWin.noWrap
    rw [hPc5, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 50 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hSpan2_5 : canReadSpan e.canRead s5.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc5, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 50 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_5 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → canReadSpan e.canRead s5.pc 4 = true := fun h => by
    have hm4 : s5.pc.toNat % 4 = 0 := mod4_of_aligned4 s5.pc h
    have hnw := hGmbWin.noWrap
    rw [hPc5, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 50 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hw16_5 : readValue s5.mem s5.pc 2 = 0x8082#16 := by
    rw [hPc5, read16_gmb s5 gmbBase hiC2 loC2 50 (by decide) (hMemGmb hNonStk5)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  obtain ⟨fSail, hs5, hBF, hAF⟩ :=
    step_c_jr_ra_gen m5 s5 gmbBase 52 50 (by decide) (by decide) hw16_5
      hB5 hA5' hGmbWin hGmbBase2 hSpan2_5 hWin4_5 hSpan4_5 hPc5 (by rw [hRa5]; exact hRaMod)
  obtain ⟨fCpu, hf_def⟩ : ∃ fCpu, fCpu = cpuStep s5 inst_jr_ra := ⟨_, rfl⟩
  have hAF' : StateAgrees e.canRead fSail fCpu := by rwa [← hf_def] at hAF
  have hf_eq : fCpu = { s5 with pc := s5.reg 1#5 } := by rw [hf_def]; exact cpuStep_jr_ra s5
  let evs : List Event :=
    [mkEvent sM gmbInst12, mkEvent s1 gmbInst13, mkEvent s2 inst_li_a0_0,
     mkEvent s3 gmbInst15, mkEvent s4 gmbInst16, mkEvent s5 inst_jr_ra]
  have hWalk : ∀ d mEnd sEnd evsRest,
      SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
      SailDWalk e.canRead (d + 1) mM sM mEnd sEnd (evs ++ evsRest) := fun d mEnd sEnd evsRest hwRest =>
    SailDWalk.step (by decide) (by decide) hs0 h_our0 hA1'
      (SailDWalk.step (by decide) (by decide) hs1 h_our1 hA2'
        (SailDWalk.step (by decide) (by decide) hs2 h_our2 hA3'
          (SailDWalk.step (by decide) (by decide) hs3 h_our3 hA4'
            (SailDWalk.step (by decide) (by decide) hs4 h_our4 hA5'
              (SailDWalk.ret (by decide) hs5 hf_def hAF' hwRest)))))
  have hPcF : fCpu.pc = retPc := by rw [hf_eq]; dsimp only; exact hRa5
  have hSpF : fCpu.reg 2#5 = spGmb + 32#64 := by rw [hf_eq, cpu_with_pc_reg]; exact hSp5
  have hA0F : fCpu.reg 10#5 = 0#64 := by rw [hf_eq, cpu_with_pc_reg]; exact hA0_5
  have hPresF : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fCpu.reg (BitVec.ofNat 5 r) = sM.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    obtain ⟨hn0, hn1, _, _, _, hn10, hn11, _, _⟩ := lp64d_preserved_ne r hr hne2
    have hn2 := lp64d_preserved_ne2 r hr hne2
    rw [hf_eq, cpu_with_pc_reg,
      hs5_def, cpuPut_reg_ne _ hn0 hn2, cpuAdvance_reg,
      hs4_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg,
      hs3_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg,
      hs2_def, cpu_with_mem_reg, cpuAdvance_reg,
      hs1_def, cpuPut_reg_ne _ hn0 hn11, cpuAdvance_reg]
  have hMemF_eq : fCpu.mem = s2.mem := by rw [hf_eq, cpu_with_pc_mem, hMem5_eq]
  have hOutF : HoldsU64 fCpu.mem tmpOut (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) := by
    rw [hMemF_eq]; exact hMem2_holds
  have hUnchF : ∀ p, ¬Within tmpOut 8 p → fCpu.mem p = sM.mem p := fun p hp => by
    rw [hMemF_eq]; exact hMem2_outside p hp
  have hNonStkF : ∀ p, ¬stack e p → fCpu.mem p = m p := fun p hp => by
    rw [hMemF_eq]; exact hNonStk2 p hp
  have hStkLe : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
    intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [mkEvent, hSpM] using hSpSub128
    · simpa [mkEvent, hSp1] using hSpSub128
    · simpa [mkEvent, hSp2] using hSpSub128
    · simpa [mkEvent, hSp3] using hSpSub128
    · simpa [mkEvent, hSp4] using hSpSub128
    · simpa [mkEvent, hSp5] using hSpAdd32Sub
  have hda0 : dataAccessesAt sM gmbInst12 = [{ write := false, address := sM.reg 2#5, bytes := 8 }] := rfl
  have hda1 : dataAccessesAt s1 gmbInst13 = [{ write := true, address := s1.reg 11#5, bytes := 8 }] := rfl
  have hda2 : dataAccessesAt s2 inst_li_a0_0 = [] := rfl
  have hda3 : dataAccessesAt s3 gmbInst15 = [{ write := false, address := s3.reg 2#5 + 16#64, bytes := 8 }] := rfl
  have hda4 : dataAccessesAt s4 gmbInst16 = [] := rfl
  have hda5 : dataAccessesAt s5 inst_jr_ra = [] := rfl
  have hF0 : ((List.range 8).map (fun k => sM.reg 2#5 + BitVec.ofNat 64 k)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    have hst := hSpFrameSub (off := 0) (len := 8) (by omega) (sM.reg 2#5 + BitVec.ofNat 64 k) (by
      rw [hSpM]; unfold Within; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hst]
  have hF3 : ((List.range 8).map (fun k => s3.reg 2#5 + 16#64 + BitVec.ofNat 64 k)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    have hst := hSpFrameSub (off := 16) (len := 8) (by omega) (s3.reg 2#5 + 16#64 + BitVec.ofNat 64 k) (by
      rw [hSp3]; unfold Within; rw [BitVec.toNat_add, hSp16_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hst]
  have hF1 : ((List.range 8).map (fun k => s1.reg 11#5 + BitVec.ofNat 64 k)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    have hst := hTmpSub (s1.reg 11#5 + BitVec.ofNat 64 k)
      (by rw [hA1_1]; exact SailData.Mem.addr_within_sub hTmpFit (off := 0) (by omega) hk)
    simp [hst]
  have hReads : dataBytes e false evs = [] := by
    dsimp only [evs, dataBytes, mkEvent]
    rw [hda0, hda1, hda2, hda3, hda4, hda5]
    simp [DataAccess.addresses, hF0, hF3]
  have hWrites : dataBytes e true evs = [] := by
    dsimp only [evs, dataBytes, mkEvent]
    rw [hda0, hda1, hda2, hda3, hda4, hda5]
    simp [DataAccess.addresses, hF1]
  have hCalls : calls e evs = [] := by
    dsimp only [evs, calls, mkEvent, targetAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
    rfl
  exact ⟨fSail, fCpu, evs, hWalk, hBF, hAF', rfl, hStkLe, hPcF, hSpF, hA0F, hPresF,
    hOutF, hUnchF, hNonStkF, hReads, hWrites, hCalls⟩

set_option maxHeartbeats 1500000 in
private theorem eval_gmb_phase (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (gmbBase c2Base c3Base retPc : Addr)
    (hiC2 hiC3 : BitVec 20) (loC2 loC3 : BitVec 12) (tmpOut : Nat)
    (hCR : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (_hGmbName : e.calleeName gmbBase = "lantern_get_max_effective_balance")
    (_hC2Name : e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential")
    (hC3Name : e.calleeName c3Base = "lantern_is_compounding_withdrawal_credential")
    (hRelocC2 : (gmbBase + 8#64 + (hiC2.signExtend 64 <<< 12)) + loC2.signExtend 64 = c2Base)
    (hRelocC3 : (c2Base + 8#64 + (hiC3.signExtend 64 <<< 12)) + loC3.signExtend 64 = c3Base)
    (hGmbWin : RAMWindow gmbBase 52) (hGmbAlign : gmbBase.toNat % 4 = 0)
    (hGmbProps : ∀ p, Within gmbBase.toNat 52 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hMemInitGmb : ∀ i < 52, e.cpu.mem (gmbBase + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hiC2 loC2 i)
    (hC2Win : RAMWindow c2Base 24) (hC2Align : c2Base.toNat % 4 = 0)
    (hC2Pad22 : e.canRead (c2Base + 22#64) 1 = true)
    (hC2Pad23 : e.canRead (c2Base + 23#64) 1 = true)
    (hC2Props : ∀ p, Within c2Base.toNat 22 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hC2Disj3 : ∀ p, Within c2Base.toNat 24 p → ¬Within c3Base.toNat 16 p)
    (hMemInitC2 : ∀ i < 22, e.cpu.mem (c2Base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hiC3 loC3 i)
    (hC3Win : RAMWindow c3Base 16) (hC3Align : c3Base.toNat % 4 = 0)
    (hC3Props : ∀ p, Within c3Base.toNat 16 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hMemInitC3 : ∀ i < 16, e.cpu.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)
    (hTmpSub : ∀ p, Within tmpOut 8 p → stack e p)
    (hTmpAlign : tmpOut % 8 = 0) (hTmpFit : Fits tmpOut 8)
    (_hTmpApartVal : Apart tmpOut 8 a.validator 128)
    (_hStackBound : e.bound = 128)
    (mIn : SailMachine) (sIn : CPU)
    (hBIn : ScalarBoard mIn) (hAIn : StateAgrees e.canRead mIn sIn)
    (hPcIn : sIn.pc = gmbBase)
    (hRaIn : sIn.reg 1#5 = retPc) (hRaMod : retPc.toNat % 2 = 0)
    (hSpSub : (e.cpu.reg 2#5).toNat - (sIn.reg 2#5).toNat ≤ 80)
    (hSpLe : (sIn.reg 2#5).toNat ≤ (e.cpu.reg 2#5).toNat)
    (hSpFrame : ∀ p, Within (sIn.reg 2#5 - 48#64).toNat 48 p → stack e p)
    (hTmpNotInFrame : ∀ p, Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 48#64).toNat 48 p)
    (hSpRAM : 0x80000000 + 48 ≤ (sIn.reg 2#5).toNat ∧ (sIn.reg 2#5).toNat ≤ 0x100000000)
    (hSpAlign : (sIn.reg 2#5).toNat % 16 = 0)
    (hA0In : sIn.reg 10#5 = addr a.validator) (hA1In : sIn.reg 11#5 = addr tmpOut)
    (hNonStk : ∀ p, ¬stack e p → sIn.mem p = m p) :
    ∃ (fSail : SailMachine) (fCpu : CPU) (evs : List Event),
      (∀ d mEnd sEnd evsRest,
        SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
        SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest)) ∧
      ScalarBoard fSail ∧ StateAgrees e.canRead fSail fCpu ∧
      evs.length = Lantern.RISCV64.lantern_get_max_effective_balance.stepBound m ⟨a.preset, a.validator, 0⟩ ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
      fCpu.pc = retPc ∧
      fCpu.reg 2#5 = sIn.reg 2#5 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r)) ∧
      HoldsU64 fCpu.mem tmpOut (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) ∧
      (∀ p, ¬Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 48#64).toNat 48 p → fCpu.mem p = sIn.mem p) ∧
      (∀ p, ¬stack e p → fCpu.mem p = m p) ∧
      dataBytes e false evs =
        (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ∧
      dataBytes e true evs = [] ∧
      calls e evs = [e.calleeName c2Base, e.calleeName c3Base] := by
  have hGmbImgRead : ∀ p, Within gmbBase.toNat 52 p → e.canRead p 1 = true := fun p hp => (hGmbProps p hp).1
  have hGmbBase2 : gmbBase.toNat % 2 = 0 := by omega
  have hC2Base2 : c2Base.toNat % 2 = 0 := by omega
  have hMemGmb : ∀ {s : CPU}, (∀ p, ¬stack e p → s.mem p = m p) →
      ∀ i < 52, s.mem (gmbBase + BitVec.ofNat 64 i) =
        Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte hiC2 loC2 i := by
    intro s hns i hi
    have hgw : Within gmbBase.toNat 52 (gmbBase + BitVec.ofNat 64 i) := by
      unfold Within; have hnw := hGmbWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hns _ (hGmbProps _ hgw).2.1]
    exact (hadmBase.memory _).symm.trans (hMemInitGmb i hi)
  have h48le : (48#64 : BitVec 64) ≤ sIn.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have h32le : (32#64 : BitVec 64) ≤ sIn.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hSp48_nat : (sIn.reg 2#5 - 48#64).toNat = (sIn.reg 2#5).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le h48le]; rfl
  have hSp32_nat : (sIn.reg 2#5 - 32#64).toNat = (sIn.reg 2#5).toNat - 32 := by
    rw [BitVec.toNat_sub_of_le h32le]; rfl
  have hSp32_16_nat : (sIn.reg 2#5 - 32#64 + 16#64).toNat = (sIn.reg 2#5).toNat - 16 := by
    rw [BitVec.toNat_add, hSp32_nat, BitVec.toNat_ofNat,
      show (16 : Nat) % 2 ^ 64 = 16 from rfl,
      Nat.mod_eq_of_lt (by omega : (sIn.reg 2#5).toNat - 32 + 16 < 2 ^ 64)]
    omega
  have hSp32_sub16 : sIn.reg 2#5 - 32#64 - 16#64 = sIn.reg 2#5 - 48#64 := by
    apply BitVec.eq_of_toNat_eq
    have h16le : (16#64 : BitVec 64) ≤ sIn.reg 2#5 - 32#64 := BitVec.le_def.mpr (by rw [hSp32_nat, BitVec.toNat_ofNat]; omega)
    rw [BitVec.toNat_sub_of_le h16le, hSp32_nat, hSp48_nat, BitVec.toNat_ofNat]; omega
  have hSpSub' : (e.cpu.reg 2#5 - sIn.reg 2#5).toNat ≤ 128 := by
    have hle : sIn.reg 2#5 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr hSpLe
    rw [BitVec.toNat_sub_of_le hle]; omega
  have hSpSub112 : (e.cpu.reg 2#5).toNat - (sIn.reg 2#5 - 32#64).toNat ≤ 112 := by
    rw [hSp32_nat]; omega
  have hSpSub128_32 : (e.cpu.reg 2#5 - (sIn.reg 2#5 - 32#64)).toNat ≤ 128 := by
    have hle : sIn.reg 2#5 - 32#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [hSp32_nat]; omega)
    rw [BitVec.toNat_sub_of_le hle, hSp32_nat]; omega
  have hSpFrameSub : ∀ {off len : Nat}, off + len ≤ 48 →
      ∀ p, Within ((sIn.reg 2#5 - 48#64).toNat + off) len p → stack e p := by
    intro off len hle p hp; apply hSpFrame
    unfold Within at hp ⊢; omega
  have hFrameGmb32 : ∀ p, Within (sIn.reg 2#5 - 32#64).toNat 32 p → stack e p := by
    intro p hp; apply hSpFrameSub (off := 16) (len := 32) (by omega)
    unfold Within at hp ⊢; rw [hSp48_nat]; rw [hSp32_nat] at hp; omega
  have hFrameC2 : ∀ p, Within ((sIn.reg 2#5 - 32#64) - 16#64).toNat 16 p → stack e p := by
    intro p hp; rw [hSp32_sub16] at hp; exact hSpFrameSub (off := 0) (len := 16) (by omega) p hp
  have hSp32_add32 : (sIn.reg 2#5 - 32#64) + 32#64 = sIn.reg 2#5 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hSp32_nat, BitVec.toNat_ofNat,
      show (32 : Nat) % 2 ^ 64 = 32 from rfl,
      Nat.mod_eq_of_lt (by omega : (sIn.reg 2#5).toNat - 32 + 32 < 2 ^ 64)]
    omega
  let c2Out : Nat := (sIn.reg 2#5).toNat - 24
  have hc2Out_fit : Fits c2Out 8 := by unfold Fits; dsimp only [c2Out]; omega
  have hc2Out_align : c2Out % 8 = 0 := by dsimp only [c2Out]; omega
  have hc2Out_addr : addr c2Out = (sIn.reg 2#5 - 32#64) + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [c2Out]; omega),
      BitVec.toNat_add, hSp32_nat, BitVec.toNat_ofNat,
      show (8 : Nat) % 2 ^ 64 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    dsimp only [c2Out]; omega
  have hc2Out_sub : ∀ p, Within c2Out 8 p → stack e p := fun p hp =>
    hSpFrameSub (off := 24) (len := 8) (by omega) p (by
      unfold Within at hp ⊢; rw [hSp48_nat]; dsimp only [c2Out] at hp; omega)
  have hc2Out_notC2Frame : ∀ p, Within c2Out 8 p → ¬Within ((sIn.reg 2#5 - 32#64) - 16#64).toNat 16 p := by
    intro p hp hw; rw [hSp32_sub16] at hw
    unfold Within at hp hw; rw [hSp48_nat] at hw; dsimp only [c2Out] at hp; omega
  have hc2Out_notRaSlot : ∀ p, Within c2Out 8 p → ¬Within (sIn.reg 2#5 - 32#64 + 16#64).toNat 8 p := by
    intro p hp hw; unfold Within at hp hw; rw [hSp32_16_nat] at hw; dsimp only [c2Out] at hp; omega
  have hc2Out_notOutSlot : ∀ p, Within c2Out 8 p → ¬Within (sIn.reg 2#5 - 32#64).toNat 8 p := by
    intro p hp hw; unfold Within at hp hw; rw [hSp32_nat] at hw; dsimp only [c2Out] at hp; omega
  have hc2Out_apartVal : Apart c2Out 8 a.validator 128 := by
    by_cases h1 : c2Out + 8 ≤ a.validator
    · exact Or.inl h1
    · by_cases h2 : a.validator + 128 ≤ c2Out
      · exact Or.inr h2
      · exfalso
        let overlap := max c2Out a.validator
        have hov_c2 : Within c2Out 8 (addr overlap) := by
          unfold Within; dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hc2Out_fit; omega)]
          dsimp only [overlap]; omega
        have hov_val : Within a.validator 128 (addr overlap) := by
          unfold Within; have hvf := hEnt.2.2.1; unfold Fits at hvf
          dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [overlap]; omega)]
          dsimp only [overlap]; omega
        exact (hadmBase.stackApart _ (hc2Out_sub _ hov_c2)).2.1 (Or.inl hov_val)
  -- Step 0: gmb +0 c.addi sp, -32 (0x1101)
  have hWin4_0 : is_aligned_vaddr (.Virtaddr sIn.pc) 4 = true → RAMWindow sIn.pc 4 := fun _ => by
    simpa only [← hPcIn, BitVec.add_zero] using hGmbWin.offset (k := 0) (size := 4) (by decide)
  have hSpan2_0 : canReadSpan e.canRead sIn.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPcIn]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_0 : is_aligned_vaddr (.Virtaddr sIn.pc) 4 = true → canReadSpan e.canRead sIn.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPcIn]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_0 : readValue sIn.mem sIn.pc 2 = 0x1101#16 := by
    rw [show sIn.pc = gmbBase + BitVec.ofNat 64 0 by simpa using hPcIn]
    rw [read16_gmb sIn gmbBase hiC2 loC2 0 (by decide) (hMemGmb hNonStk)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  have hexec0 : (executeSupported (.Make_instruction_I (.ITYPE ((0x20#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI)))).run
      (setNextPC mIn (cpuAdvance sIn 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC mIn (cpuAdvance sIn 2).pc) 2#5
        (sIn.reg 2#5 + (0x20#6 : BitVec 6).signExtend 64)) := by
    have h := exec_ITYPE (setNextPC mIn (cpuAdvance sIn 2).pc) sIn (hAIn.regs.next _)
      ((0x20#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
    dsimp only at h
    rwa [show ((0x20#6 : BitVec 6).signExtend 12).signExtend 64 = (0x20#6 : BitVec 6).signExtend 64 from by decide] at h
  obtain ⟨m1, hs0, hB1, hA1⟩ :=
    step_c_gpr_expanded mIn sIn gmbBase 52 0 (by decide) (by decide) 0x1101#16 gmbInst0
      (.Make_instruction_I (.ITYPE ((0x20#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI)))
      2#5 (sIn.reg 2#5 + (0x20#6 : BitVec 6).signExtend 64)
      (gmbDec0 mIn hBIn) hw16_0 (by decide) rfl hexec0 rfl
      hBIn hAIn hGmbWin hGmbBase2 hSpan2_0 hWin4_0 hSpan4_0 (by simpa using hPcIn)
  obtain ⟨s1, h_our0⟩ : ∃ s1, s1 = cpuStep sIn gmbInst0 := ⟨_, rfl⟩
  have hA1' : StateAgrees e.canRead m1 s1 := by rwa [← h_our0] at hA1
  have hs1_def : s1 = cpuPut (cpuAdvance sIn 2) 2#5 (sIn.reg 2#5 + (0x20#6 : BitVec 6).signExtend 64) := by
    rw [h_our0]; rfl
  have hPc1 : s1.pc = gmbBase + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPcIn]
  have hSp1 : s1.reg 2#5 = sIn.reg 2#5 - 32#64 := by
    rw [hs1_def, cpuPut_reg]; simp only [show (2#5 = 0) = False from by decide, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hSp32_nat,
      show ((0x20#6 : BitVec 6).signExtend 64).toNat = 2 ^ 64 - 32 from by decide]
    omega
  have hRa1 : s1.reg 1#5 = retPc := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRaIn
  have hA0_1 : s1.reg 10#5 = addr a.validator := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0In
  have hA1_1 : s1.reg 11#5 = addr tmpOut := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1In
  have hMem1_eq : s1.mem = sIn.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk1 : ∀ p, ¬stack e p → s1.mem p = m p := fun p hp => hMem1_eq ▸ hNonStk p hp
  -- Step 1: gmb +2 c.sdsp ra, 16(sp) (gmbInst1 = 0xe806)
  have hWin4_1 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → RAMWindow s1.pc 4 := fun h => by
    have hm4 : s1.pc.toNat % 4 = 0 := mod4_of_aligned4 s1.pc h
    have hnw := hGmbWin.noWrap
    rw [hPc1, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hSpan2_1 : canReadSpan e.canRead s1.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc1, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_1 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan e.canRead s1.pc 4 = true := fun h => by
    have hm4 : s1.pc.toNat % 4 = 0 := mod4_of_aligned4 s1.pc h
    have hnw := hGmbWin.noWrap
    rw [hPc1, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hw16_1 : readValue s1.mem s1.pc 2 = 0xe806#16 := by
    rw [hPc1, read16_gmb s1 gmbBase hiC2 loC2 2 (by decide) (hMemGmb hNonStk1)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  have hWin1 : RAMWindow (s1.reg 2#5 + (16#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hSp1]
    unfold RAMWindow; rw [hSp32_16_nat]; omega
  have hAlign1 : (s1.reg 2#5 + (16#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hSp1, hSp32_16_nat]; omega
  have hcpu1 : cpuStep s1 gmbInst1 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + (16#12 : BitVec 12).signExtend 64) (s1.reg 1#5) } := by
    simp [cpuStep, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl]
  obtain ⟨m2, hs1, hB2, hA2⟩ :=
    step_c_sdsp_gen m1 s1 gmbBase 52 2 (by decide) (by decide) 0xe806#16 gmbInst1 1#5 16#12
      (gmbDec1 m1 hB1) hw16_1 (by decide) rfl hcpu1
      hB1 hA1' hGmbWin hGmbBase2 hSpan2_1 hWin4_1 hSpan4_1 hPc1 hWin1 hAlign1
  obtain ⟨s2, h_our1⟩ : ∃ s2, s2 = cpuStep s1 gmbInst1 := ⟨_, rfl⟩
  have hA2' : StateAgrees e.canRead m2 s2 := by rwa [← h_our1] at hA2
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + 16#64) (s1.reg 1#5) } := by
    rw [h_our1]; rfl
  have hPc2 : s2.pc = gmbBase + BitVec.ofNat 64 4 := by
    rw [hs2_def, cpuAdvance_pc, hPc1, BitVec.add_assoc]; rfl
  have hSp2 : s2.reg 2#5 = sIn.reg 2#5 - 32#64 := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp1
  have hA0_2 : s2.reg 10#5 = addr a.validator := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_1
  have hA1_2 : s2.reg 11#5 = addr tmpOut := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA1_1
  have hMem2_ra : ∀ j < 8, s2.mem (sIn.reg 2#5 - 32#64 + 16#64 + BitVec.ofNat 64 j) = retPc.extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs2_def]; dsimp only; rw [hSp1, hRa1]
    have hfit16 : Fits (sIn.reg 2#5 - 32#64 + 16#64).toNat 8 := by unfold Fits; rw [hSp32_16_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 32#64 + 16#64).toNat = sIn.reg 2#5 - 32#64 + 16#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have ha : sIn.reg 2#5 - 32#64 + 16#64 + BitVec.ofNat 64 j =
        addr ((sIn.reg 2#5 - 32#64 + 16#64).toNat + j) := by
      apply BitVec.eq_of_toNat_eq
      dsimp only [addr]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((sIn.reg 2#5 - 32#64 + 16#64).toNat + j) % 2 ^ 64 = (sIn.reg 2#5 - 32#64 + 16#64).toNat + j from
          Nat.mod_eq_of_lt (by unfold Fits at hfit16; omega)]
    rw [ha]
    have hsb := store64Mem_byte s1.mem (sIn.reg 2#5 - 32#64 + 16#64).toNat retPc hfit16 j hj
    rw [hsc] at hsb; exact hsb
  have hMem2_outside : ∀ p, ¬Within (sIn.reg 2#5 - 32#64 + 16#64).toNat 8 p → s2.mem p = sIn.mem p := fun p hnw => by
    rw [hs2_def]; dsimp only; rw [hSp1]
    have hfit16 : Fits (sIn.reg 2#5 - 32#64 + 16#64).toNat 8 := by unfold Fits; rw [hSp32_16_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 32#64 + 16#64).toNat = sIn.reg 2#5 - 32#64 + 16#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    rw [← hsc, store64Mem_outside s1.mem _ (s1.reg 1#5) hfit16 p hnw, hMem1_eq]
  have hNonStk2 : ∀ p, ¬stack e p → s2.mem p = m p := fun p hns => by
    rw [hMem2_outside p (fun hw => hns (hSpFrameSub (off := 32) (len := 8) (by omega) p (by
      unfold Within at hw ⊢; rw [hSp48_nat]; rw [hSp32_16_nat] at hw; omega))), hNonStk p hns]
  -- Step 2: gmb +4 c.sdsp a1, 0(sp) (gmbInst2 = 0xe02e)
  have hWin4_2 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → RAMWindow s2.pc 4 := fun _ => by
    simpa only [← hPc2] using hGmbWin.offset (k := 4) (size := 4) (by decide)
  have hSpan2_2 : canReadSpan e.canRead s2.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc2, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_2 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan e.canRead s2.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc2, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_2 : readValue s2.mem s2.pc 2 = 0xe02e#16 := by
    rw [hPc2, read16_gmb s2 gmbBase hiC2 loC2 4 (by decide) (hMemGmb hNonStk2)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  have hWin2 : RAMWindow (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp2]
    unfold RAMWindow; rw [hSp32_nat]; omega
  have hAlign2 : (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp2, hSp32_nat]; omega
  have hcpu2 : cpuStep s2 gmbInst2 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64) (s2.reg 11#5) } := by
    simp [cpuStep, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl]
  obtain ⟨m3, hs2, hB3, hA3⟩ :=
    step_c_sdsp_gen m2 s2 gmbBase 52 4 (by decide) (by decide) 0xe02e#16 gmbInst2 11#5 0#12
      (gmbDec2 m2 hB2) hw16_2 (by decide) rfl hcpu2
      hB2 hA2' hGmbWin hGmbBase2 hSpan2_2 hWin4_2 hSpan4_2 hPc2 hWin2 hAlign2
  obtain ⟨s3, h_our2⟩ : ∃ s3, s3 = cpuStep s2 gmbInst2 := ⟨_, rfl⟩
  have hA3' : StateAgrees e.canRead m3 s3 := by rwa [← h_our2] at hA3
  have hs3_def : s3 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5) (s2.reg 11#5) } := by
    rw [h_our2]; rfl
  have hPc3 : s3.pc = gmbBase + BitVec.ofNat 64 6 := by
    rw [hs3_def, cpuAdvance_pc, hPc2, BitVec.add_assoc]; rfl
  have hSp3 : s3.reg 2#5 = sIn.reg 2#5 - 32#64 := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp2
  have hA0_3 : s3.reg 10#5 = addr a.validator := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_2
  have hMem3_out : ∀ j < 8, s3.mem (sIn.reg 2#5 - 32#64 + BitVec.ofNat 64 j) = (addr tmpOut).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs3_def]; dsimp only; rw [hSp2, hA1_2]
    have hfit0 : Fits (sIn.reg 2#5 - 32#64).toNat 8 := by unfold Fits; rw [hSp32_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 32#64).toNat = sIn.reg 2#5 - 32#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have ha : sIn.reg 2#5 - 32#64 + BitVec.ofNat 64 j = addr ((sIn.reg 2#5 - 32#64).toNat + j) := by
      apply BitVec.eq_of_toNat_eq
      dsimp only [addr]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((sIn.reg 2#5 - 32#64).toNat + j) % 2 ^ 64 = (sIn.reg 2#5 - 32#64).toNat + j from
          Nat.mod_eq_of_lt (by unfold Fits at hfit0; omega)]
    rw [ha]
    have hsb := store64Mem_byte s2.mem (sIn.reg 2#5 - 32#64).toNat (addr tmpOut) hfit0 j hj
    rw [hsc] at hsb; exact hsb
  have hMem3_ra : ∀ j < 8, s3.mem (sIn.reg 2#5 - 32#64 + 16#64 + BitVec.ofNat 64 j) = retPc.extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs3_def]; dsimp only; rw [hSp2]
    have hfit0 : Fits (sIn.reg 2#5 - 32#64).toNat 8 := by unfold Fits; rw [hSp32_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 32#64).toNat = sIn.reg 2#5 - 32#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have hout := store64Mem_outside s2.mem (sIn.reg 2#5 - 32#64).toNat (s2.reg 11#5) hfit0
      (sIn.reg 2#5 - 32#64 + 16#64 + BitVec.ofNat 64 j) (fun hw => by
        unfold Within at hw; rw [BitVec.toNat_add (sIn.reg 2#5 - 32#64 + 16#64), hSp32_16_nat, hSp32_nat, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 16 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 16 + j from Nat.mod_eq_of_lt (by omega)] at hw; omega)
    rw [hsc] at hout; rw [hout]; exact hMem2_ra j hj
  have hMem3_outside : ∀ p, ¬Within (sIn.reg 2#5 - 32#64).toNat 24 p → s3.mem p = sIn.mem p := fun p hnw => by
    rw [hs3_def]; dsimp only; rw [hSp2]
    have hfit0 : Fits (sIn.reg 2#5 - 32#64).toNat 8 := by unfold Fits; rw [hSp32_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 32#64).toNat = sIn.reg 2#5 - 32#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    rw [← hsc, store64Mem_outside s2.mem _ (s2.reg 11#5) hfit0 p (fun hw => hnw (by unfold Within at hw ⊢; omega))]
    exact hMem2_outside p (fun hw => hnw (by
      unfold Within at hw ⊢; rw [hSp32_16_nat] at hw; rw [hSp32_nat]; omega))
  have hNonStk3 : ∀ p, ¬stack e p → s3.mem p = m p := fun p hns => by
    rw [hMem3_outside p (fun hw => hns (hSpFrameSub (off := 16) (len := 24) (by omega) p (by
      unfold Within at hw ⊢; rw [hSp48_nat]; rw [hSp32_nat] at hw; omega))), hNonStk p hns]
  -- Step 3: gmb +6 c.addi4spn a1, sp, 8 (gmbInst3 = 0x002c)
  have hWin4_3 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → RAMWindow s3.pc 4 := fun h => by
    have hm4 : s3.pc.toNat % 4 = 0 := mod4_of_aligned4 s3.pc h
    have hnw := hGmbWin.noWrap
    rw [hPc3, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 6 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hSpan2_3 : canReadSpan e.canRead s3.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc3, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 6 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_3 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan e.canRead s3.pc 4 = true := fun h => by
    have hm4 : s3.pc.toNat % 4 = 0 := mod4_of_aligned4 s3.pc h
    have hnw := hGmbWin.noWrap
    rw [hPc3, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 6 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hw16_3 : readValue s3.mem s3.pc 2 = 0x002c#16 := by
    rw [hPc3, read16_gmb s3 gmbBase hiC2 loC2 6 (by decide) (hMemGmb hNonStk3)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  have hexec3 : (executeSupported (.Make_instruction_I (.ITYPE (8#12, .Regidx 2#5, .Regidx 11#5, .ADDI)))).run
      (setNextPC m3 (cpuAdvance s3 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m3 (cpuAdvance s3 2).pc) 11#5 (s3.reg 2#5 + 8#64)) := by
    have h := exec_ITYPE (setNextPC m3 (cpuAdvance s3 2).pc) s3 (hA3'.regs.next _) 8#12 2#5 11#5 .ADDI
    dsimp only at h
    simpa [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl] using h
  obtain ⟨m4, hs3, hB4, hA4⟩ :=
    step_c_gpr_expanded m3 s3 gmbBase 52 6 (by decide) (by decide) 0x002c#16 gmbInst3
      (.Make_instruction_I (.ITYPE (8#12, .Regidx 2#5, .Regidx 11#5, .ADDI)))
      11#5 (s3.reg 2#5 + 8#64) (gmbDec3 m3 hB3) hw16_3 (by decide) rfl hexec3 rfl
      hB3 hA3' hGmbWin hGmbBase2 hSpan2_3 hWin4_3 hSpan4_3 hPc3
  obtain ⟨s4, h_our3⟩ : ∃ s4, s4 = cpuStep s3 gmbInst3 := ⟨_, rfl⟩
  have hA4' : StateAgrees e.canRead m4 s4 := by rwa [← h_our3] at hA4
  have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 11#5 (s3.reg 2#5 + 8#64) := by rw [h_our3]; rfl
  have hPc4 : s4.pc = gmbBase + BitVec.ofNat 64 8 := by
    rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hPc3, BitVec.add_assoc]; rfl
  have hSp4 : s4.reg 2#5 = sIn.reg 2#5 - 32#64 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp3
  have hA0_4 : s4.reg 10#5 = addr a.validator := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_3
  have hA1_4 : s4.reg 11#5 = addr c2Out := by
    rw [hs4_def, cpuPut_reg]; simp only [show (11#5 = 0) = False from by decide, ↓reduceIte, hSp3, hc2Out_addr]
  have hMem4_eq : s4.mem = s3.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk4 : ∀ p, ¬stack e p → s4.mem p = m p := fun p hp => hMem4_eq ▸ hNonStk3 p hp
  -- Step 4: gmb +8 auipc ra, hiC2
  have hw32_4 : readValue s4.mem s4.pc 4 = auipcWord hiC2 := by
    rw [hPc4, read32_gmb s4 gmbBase hiC2 loC2 8 (by decide) (hMemGmb hNonStk4)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte,
      Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.auipcWord]
    exact word32_bytes_roundtrip _
  have hnrvc_4 : isRVC (readValue s4.mem s4.pc 2) = false := by
    rw [hPc4, read16_gmb s4 gmbBase hiC2 loC2 8 (by decide) (hMemGmb hNonStk4)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte,
      Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.auipcWord]
    exact isRVC_of_low3 _ _ (auipc_low_mod4 hiC2)
  obtain ⟨m5, hs4, hB5, hA5⟩ :=
    step_auipc_gen m4 s4 gmbBase 52 8 (by decide) (by decide) hiC2 hw32_4 hnrvc_4 hB4 hA4' hGmbWin hGmbBase2 hGmbImgRead hPc4
  obtain ⟨s5, h_our4⟩ : ∃ s5, s5 = cpuStep s4 (inst_auipc hiC2) := ⟨_, rfl⟩
  have hA5' : StateAgrees e.canRead m5 s5 := by rwa [← h_our4] at hA5
  have hs5_def : s5 = cpuPut (cpuAdvance s4 4) 1#5 (s4.pc + (hiC2 +++ 0#12).signExtend 64) := by
    rw [h_our4]; exact cpuStep_auipc s4 hiC2
  have hPc5 : s5.pc = gmbBase + BitVec.ofNat 64 12 := by
    rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hPc4, BitVec.add_assoc]; rfl
  have hSp5 : s5.reg 2#5 = sIn.reg 2#5 - 32#64 := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp4
  have hA0_5 : s5.reg 10#5 = addr a.validator := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_4
  have hA1_5 : s5.reg 11#5 = addr c2Out := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_4
  have hRa5_add : s5.reg 1#5 + loC2.signExtend 64 = c2Base := by
    rw [hs5_def, cpuPut_reg, cpuAdvance_reg]
    simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, hPc4, signExtend_auipc_shift]
    exact hRelocC2
  have hTarget5Mod : (s5.reg 1#5 + loC2.signExtend 64).toNat % 2 = 0 := by rw [hRa5_add]; exact hC2Base2
  have hMem5_eq : s5.mem = s3.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hMem4_eq]
  have hNonStk5 : ∀ p, ¬stack e p → s5.mem p = m p := fun p hp => hMem5_eq ▸ hNonStk3 p hp
  -- Step 5: gmb +12 jalr ra, loC2(ra)
  have hw32_5 : readValue s5.mem s5.pc 4 = jalrWord loC2 := by
    rw [hPc5, read32_gmb s5 gmbBase hiC2 loC2 12 (by decide) (hMemGmb hNonStk5)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte,
      Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.jalrWord]
    exact word32_bytes_roundtrip _
  have hnrvc_5 : isRVC (readValue s5.mem s5.pc 2) = false := by
    rw [hPc5, read16_gmb s5 gmbBase hiC2 loC2 12 (by decide) (hMemGmb hNonStk5)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte,
      Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.jalrWord]
    exact isRVC_of_low3 _ _ (jalr_low_mod4 loC2)
  obtain ⟨m6, hs5, hB6, hA6⟩ :=
    step_jalr_gen m5 s5 gmbBase 52 12 (by decide) (by decide) loC2 hw32_5 hnrvc_5 hB5 hA5' hGmbWin hGmbBase2 hGmbImgRead hPc5 hTarget5Mod
  obtain ⟨s6, h_our5⟩ : ∃ s6, s6 = cpuStep s5 (inst_jalr loC2) := ⟨_, rfl⟩
  have hA6' : StateAgrees e.canRead m6 s6 := by rwa [← h_our5] at hA6
  have hs6_def : s6 = { cpuPut s5 1#5 (cpuAdvance s5 4).pc with pc := Sail.BitVec.update (s5.reg 1#5 + loC2.signExtend 64) 0 0#1 } := by
    rw [h_our5]; exact cpuStep_jalr s5 loC2
  have hPc6 : s6.pc = c2Base := by rw [hs6_def]; dsimp only; rw [sail_update_even _ hTarget5Mod, hRa5_add]
  have hRa6 : s6.reg 1#5 = gmbBase + BitVec.ofNat 64 16 := by
    rw [hs6_def, cpu_with_pc_reg, cpuPut_reg, cpuAdvance_pc, hPc5]
    simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, BitVec.add_assoc]; rfl
  have hRa6Mod : (s6.reg 1#5).toNat % 2 = 0 := by
    rw [hRa6]; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (16 : Nat) % 2 ^ 64 = 16 from by decide,
      show (gmbBase.toNat + 16) % 2 ^ 64 = gmbBase.toNat + 16 from Nat.mod_eq_of_lt (by omega)]; omega
  have hSp6 : s6.reg 2#5 = sIn.reg 2#5 - 32#64 := by rw [hs6_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hSp5
  have hA0_6 : s6.reg 10#5 = addr a.validator := by rw [hs6_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA0_5
  have hA1_6 : s6.reg 11#5 = addr c2Out := by rw [hs6_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA1_5
  have hMem6_eq : s6.mem = s3.mem := by rw [hs6_def, cpu_with_pc_mem, cpuPut_mem, hMem5_eq]
  have hNonStk6 : ∀ p, ¬stack e p → s6.mem p = m p := fun p hp => hMem6_eq ▸ hNonStk3 p hp
  -- Call c2 (`lantern_has_compounding_withdrawal_credential`, 14 steps)
  obtain ⟨f2Sail, f2Cpu, evsC2, hWalkC2, _, _, hB2F, hA2F, hLenC2, hStkC2, _,
      hPcF2, hSpF2, _, hPresF2, hOutC2, hUnchC2, hNonStkF2, hReadsC2, hWritesC2, hCallsC2⟩ :=
    eval_c2_phase e m a hadmBase hEnt c2Base c3Base (gmbBase + BitVec.ofNat 64 16) hiC3 loC3 c2Out
      hCR _hC2Name hC3Name hRelocC3 hC2Win hC2Align hC2Pad22 hC2Pad23 hC2Props hC2Disj3 hMemInitC2
      hC3Win hC3Align hC3Props hMemInitC3 hc2Out_sub hc2Out_align hc2Out_fit hc2Out_apartVal _hStackBound
      m6 s6 hB6 hA6' hPc6 hRa6 (by rw [← hRa6]; exact hRa6Mod) (by rw [hSp6]; exact hSpSub112) (by rw [hSp6, hSp32_nat]; omega)
      (by rw [hSp6]; exact hFrameC2) (by rw [hSp6]; exact hc2Out_notC2Frame)
      (by rw [hSp6, hSp32_nat]; omega) (by rw [hSp6, hSp32_nat]; omega) hA0_6 hA1_6 hNonStk6
  have hSpF2' : f2Cpu.reg 2#5 = sIn.reg 2#5 - 32#64 := hSpF2.trans hSp6
  have hMemF2_out : ∀ j < 8, f2Cpu.mem (sIn.reg 2#5 - 32#64 + BitVec.ofNat 64 j) = (addr tmpOut).extractLsb' (8 * j) 8 := by
    intro j hj
    have hpNotC2Out : ¬Within c2Out 8 (sIn.reg 2#5 - 32#64 + BitVec.ofNat 64 j) := fun hw =>
      hc2Out_notOutSlot _ hw (by
        unfold Within; rw [BitVec.toNat_add, hSp32_nat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
    have hpNotC2Fr : ¬Within (s6.reg 2#5 - 16#64).toNat 16 (sIn.reg 2#5 - 32#64 + BitVec.ofNat 64 j) := by
      rw [hSp6, hSp32_sub16]; unfold Within
      rw [BitVec.toNat_add, hSp32_nat, hSp48_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hUnchC2 _ hpNotC2Out hpNotC2Fr, hMem6_eq]; exact hMem3_out j hj
  have hMemF2_ra : ∀ j < 8, f2Cpu.mem (sIn.reg 2#5 - 32#64 + 16#64 + BitVec.ofNat 64 j) = retPc.extractLsb' (8 * j) 8 := by
    intro j hj
    have hpNotC2Out : ¬Within c2Out 8 (sIn.reg 2#5 - 32#64 + 16#64 + BitVec.ofNat 64 j) := fun hw =>
      hc2Out_notRaSlot _ hw (by
        unfold Within; rw [BitVec.toNat_add (sIn.reg 2#5 - 32#64 + 16#64), hSp32_16_nat, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 16 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 16 + j from Nat.mod_eq_of_lt (by omega)]; omega)
    have hpNotC2Fr : ¬Within (s6.reg 2#5 - 16#64).toNat 16 (sIn.reg 2#5 - 32#64 + 16#64 + BitVec.ofNat 64 j) := by
      rw [hSp6, hSp32_sub16]; unfold Within
      rw [BitVec.toNat_add, hSp32_16_nat, hSp48_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hUnchC2 _ hpNotC2Out hpNotC2Fr, hMem6_eq]; exact hMem3_ra j hj
  have hMemF2_outside : ∀ p, ¬Within (sIn.reg 2#5 - 48#64).toNat 48 p → f2Cpu.mem p = sIn.mem p := fun p hp => by
    have hpNotC2Out : ¬Within c2Out 8 p := fun hw => hp (by
      unfold Within at hw ⊢; rw [hSp48_nat]; dsimp only [c2Out] at hw; omega)
    have hpNotC2Fr : ¬Within (s6.reg 2#5 - 16#64).toNat 16 p := by
      rw [hSp6, hSp32_sub16]; exact fun hw => hp (by unfold Within at hw ⊢; omega)
    rw [hUnchC2 _ hpNotC2Out hpNotC2Fr, hMem6_eq]
    exact hMem3_outside p (fun hw => hp (by unfold Within at hw ⊢; rw [hSp48_nat]; rw [hSp32_nat] at hw; omega))
  -- Step 6: gmb +16 c.ldsp a2, 8(sp) (gmbInst6 = 0x6622)
  have hWin4_6 : is_aligned_vaddr (.Virtaddr f2Cpu.pc) 4 = true → RAMWindow f2Cpu.pc 4 := fun _ => by
    simpa only [← hPcF2] using hGmbWin.offset (k := 16) (size := 4) (by decide)
  have hSpan2_6 : canReadSpan e.canRead f2Cpu.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPcF2, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_6 : is_aligned_vaddr (.Virtaddr f2Cpu.pc) 4 = true → canReadSpan e.canRead f2Cpu.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPcF2, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_6 : readValue f2Cpu.mem f2Cpu.pc 2 = 0x6622#16 := by
    rw [hPcF2, read16_gmb f2Cpu gmbBase hiC2 loC2 16 (by decide) (hMemGmb hNonStkF2)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  have hSpanSp6 : canReadSpan e.canRead (f2Cpu.reg 2#5 + (8#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSpF2', ← hc2Out_addr]
    apply canReadSpan_of; intro j hj
    exact (hadmBase.stackPerm _ (hc2Out_sub _ (SailData.Mem.addr_within_sub hc2Out_fit (off := 0) (by omega) hj))).1
  have hWinSp6 : RAMWindow (f2Cpu.reg 2#5 + (8#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSpF2', ← hc2Out_addr]
    unfold RAMWindow; dsimp only [addr]; rw [BitVec.toNat_ofNat, show c2Out % 2 ^ 64 = c2Out from Nat.mod_eq_of_lt (by unfold Fits at hc2Out_fit; omega)]
    dsimp only [c2Out]; omega
  have hAlignSp6 : (f2Cpu.reg 2#5 + (8#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSpF2', ← hc2Out_addr]
    dsimp only [addr]; rw [BitVec.toNat_ofNat, show c2Out % 2 ^ 64 = c2Out from Nat.mod_eq_of_lt (by unfold Fits at hc2Out_fit; omega)]
    exact hc2Out_align
  have hcpu6 : cpuStep f2Cpu gmbInst6 = cpuPut (cpuAdvance f2Cpu 2) 12#5 (read64Mem f2Cpu.mem (f2Cpu.reg 2#5 + (8#12 : BitVec 12).signExtend 64)) := by
    simp [cpuStep, show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl]
  obtain ⟨m7, hs6, hB7, hA7⟩ :=
    step_c_ldsp_gen f2Sail f2Cpu gmbBase 52 16 (by decide) (by decide) 0x6622#16 gmbInst6 12#5 8#12
      (gmbDec6 f2Sail hB2F) hw16_6 (by decide) rfl hcpu6
      hB2F hA2F hGmbWin hGmbBase2 hSpan2_6 hWin4_6 hSpan4_6 hPcF2 hWinSp6 hAlignSp6 hSpanSp6
  obtain ⟨s7, h_our6⟩ : ∃ s7, s7 = cpuStep f2Cpu gmbInst6 := ⟨_, rfl⟩
  have hA7' : StateAgrees e.canRead m7 s7 := by rwa [← h_our6] at hA7
  have hs7_def : s7 = cpuPut (cpuAdvance f2Cpu 2) 12#5 (read64Mem f2Cpu.mem (f2Cpu.reg 2#5 + 8#64)) := by
    rw [h_our6]; rfl
  have hPc7 : s7.pc = gmbBase + BitVec.ofNat 64 18 := by
    rw [hs7_def, cpuPut_pc, cpuAdvance_pc, hPcF2, BitVec.add_assoc]; rfl
  have hSp7 : s7.reg 2#5 = sIn.reg 2#5 - 32#64 := by
    rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSpF2'
  have hA2_7 : s7.reg 12#5 =
      (if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ then 1#64 else 0#64) := by
    rw [hs7_def, cpuPut_reg]; simp only [show (12#5 = 0) = False from by decide, ↓reduceIte, hSpF2', ← hc2Out_addr]
    rw [SailData.Mem.read64Mem_eq_ofNat_u64At f2Cpu.mem c2Out hc2Out_fit, hOutC2.2]
    cases HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ <;> rfl
  have hMem7_eq : s7.mem = f2Cpu.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk7 : ∀ p, ¬stack e p → s7.mem p = m p := fun p hp => hMem7_eq ▸ hNonStkF2 p hp
  -- Step 7: gmb +18 lui a3, 0x1dd (gmbInst7 = 0x001dd6b7)
  have hw32_7 : readValue s7.mem s7.pc 4 = 0x001dd6b7#32 := by
    rw [hPc7, read32_gmb s7 gmbBase hiC2 loC2 18 (by decide) (hMemGmb hNonStk7)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  have hnrvc_7 : isRVC (readValue s7.mem s7.pc 2) = false := by
    rw [hPc7, read16_gmb s7 gmbBase hiC2 loC2 18 (by decide) (hMemGmb hNonStk7)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  obtain ⟨m8, hs7, hB8, hA8⟩ :=
    step_base_gpr m7 s7 gmbBase 52 18 (by decide) (by decide) 0x001dd6b7#32 gmbInst7 13#5
      (((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64)
      (gmbDec7 m7 hB7) hw32_7 hnrvc_7
      (exec_UTYPE_LUI (setNextPC m7 (cpuAdvance s7 4).pc) 0x001dd#20 13#5) rfl
      hB7 hA7' hGmbWin hGmbBase2 hGmbImgRead hPc7
  obtain ⟨s8, h_our7⟩ : ∃ s8, s8 = cpuStep s7 gmbInst7 := ⟨_, rfl⟩
  have hA8' : StateAgrees e.canRead m8 s8 := by rwa [← h_our7] at hA8
  have hs8_def : s8 = cpuPut (cpuAdvance s7 4) 13#5 (((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64) := by
    rw [h_our7]; rfl
  have hPc8 : s8.pc = gmbBase + BitVec.ofNat 64 22 := by
    rw [hs8_def, cpuPut_pc, cpuAdvance_pc, hPc7, BitVec.add_assoc]; rfl
  have hSp8 : s8.reg 2#5 = sIn.reg 2#5 - 32#64 := by
    rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp7
  have hA2_8 : s8.reg 12#5 = s7.reg 12#5 := by
    rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide)]; rfl
  have hA3_8 : s8.reg 13#5 = ((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64 := by
    rw [hs8_def, cpuPut_reg]; rfl
  have hMem8_eq : s8.mem = f2Cpu.mem := by rw [hs8_def, cpuPut_mem, cpuAdvance_mem, hMem7_eq]
  have hNonStk8 : ∀ p, ¬stack e p → s8.mem p = m p := fun p hp => hMem8_eq ▸ hNonStkF2 p hp
  -- Step 8: gmb +22 addi a3, a3, -0x29b (gmbInst8 = 0xd6568693)
  have hw32_8 : readValue s8.mem s8.pc 4 = 0xd6568693#32 := by
    rw [hPc8, read32_gmb s8 gmbBase hiC2 loC2 22 (by decide) (hMemGmb hNonStk8)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  have hnrvc_8 : isRVC (readValue s8.mem s8.pc 2) = false := by
    rw [hPc8, read16_gmb s8 gmbBase hiC2 loC2 22 (by decide) (hMemGmb hNonStk8)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  obtain ⟨m9, hs8, hB9, hA9⟩ :=
    step_base_gpr m8 s8 gmbBase 52 22 (by decide) (by decide) 0xd6568693#32 gmbInst8 13#5
      (s8.reg 13#5 + (0xd65#12 : BitVec 12).signExtend 64)
      (gmbDec8 m8 hB8) hw32_8 hnrvc_8
      (exec_ITYPE (setNextPC m8 (cpuAdvance s8 4).pc) s8 (hA8'.regs.next _) 0xd65#12 13#5 13#5 .ADDI) rfl
      hB8 hA8' hGmbWin hGmbBase2 hGmbImgRead hPc8
  obtain ⟨s9, h_our8⟩ : ∃ s9, s9 = cpuStep s8 gmbInst8 := ⟨_, rfl⟩
  have hA9' : StateAgrees e.canRead m9 s9 := by rwa [← h_our8] at hA9
  have hs9_def : s9 = cpuPut (cpuAdvance s8 4) 13#5 (s8.reg 13#5 + (0xd65#12 : BitVec 12).signExtend 64) := by
    rw [h_our8]; rfl
  have hPc9 : s9.pc = gmbBase + BitVec.ofNat 64 26 := by
    rw [hs9_def, cpuPut_pc, cpuAdvance_pc, hPc8, BitVec.add_assoc]; rfl
  have hSp9 : s9.reg 2#5 = sIn.reg 2#5 - 32#64 := by
    rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp8
  have hA2_9 : s9.reg 12#5 = s7.reg 12#5 := by
    rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA2_8
  have hA3_9 : s9.reg 13#5 = 0x1dcd65#64 := by
    rw [hs9_def, cpuPut_reg]; simp only [show (13#5 = 0) = False from by decide, ↓reduceIte, hA3_8]
    exact signExtend_20_12
  have hMem9_eq : s9.mem = f2Cpu.mem := by rw [hs9_def, cpuPut_mem, cpuAdvance_mem, hMem8_eq]
  have hNonStk9 : ∀ p, ¬stack e p → s9.mem p = m p := fun p hp => hMem9_eq ▸ hNonStkF2 p hp
  -- Step 9: gmb +26 c.slli a3, 20 (gmbInst9 = 0x06d2)
  have hWin4_9 : is_aligned_vaddr (.Virtaddr s9.pc) 4 = true → RAMWindow s9.pc 4 := fun h => by
    have hm4 : s9.pc.toNat % 4 = 0 := mod4_of_aligned4 s9.pc h
    have hnw := hGmbWin.noWrap
    rw [hPc9, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 26 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hSpan2_9 : canReadSpan e.canRead s9.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc9, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 26 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_9 : is_aligned_vaddr (.Virtaddr s9.pc) 4 = true → canReadSpan e.canRead s9.pc 4 = true := fun h => by
    have hm4 : s9.pc.toNat % 4 = 0 := mod4_of_aligned4 s9.pc h
    have hnw := hGmbWin.noWrap
    rw [hPc9, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 26 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
    omega
  have hw16_9 : readValue s9.mem s9.pc 2 = 0x06d2#16 := by
    rw [hPc9, read16_gmb s9 gmbBase hiC2 loC2 26 (by decide) (hMemGmb hNonStk9)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
  obtain ⟨m10, hs9, hB10, hA10⟩ :=
    step_c_slli_gen m9 s9 gmbBase 52 26 (by decide) (by decide) 20#6 0x06d2#16 gmbInst9 13#5
      (gmbDec9 m9 hB9) hw16_9 (by decide) rfl rfl
      hB9 hA9' hGmbWin hGmbBase2 hSpan2_9 hWin4_9 hSpan4_9 hPc9
  obtain ⟨s10, h_our9⟩ : ∃ s10, s10 = cpuStep s9 gmbInst9 := ⟨_, rfl⟩
  have hA10' : StateAgrees e.canRead m10 s10 := by rwa [← h_our9] at hA10
  have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 13#5 (s9.reg 13#5 <<< 20) := by rw [h_our9]; rfl
  have hPc10 : s10.pc = gmbBase + BitVec.ofNat 64 28 := by
    rw [hs10_def, cpuPut_pc, cpuAdvance_pc, hPc9, BitVec.add_assoc]; rfl
  have hSp10 : s10.reg 2#5 = sIn.reg 2#5 - 32#64 := by
    rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp9
  have hA2_10 : s10.reg 12#5 = s7.reg 12#5 := by
    rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA2_9
  have hA3_10 : s10.reg 13#5 = 2048000000000#64 := by
    rw [hs10_def, cpuPut_reg]; simp only [show (13#5 = 0) = False from by decide, ↓reduceIte, hA3_9]
    exact val_comp_shift
  have hMem10_eq : s10.mem = f2Cpu.mem := by rw [hs10_def, cpuPut_mem, cpuAdvance_mem, hMem9_eq]
  have hNonStk10 : ∀ p, ¬stack e p → s10.mem p = m p := fun p hp => hMem10_eq ▸ hNonStkF2 p hp
  -- Step 10: gmb +28 c.bnez a2, +12 (gmbInst10 = 0xe611)
  have hWin4_10 : is_aligned_vaddr (.Virtaddr s10.pc) 4 = true → RAMWindow s10.pc 4 := fun _ => by
    simpa only [← hPc10] using hGmbWin.offset (k := 28) (size := 4) (by decide)
  have hSpan2_10 : canReadSpan e.canRead s10.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc10, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 28 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_10 : is_aligned_vaddr (.Virtaddr s10.pc) 4 = true → canReadSpan e.canRead s10.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hGmbImgRead
    rw [hPc10, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 28 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_10 : readValue s10.mem s10.pc 2 = 0xe611#16 := by
    rw [hPc10, read16_gmb s10 gmbBase hiC2 loC2 28 (by decide) (hMemGmb hNonStk10)]
    simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]
  obtain ⟨m11, hs10, hB11, hA11⟩ :=
    step_c_bnez_gen m10 s10 gmbBase 52 28 (by decide) (by decide)
      hB10 hA10' hGmbWin hGmbBase2 hSpan2_10 hWin4_10 hSpan4_10 hw16_10 hPc10
  obtain ⟨s11, h_our10⟩ : ∃ s11, s11 = cpuStep s10 gmbInst10 := ⟨_, rfl⟩
  have hA11' : StateAgrees e.canRead m11 s11 := by rwa [← h_our10] at hA11
  have hs11_def : s11 = { s10 with pc := if s10.reg 12#5 ≠ 0#64 then s10.pc + 12#64 else (cpuAdvance s10 2).pc } := by
    rw [h_our10]; rfl
  have hMem11_eq : s11.mem = f2Cpu.mem := by rw [hs11_def, cpu_with_pc_mem, hMem10_eq]
  have hNonStk11 : ∀ p, ¬stack e p → s11.mem p = m p := fun p hp => hMem11_eq ▸ hNonStkF2 p hp
  let evsPre : List Event :=
    [mkEvent sIn gmbInst0, mkEvent s1 gmbInst1, mkEvent s2 gmbInst2, mkEvent s3 gmbInst3,
     mkEvent s4 (inst_auipc hiC2), mkEvent s5 (inst_jalr loC2)]
  let evsMid : List Event :=
    [mkEvent f2Cpu gmbInst6, mkEvent s7 gmbInst7, mkEvent s8 gmbInst8,
     mkEvent s9 gmbInst9, mkEvent s10 gmbInst10]
  have hStkPre : ∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
    intro ev hev; simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hSpSub'
    · simpa [mkEvent, hSp1] using hSpSub128_32
    · simpa [mkEvent, hSp2] using hSpSub128_32
    · simpa [mkEvent, hSp3] using hSpSub128_32
    · simpa [mkEvent, hSp4] using hSpSub128_32
    · simpa [mkEvent, hSp5] using hSpSub128_32
  have hStkMid : ∀ ev ∈ evsMid, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
    intro ev hev; simp only [evsMid, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · simpa [mkEvent, hSpF2'] using hSpSub128_32
    · simpa [mkEvent, hSp7] using hSpSub128_32
    · simpa [mkEvent, hSp8] using hSpSub128_32
    · simpa [mkEvent, hSp9] using hSpSub128_32
    · simpa [mkEvent, hSp10] using hSpSub128_32
  have hF_s1_16 : ((List.range 8).map (fun k => s1.reg 2#5 + 16#64 + BitVec.ofNat 64 k)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    have hst := hSpFrameSub (off := 32) (len := 8) (by omega) (s1.reg 2#5 + 16#64 + BitVec.ofNat 64 k) (by
      rw [hSp1]; unfold Within; rw [BitVec.toNat_add, hSp32_16_nat, hSp48_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hst]
  have hF_s2_0 : ((List.range 8).map (fun k => s2.reg 2#5 + BitVec.ofNat 64 k)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    have hst := hSpFrameSub (off := 16) (len := 8) (by omega) (s2.reg 2#5 + BitVec.ofNat 64 k) (by
      rw [hSp2]; unfold Within; rw [BitVec.toNat_add, hSp32_nat, hSp48_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hst]
  have hF_f2_8 : ((List.range 8).map (fun k => f2Cpu.reg 2#5 + 8#64 + BitVec.ofNat 64 k)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    have hst := hc2Out_sub (f2Cpu.reg 2#5 + 8#64 + BitVec.ofNat 64 k) (by
      rw [hSpF2', ← hc2Out_addr]; exact SailData.Mem.addr_within_sub hc2Out_fit (off := 0) (by omega) hk)
    simp [hst]
  have hdaPre0 : dataAccessesAt sIn gmbInst0 = [] := rfl
  have hdaPre1 : dataAccessesAt s1 gmbInst1 = [{ write := true, address := s1.reg 2#5 + 16#64, bytes := 8 }] := rfl
  have hdaPre2 : dataAccessesAt s2 gmbInst2 = [{ write := true, address := s2.reg 2#5, bytes := 8 }] := rfl
  have hdaPre3 : dataAccessesAt s3 gmbInst3 = [] := rfl
  have hdaPre4 : dataAccessesAt s4 (inst_auipc hiC2) = [] := rfl
  have hdaPre5 : dataAccessesAt s5 (inst_jalr loC2) = [] := rfl
  have hReadsPre : dataBytes e false evsPre = [] := by
    dsimp only [evsPre, dataBytes, mkEvent]
    rw [hdaPre0, hdaPre1, hdaPre2, hdaPre3, hdaPre4, hdaPre5]; simp
  have hWritesPre : dataBytes e true evsPre = [] := by
    dsimp only [evsPre, dataBytes, mkEvent]
    rw [hdaPre0, hdaPre1, hdaPre2, hdaPre3, hdaPre4, hdaPre5]
    simp [DataAccess.addresses, hF_s1_16, hF_s2_0]
  have hCallsPre : calls e evsPre = [e.calleeName c2Base] := by
    have hTc2 : Sail.BitVec.update (s5.reg 1#5 + loC2.signExtend 64) 0 0#1 = c2Base := by
      rw [sail_update_even _ hTarget5Mod, hRa5_add]
    dsimp only [evsPre, calls, mkEvent, targetAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
    simp only [List.filterMap_cons, List.filterMap_nil, Option.map_none, Option.map_some, hTc2]
  have hdaMid0 : dataAccessesAt f2Cpu gmbInst6 = [{ write := false, address := f2Cpu.reg 2#5 + 8#64, bytes := 8 }] := rfl
  have hdaMid1 : dataAccessesAt s7 gmbInst7 = [] := rfl
  have hdaMid2 : dataAccessesAt s8 gmbInst8 = [] := rfl
  have hdaMid3 : dataAccessesAt s9 gmbInst9 = [] := rfl
  have hdaMid4 : dataAccessesAt s10 gmbInst10 = [] := rfl
  have hReadsMid : dataBytes e false evsMid = [] := by
    dsimp only [evsMid, dataBytes, mkEvent]
    rw [hdaMid0, hdaMid1, hdaMid2, hdaMid3, hdaMid4]; simp [DataAccess.addresses, hF_f2_8]
  have hWritesMid : dataBytes e true evsMid = [] := by
    dsimp only [evsMid, dataBytes, mkEvent]
    rw [hdaMid0, hdaMid1, hdaMid2, hdaMid3, hdaMid4]; simp
  have hCallsMid : calls e evsMid = [] := by
    dsimp only [evsMid, calls, mkEvent, targetAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
    rfl
  have hPresPre10 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s10.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    obtain ⟨hn0, hn1, _, _, _, hn10, hn11, hn12, hn13⟩ := lp64d_preserved_ne r hr hne2
    have hn2 := lp64d_preserved_ne2 r hr hne2
    have h6 : s6.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r) := by
      rw [hs6_def, cpu_with_pc_reg, cpuPut_reg_ne _ hn0 hn1,
        hs5_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg,
        hs4_def, cpuPut_reg_ne _ hn0 hn11, cpuAdvance_reg,
        hs3_def, cpu_with_mem_reg, cpuAdvance_reg,
        hs2_def, cpu_with_mem_reg, cpuAdvance_reg,
        hs1_def, cpuPut_reg_ne _ hn0 hn2, cpuAdvance_reg]
    have hf2 : f2Cpu.reg (BitVec.ofNat 5 r) = s6.reg (BitVec.ofNat 5 r) := hPresF2 r hr
    rw [hs10_def, cpuPut_reg_ne _ hn0 hn13, cpuAdvance_reg,
      hs9_def, cpuPut_reg_ne _ hn0 hn13, cpuAdvance_reg,
      hs8_def, cpuPut_reg_ne _ hn0 hn13, cpuAdvance_reg,
      hs7_def, cpuPut_reg_ne _ hn0 hn12, cpuAdvance_reg, hf2, h6]
  have hWalkPreMid : ∀ d mEnd sEnd evsRest,
      SailDWalk e.canRead (d + 1) m11 s11 mEnd sEnd evsRest →
      SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd ((evsPre ++ evsC2 ++ evsMid) ++ evsRest) := by
    intro d mEnd sEnd evsRest hWTail
    have h1 : SailDWalk e.canRead (d + 1) f2Sail f2Cpu mEnd sEnd (evsMid ++ evsRest) :=
      SailDWalk.step (by decide) (by decide) hs6 h_our6 hA7'
        (SailDWalk.step (by decide) (by decide) hs7 h_our7 hA8'
          (SailDWalk.step (by decide) (by decide) hs8 h_our8 hA9'
            (SailDWalk.step (by decide) (by decide) hs9 h_our9 hA10'
              (SailDWalk.step (by decide) (by decide) hs10 h_our10 hA11' hWTail))))
    have h2 : SailDWalk e.canRead (d + 2) m6 s6 mEnd sEnd (evsC2 ++ (evsMid ++ evsRest)) :=
      hWalkC2 (d + 1) mEnd sEnd _ h1
    have h3 : SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evsPre ++ (evsC2 ++ (evsMid ++ evsRest))) :=
      SailDWalk.step (by decide) (by decide) hs0 h_our0 hA1'
        (SailDWalk.step (by decide) (by decide) hs1 h_our1 hA2'
          (SailDWalk.step (by decide) (by decide) hs2 h_our2 hA3'
            (SailDWalk.step (by decide) (by decide) hs3 h_our3 hA4'
              (SailDWalk.step rfl rfl hs4 h_our4 hA5'
                (SailDWalk.call rfl hs5 h_our5 hA6' h2)))))
    simpa only [List.append_assoc] using h3
  by_cases hc : HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ = true
  · have hPc11 : s11.pc = gmbBase + BitVec.ofNat 64 40 := by
      rw [hs11_def]; dsimp only
      have hne : s10.reg 12#5 ≠ 0#64 := by rw [hA2_10, hA2_7, hc]; decide
      simp [hne, hPc10, BitVec.add_assoc]
    have hSp11 : s11.reg 2#5 = sIn.reg 2#5 - 32#64 := by rw [hs11_def, cpu_with_pc_reg]; exact hSp10
    have hA3_11 : s11.reg 13#5 = BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) := by
      rw [hs11_def, cpu_with_pc_reg, hA3_10, GetMaxEffectiveBalance.maxEffectiveBalance_eq _ m a.validator a.out, hc]
      rfl
    have hMem11_out : ∀ j < 8, s11.mem (sIn.reg 2#5 - 32#64 + BitVec.ofNat 64 j) = (addr tmpOut).extractLsb' (8 * j) 8 := by
      intro j hj; rw [hMem11_eq]; exact hMemF2_out j hj
    have hMem11_ra : ∀ j < 8, s11.mem (sIn.reg 2#5 - 32#64 + 16#64 + BitVec.ofNat 64 j) = retPc.extractLsb' (8 * j) 8 := by
      intro j hj; rw [hMem11_eq]; exact hMemF2_ra j hj
    obtain ⟨fSail, fCpu, evsTail, hWalkTail, hBF, hAF, hLenTail, hStkTail,
        hPcF, hSpF, hA0F, hPresTail, hOutF, hUnchTail, hNonStkF, hReadsTail, hWritesTail, hCallsTail⟩ :=
      eval_gmb_tail e m a hadmBase gmbBase retPc hiC2 loC2 tmpOut (sIn.reg 2#5 - 32#64)
        hCR hGmbWin hGmbAlign hGmbProps hMemInitGmb hTmpSub hTmpAlign hTmpFit
        (fun p hp hw => hTmpNotInFrame p hp (by unfold Within at hw ⊢; rw [hSp48_nat]; rw [hSp32_nat] at hw; omega))
        hSpSub112 (by rw [hSp32_nat]; omega) hFrameGmb32 (by rw [hSp32_nat]; omega) (by rw [hSp32_nat]; omega) hRaMod
        m11 s11 hB11 hA11' hPc11 hSp11 hA3_11 hMem11_out hMem11_ra hNonStk11
    let evs := evsPre ++ evsC2 ++ evsMid ++ evsTail
    have hWalkAll : ∀ d mEnd sEnd evsRest,
        SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
        SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest) := fun d mEnd sEnd evsRest hWRest => by
      have h1 := hWalkPreMid d mEnd sEnd (evsTail ++ evsRest) (hWalkTail d mEnd sEnd evsRest hWRest)
      simpa [evs, List.append_assoc] using h1
    have hLenAll : evs.length = Lantern.RISCV64.lantern_get_max_effective_balance.stepBound m ⟨a.preset, a.validator, 0⟩ := by
      have hc0 : HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, 0⟩ = true := hc
      simp only [evs, evsPre, evsMid, List.length_append, List.length_cons, List.length_nil, hLenC2, hLenTail,
        Lantern.RISCV64.lantern_get_max_effective_balance.stepBound,
        Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.stepBound, hc0, ↓reduceIte]
    have hStkAll : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
      intro ev hev; simp only [evs, List.mem_append] at hev
      rcases hev with ((hp | hc2m) | hm) | ht
      · exact hStkPre ev hp
      · exact hStkC2 ev hc2m
      · exact hStkMid ev hm
      · exact hStkTail ev ht
    have hSpF' : fCpu.reg 2#5 = sIn.reg 2#5 := hSpF.trans hSp32_add32
    have hPresAll : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r) := by
      intro r hr
      by_cases h2 : r = 2
      · subst h2; exact hSpF'
      · exact (hPresTail r hr h2).trans (by rw [hs11_def, cpu_with_pc_reg]; exact hPresPre10 r hr h2)
    have hUnchAll : ∀ p, ¬Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 48#64).toNat 48 p → fCpu.mem p = sIn.mem p := fun p h1 h2 => by
      rw [hUnchTail p h1, hMem11_eq]; exact hMemF2_outside p h2
    have hReadsAll : dataBytes e false evs =
        (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) := by
      simp only [evs, dataBytes_append, hReadsPre, hReadsC2, hReadsMid, hReadsTail,
        List.nil_append, List.append_nil]
    have hWritesAll : dataBytes e true evs = [] := by
      simp only [evs, dataBytes_append, hWritesPre, hWritesC2, hWritesMid, hWritesTail, List.append_nil]
    have hCallsAll : calls e evs = [e.calleeName c2Base, e.calleeName c3Base] := by
      simp only [evs, calls_append, hCallsPre, hCallsC2, hCallsMid, hCallsTail, List.append_nil]
      rfl
    exact ⟨fSail, fCpu, evs, hWalkAll, hBF, hAF, hLenAll, hStkAll, hPcF, hSpF', hA0F, hPresAll,
      hOutF, hUnchAll, hNonStkF, hReadsAll, hWritesAll, hCallsAll⟩
  · have hPc11 : s11.pc = gmbBase + BitVec.ofNat 64 30 := by
      rw [hs11_def]; dsimp only
      have heq0 : ¬(s10.reg 12#5 ≠ 0#64) := by rw [hA2_10, hA2_7, Bool.eq_false_iff.mpr hc]; decide
      simp [heq0, cpuAdvance_pc, hPc10, BitVec.add_assoc]
    have hSp11 : s11.reg 2#5 = sIn.reg 2#5 - 32#64 := by rw [hs11_def, cpu_with_pc_reg]; exact hSp10
    -- Step 11: gmb +30 lui a3, 0x1dd (gmbInst7)
    have hw32_11 : readValue s11.mem s11.pc 4 = 0x001dd6b7#32 := by
      rw [hPc11, read32_gmb s11 gmbBase hiC2 loC2 30 (by decide) (hMemGmb hNonStk11)]
      simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
    have hnrvc_11 : isRVC (readValue s11.mem s11.pc 2) = false := by
      rw [hPc11, read16_gmb s11 gmbBase hiC2 loC2 30 (by decide) (hMemGmb hNonStk11)]
      simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
    obtain ⟨m12, hs11, hB12, hA12⟩ :=
      step_base_gpr m11 s11 gmbBase 52 30 (by decide) (by decide) 0x001dd6b7#32 gmbInst7 13#5
        (((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64)
        (gmbDec7 m11 hB11) hw32_11 hnrvc_11
        (exec_UTYPE_LUI (setNextPC m11 (cpuAdvance s11 4).pc) 0x001dd#20 13#5) rfl
        hB11 hA11' hGmbWin hGmbBase2 hGmbImgRead hPc11
    obtain ⟨s12, h_our11⟩ : ∃ s12, s12 = cpuStep s11 gmbInst7 := ⟨_, rfl⟩
    have hA12' : StateAgrees e.canRead m12 s12 := by rwa [← h_our11] at hA12
    have hs12_def : s12 = cpuPut (cpuAdvance s11 4) 13#5 (((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64) := by
      rw [h_our11]; rfl
    have hPc12 : s12.pc = gmbBase + BitVec.ofNat 64 34 := by
      rw [hs12_def, cpuPut_pc, cpuAdvance_pc, hPc11, BitVec.add_assoc]; rfl
    have hSp12 : s12.reg 2#5 = sIn.reg 2#5 - 32#64 := by
      rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp11
    have hA3_12 : s12.reg 13#5 = ((0x001dd#20 : BitVec 20) +++ 0#12).signExtend 64 := by
      rw [hs12_def, cpuPut_reg]; rfl
    have hMem12_eq : s12.mem = f2Cpu.mem := by rw [hs12_def, cpuPut_mem, cpuAdvance_mem, hMem11_eq]
    have hNonStk12 : ∀ p, ¬stack e p → s12.mem p = m p := fun p hp => hMem12_eq ▸ hNonStkF2 p hp
    -- Step 12: gmb +34 addi a3, a3, -0x29b (gmbInst8)
    have hw32_12 : readValue s12.mem s12.pc 4 = 0xd6568693#32 := by
      rw [hPc12, read32_gmb s12 gmbBase hiC2 loC2 34 (by decide) (hMemGmb hNonStk12)]
      simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
    have hnrvc_12 : isRVC (readValue s12.mem s12.pc 2) = false := by
      rw [hPc12, read16_gmb s12 gmbBase hiC2 loC2 34 (by decide) (hMemGmb hNonStk12)]
      simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
    obtain ⟨m13, hs12, hB13, hA13⟩ :=
      step_base_gpr m12 s12 gmbBase 52 34 (by decide) (by decide) 0xd6568693#32 gmbInst8 13#5
        (s12.reg 13#5 + (0xd65#12 : BitVec 12).signExtend 64)
        (gmbDec8 m12 hB12) hw32_12 hnrvc_12
        (exec_ITYPE (setNextPC m12 (cpuAdvance s12 4).pc) s12 (hA12'.regs.next _) 0xd65#12 13#5 13#5 .ADDI) rfl
        hB12 hA12' hGmbWin hGmbBase2 hGmbImgRead hPc12
    obtain ⟨s13, h_our12⟩ : ∃ s13, s13 = cpuStep s12 gmbInst8 := ⟨_, rfl⟩
    have hA13' : StateAgrees e.canRead m13 s13 := by rwa [← h_our12] at hA13
    have hs13_def : s13 = cpuPut (cpuAdvance s12 4) 13#5 (s12.reg 13#5 + (0xd65#12 : BitVec 12).signExtend 64) := by
      rw [h_our12]; rfl
    have hPc13 : s13.pc = gmbBase + BitVec.ofNat 64 38 := by
      rw [hs13_def, cpuPut_pc, cpuAdvance_pc, hPc12, BitVec.add_assoc]; rfl
    have hSp13 : s13.reg 2#5 = sIn.reg 2#5 - 32#64 := by
      rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp12
    have hA3_13 : s13.reg 13#5 = 0x1dcd65#64 := by
      rw [hs13_def, cpuPut_reg]; simp only [show (13#5 = 0) = False from by decide, ↓reduceIte, hA3_12]
      exact signExtend_20_12
    have hMem13_eq : s13.mem = f2Cpu.mem := by rw [hs13_def, cpuPut_mem, cpuAdvance_mem, hMem12_eq]
    have hNonStk13 : ∀ p, ¬stack e p → s13.mem p = m p := fun p hp => hMem13_eq ▸ hNonStkF2 p hp
    -- Step 13: gmb +38 c.slli a3, 14 (gmbInst11 = 0x06ba)
    have hWin4_13 : is_aligned_vaddr (.Virtaddr s13.pc) 4 = true → RAMWindow s13.pc 4 := fun h => by
      have hm4 : s13.pc.toNat % 4 = 0 := mod4_of_aligned4 s13.pc h
      have hnw := hGmbWin.noWrap
      rw [hPc13, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 38 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
      omega
    have hSpan2_13 : canReadSpan e.canRead s13.pc 2 = true := by
      apply canReadSpan_of; intro j hj; apply hGmbImgRead
      rw [hPc13, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hGmbWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 38 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    have hSpan4_13 : is_aligned_vaddr (.Virtaddr s13.pc) 4 = true → canReadSpan e.canRead s13.pc 4 = true := fun h => by
      have hm4 : s13.pc.toNat % 4 = 0 := mod4_of_aligned4 s13.pc h
      have hnw := hGmbWin.noWrap
      rw [hPc13, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 38 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
      omega
    have hw16_13 : readValue s13.mem s13.pc 2 = 0x06ba#16 := by
      rw [hPc13, read16_gmb s13 gmbBase hiC2 loC2 38 (by decide) (hMemGmb hNonStk13)]
      simp [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.linkedByte]; decide
    obtain ⟨m14, hs13, hB14, hA14⟩ :=
      step_c_slli_gen m13 s13 gmbBase 52 38 (by decide) (by decide) 14#6 0x06ba#16 gmbInst11 13#5
        (gmbDec11 m13 hB13) hw16_13 (by decide) rfl rfl
        hB13 hA13' hGmbWin hGmbBase2 hSpan2_13 hWin4_13 hSpan4_13 hPc13
    obtain ⟨s14, h_our13⟩ : ∃ s14, s14 = cpuStep s13 gmbInst11 := ⟨_, rfl⟩
    have hA14' : StateAgrees e.canRead m14 s14 := by rwa [← h_our13] at hA14
    have hs14_def : s14 = cpuPut (cpuAdvance s13 2) 13#5 (s13.reg 13#5 <<< 14) := by rw [h_our13]; rfl
    have hPc14 : s14.pc = gmbBase + BitVec.ofNat 64 40 := by
      rw [hs14_def, cpuPut_pc, cpuAdvance_pc, hPc13, BitVec.add_assoc]; rfl
    have hSp14 : s14.reg 2#5 = sIn.reg 2#5 - 32#64 := by
      rw [hs14_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp13
    have hA3_14 : s14.reg 13#5 = BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) := by
      rw [hs14_def, cpuPut_reg]; simp only [show (13#5 = 0) = False from by decide, ↓reduceIte, hA3_13, val_noncomp_shift]
      rw [GetMaxEffectiveBalance.maxEffectiveBalance_eq _ m a.validator a.out, Bool.eq_false_iff.mpr hc]; rfl
    have hMem14_eq : s14.mem = f2Cpu.mem := by rw [hs14_def, cpuPut_mem, cpuAdvance_mem, hMem13_eq]
    have hNonStk14 : ∀ p, ¬stack e p → s14.mem p = m p := fun p hp => hMem14_eq ▸ hNonStkF2 p hp
    have hMem14_out : ∀ j < 8, s14.mem (sIn.reg 2#5 - 32#64 + BitVec.ofNat 64 j) = (addr tmpOut).extractLsb' (8 * j) 8 := by
      intro j hj; rw [hMem14_eq]; exact hMemF2_out j hj
    have hMem14_ra : ∀ j < 8, s14.mem (sIn.reg 2#5 - 32#64 + 16#64 + BitVec.ofNat 64 j) = retPc.extractLsb' (8 * j) 8 := by
      intro j hj; rw [hMem14_eq]; exact hMemF2_ra j hj
    obtain ⟨fSail, fCpu, evsTail, hWalkTail, hBF, hAF, hLenTail, hStkTail,
        hPcF, hSpF, hA0F, hPresTail, hOutF, hUnchTail, hNonStkF, hReadsTail, hWritesTail, hCallsTail⟩ :=
      eval_gmb_tail e m a hadmBase gmbBase retPc hiC2 loC2 tmpOut (sIn.reg 2#5 - 32#64)
        hCR hGmbWin hGmbAlign hGmbProps hMemInitGmb hTmpSub hTmpAlign hTmpFit
        (fun p hp hw => hTmpNotInFrame p hp (by unfold Within at hw ⊢; rw [hSp48_nat]; rw [hSp32_nat] at hw; omega))
        hSpSub112 (by rw [hSp32_nat]; omega) hFrameGmb32 (by rw [hSp32_nat]; omega) (by rw [hSp32_nat]; omega) hRaMod
        m14 s14 hB14 hA14' hPc14 hSp14 hA3_14 hMem14_out hMem14_ra hNonStk14
    let evsMid1 : List Event := [mkEvent s11 gmbInst7, mkEvent s12 gmbInst8, mkEvent s13 gmbInst11]
    let evs := evsPre ++ evsC2 ++ evsMid ++ evsMid1 ++ evsTail
    have hWalkAll : ∀ d mEnd sEnd evsRest,
        SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
        SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest) := fun d mEnd sEnd evsRest hWRest => by
      have hm1 : SailDWalk e.canRead (d + 1) m11 s11 mEnd sEnd (evsMid1 ++ (evsTail ++ evsRest)) :=
        SailDWalk.step (by decide) (by decide) hs11 h_our11 hA12'
          (SailDWalk.step (by decide) (by decide) hs12 h_our12 hA13'
            (SailDWalk.step (by decide) (by decide) hs13 h_our13 hA14'
              (hWalkTail d mEnd sEnd evsRest hWRest)))
      have h1 := hWalkPreMid d mEnd sEnd (evsMid1 ++ (evsTail ++ evsRest)) hm1
      simpa [evs, List.append_assoc] using h1
    have hLenAll : evs.length = Lantern.RISCV64.lantern_get_max_effective_balance.stepBound m ⟨a.preset, a.validator, 0⟩ := by
      have hc0 : HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, 0⟩ = false := Bool.eq_false_iff.mpr hc
      simp only [evs, evsPre, evsMid, evsMid1, List.length_append, List.length_cons, List.length_nil, hLenC2, hLenTail,
        Lantern.RISCV64.lantern_get_max_effective_balance.stepBound,
        Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.stepBound, hc0, Bool.false_eq_true, ↓reduceIte]
    have hStkMid1 : ∀ ev ∈ evsMid1, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
      intro ev hev; simp only [evsMid1, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · simpa [mkEvent, hSp11] using hSpSub128_32
      · simpa [mkEvent, hSp12] using hSpSub128_32
      · simpa [mkEvent, hSp13] using hSpSub128_32
    have hStkAll : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
      intro ev hev; simp only [evs, List.mem_append] at hev
      rcases hev with (((hp | hc2m) | hm) | hm1) | ht
      · exact hStkPre ev hp
      · exact hStkC2 ev hc2m
      · exact hStkMid ev hm
      · exact hStkMid1 ev hm1
      · exact hStkTail ev ht
    have hSpF' : fCpu.reg 2#5 = sIn.reg 2#5 := hSpF.trans hSp32_add32
    have hPresAll : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r) := by
      intro r hr
      by_cases h2 : r = 2
      · subst h2; exact hSpF'
      · obtain ⟨hn0, _, _, _, _, _, _, _, hn13⟩ := lp64d_preserved_ne r hr h2
        have hs14_pres : s14.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r) := by
          rw [hs14_def, cpuPut_reg_ne _ hn0 hn13, cpuAdvance_reg,
            hs13_def, cpuPut_reg_ne _ hn0 hn13, cpuAdvance_reg,
            hs12_def, cpuPut_reg_ne _ hn0 hn13, cpuAdvance_reg,
            hs11_def, cpu_with_pc_reg]
          exact hPresPre10 r hr h2
        exact (hPresTail r hr h2).trans hs14_pres
    have hUnchAll : ∀ p, ¬Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 48#64).toNat 48 p → fCpu.mem p = sIn.mem p := fun p h1 h2 => by
      rw [hUnchTail p h1, hMem14_eq]; exact hMemF2_outside p h2
    have hdaM1_0 : dataAccessesAt s11 gmbInst7 = [] := rfl
    have hdaM1_1 : dataAccessesAt s12 gmbInst8 = [] := rfl
    have hdaM1_2 : dataAccessesAt s13 gmbInst11 = [] := rfl
    have hReadsMid1 : dataBytes e false evsMid1 = [] := by
      dsimp only [evsMid1, dataBytes, mkEvent]
      rw [hdaM1_0, hdaM1_1, hdaM1_2]; simp
    have hWritesMid1 : dataBytes e true evsMid1 = [] := by
      dsimp only [evsMid1, dataBytes, mkEvent]
      rw [hdaM1_0, hdaM1_1, hdaM1_2]; simp
    have hCallsMid1 : calls e evsMid1 = [] := by
      dsimp only [evsMid1, calls, mkEvent, targetAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
      rfl
    have hReadsAll : dataBytes e false evs =
        (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) := by
      simp only [evs, dataBytes_append, hReadsPre, hReadsC2, hReadsMid, hReadsMid1, hReadsTail,
        List.nil_append, List.append_nil]
    have hWritesAll : dataBytes e true evs = [] := by
      simp only [evs, dataBytes_append, hWritesPre, hWritesC2, hWritesMid, hWritesMid1, hWritesTail, List.append_nil]
    have hCallsAll : calls e evs = [e.calleeName c2Base, e.calleeName c3Base] := by
      simp only [evs, calls_append, hCallsPre, hCallsC2, hCallsMid, hCallsMid1, hCallsTail, List.append_nil]
      rfl
    exact ⟨fSail, fCpu, evs, hWalkAll, hBF, hAF, hLenAll, hStkAll, hPcF, hSpF', hA0F, hPresAll,
      hOutF, hUnchAll, hNonStkF, hReadsAll, hWritesAll, hCallsAll⟩

set_option maxHeartbeats 2000000 in
private theorem eval_exec_phase (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (execBase c1Base c2Base c3Base retPc : Addr)
    (hiE1 hiE2 hiC3 : BitVec 20) (loE1 loE2 loC3 : BitVec 12) (tmpOut : Nat)
    (hCR : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (_hExecName : e.calleeName execBase = "lantern_has_execution_withdrawal_credential")
    (hC1Name : e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential")
    (hC2Name : e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential")
    (hC3Name : e.calleeName c3Base = "lantern_is_compounding_withdrawal_credential")
    (hRelocE1 : (execBase + 10#64 + (hiE1.signExtend 64 <<< 12)) + loE1.signExtend 64 = c1Base)
    (hRelocE2 : (execBase + 28#64 + (hiE2.signExtend 64 <<< 12)) + loE2.signExtend 64 = c2Base)
    (hRelocC3 : (c2Base + 8#64 + (hiC3.signExtend 64 <<< 12)) + loC3.signExtend 64 = c3Base)
    (hExecWin : RAMWindow execBase 56) (hExecAlign : execBase.toNat % 4 = 0)
    (hExecProps : ∀ p, Within execBase.toNat 56 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hMemInitExec : ∀ i < 56, e.cpu.mem (execBase + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte hiE1 loE1 hiE2 loE2 i)
    (hC1Win : RAMWindow c1Base 16) (hC1Align : c1Base.toNat % 4 = 0)
    (hC1Props : ∀ p, Within c1Base.toNat 16 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hMemInitC1 : ∀ i < 16, e.cpu.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec)
    (hC2Win : RAMWindow c2Base 24) (hC2Align : c2Base.toNat % 4 = 0)
    (hC2Pad22 : e.canRead (c2Base + 22#64) 1 = true) (hC2Pad23 : e.canRead (c2Base + 23#64) 1 = true)
    (hC2Props : ∀ p, Within c2Base.toNat 22 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hC2Disj3 : ∀ p, Within c2Base.toNat 24 p → ¬Within c3Base.toNat 16 p)
    (hMemInitC2 : ∀ i < 22, e.cpu.mem (c2Base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hiC3 loC3 i)
    (hC3Win : RAMWindow c3Base 16) (hC3Align : c3Base.toNat % 4 = 0)
    (hC3Props : ∀ p, Within c3Base.toNat 16 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hMemInitC3 : ∀ i < 16, e.cpu.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec)
    (hTmpSub : ∀ p, Within tmpOut 8 p → stack e p)
    (hTmpAlign : tmpOut % 8 = 0) (hTmpFit : Fits tmpOut 8)
    (hTmpApartVal : Apart tmpOut 8 a.validator 128)
    (hStackBound : e.bound = 128)
    (mIn : SailMachine) (sIn : CPU)
    (hBIn : ScalarBoard mIn) (hAIn : StateAgrees e.canRead mIn sIn)
    (hPcIn : sIn.pc = execBase) (hRaIn : sIn.reg 1#5 = retPc) (hRaMod : retPc.toNat % 2 = 0)
    (hSpSub : (e.cpu.reg 2#5).toNat - (sIn.reg 2#5).toNat ≤ 64)
    (hSpLe : (sIn.reg 2#5).toNat ≤ (e.cpu.reg 2#5).toNat)
    (hSpFrame : ∀ p, Within (sIn.reg 2#5 - 64#64).toNat 64 p → stack e p)
    (hTmpNotInFrame : ∀ p, Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 64#64).toNat 64 p)
    (hSpRAM : 0x80000000 + 64 ≤ (sIn.reg 2#5).toNat ∧ (sIn.reg 2#5).toNat ≤ 0x100000000)
    (hSpAlign : (sIn.reg 2#5).toNat % 16 = 0)
    (hA0In : sIn.reg 10#5 = addr a.validator) (hA1In : sIn.reg 11#5 = addr tmpOut)
    (hNonStk : ∀ p, ¬stack e p → sIn.mem p = m p) :
    ∃ (fSail : SailMachine) (fCpu : CPU) (evs : List Event),
      (∀ d mEnd sEnd evsRest,
        SailDWalk e.canRead d fSail fCpu mEnd sEnd evsRest →
        SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest)) ∧
      ScalarBoard fSail ∧ StateAgrees e.canRead fSail fCpu ∧
      evs.length = Lantern.RISCV64.lantern_has_execution_withdrawal_credential.stepBound m ⟨a.validator, 0⟩ ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
      fCpu.pc = retPc ∧
      fCpu.reg 2#5 = sIn.reg 2#5 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r)) ∧
      HoldsU64 fCpu.mem tmpOut (if HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ then 1 else 0) ∧
      (∀ p, ¬Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 64#64).toNat 64 p → fCpu.mem p = sIn.mem p) ∧
      (∀ p, ¬stack e p → fCpu.mem p = m p) ∧
      dataBytes e false evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])
        else
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])) ∧
      dataBytes e true evs = [] ∧
      calls e evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          [e.calleeName c1Base]
        else
          [e.calleeName c1Base, e.calleeName c2Base, e.calleeName c3Base]) := by
  have hExecImgRead : ∀ p, Within execBase.toNat 56 p → e.canRead p 1 = true := fun p hp => (hExecProps p hp).1
  have hExecBase2 : execBase.toNat % 2 = 0 := by omega
  have hC1Base2 : c1Base.toNat % 2 = 0 := by omega
  have hC2Base2 : c2Base.toNat % 2 = 0 := by omega
  have hMemExec : ∀ {s : CPU}, (∀ p, ¬stack e p → s.mem p = m p) → ∀ i < 56,
      s.mem (execBase + BitVec.ofNat 64 i) =
        Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte hiE1 loE1 hiE2 loE2 i := by
    intro s hs i hi
    have hew : Within execBase.toNat 56 (execBase + BitVec.ofNat 64 i) := by
      unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hs _ (hExecProps _ hew).2.1]
    exact (hadmBase.memory _).symm.trans (hMemInitExec i hi)
  have h64le : (64#64 : BitVec 64) ≤ sIn.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have h48le : (48#64 : BitVec 64) ≤ sIn.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hSp64_nat : (sIn.reg 2#5 - 64#64).toNat = (sIn.reg 2#5).toNat - 64 := by
    rw [BitVec.toNat_sub_of_le h64le]; rfl
  have hSp48_nat : (sIn.reg 2#5 - 48#64).toNat = (sIn.reg 2#5).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le h48le]; rfl
  have hSp48_8_nat : (sIn.reg 2#5 - 48#64 + 8#64).toNat = (sIn.reg 2#5).toNat - 40 := by
    rw [BitVec.toNat_add, hSp48_nat, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hSp48_16_nat : (sIn.reg 2#5 - 48#64 + 16#64).toNat = (sIn.reg 2#5).toNat - 32 := by
    rw [BitVec.toNat_add, hSp48_nat, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hSp48_32_nat : (sIn.reg 2#5 - 48#64 + 32#64).toNat = (sIn.reg 2#5).toNat - 16 := by
    rw [BitVec.toNat_add, hSp48_nat, show (32#64 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hSp48_sub16 : sIn.reg 2#5 - 48#64 - 16#64 = sIn.reg 2#5 - 64#64 := by
    apply BitVec.eq_of_toNat_eq
    have h16le : (16#64 : BitVec 64) ≤ sIn.reg 2#5 - 48#64 :=
      BitVec.le_def.mpr (by rw [hSp48_nat, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega)
    rw [BitVec.toNat_sub_of_le h16le, hSp48_nat, hSp64_nat, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
  have hSpSub112 : (e.cpu.reg 2#5).toNat - (sIn.reg 2#5 - 48#64).toNat ≤ 112 := by rw [hSp48_nat]; omega
  have hSpSub128_48 : (e.cpu.reg 2#5 - (sIn.reg 2#5 - 48#64)).toNat ≤ 128 := by
    have hle : sIn.reg 2#5 - 48#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [hSp48_nat]; omega)
    rw [BitVec.toNat_sub_of_le hle, hSp48_nat]; omega
  have hSpFrameSub : ∀ {off len : Nat}, off + len ≤ 64 →
      ∀ p, Within ((sIn.reg 2#5 - 64#64).toNat + off) len p → stack e p := by
    intro off len hlen p hp; apply hSpFrame; unfold Within at hp ⊢; omega
  have hFrameC2 : ∀ p, Within (sIn.reg 2#5 - 48#64 - 16#64).toNat 16 p → stack e p := by
    rw [hSp48_sub16]; intro p hp; exact hSpFrameSub (off := 0) (len := 16) (by omega) p (by simpa using hp)
  have hSp48_add48 : sIn.reg 2#5 - 48#64 + 48#64 = sIn.reg 2#5 := BitVec.sub_add_cancel _ _
  let c1Out : Nat := (sIn.reg 2#5).toNat - 32
  have hc1Out_fit : Fits c1Out 8 := by unfold Fits; dsimp only [c1Out]; omega
  have hc1Out_align : c1Out % 8 = 0 := by dsimp only [c1Out]; omega
  have hc1Out_addr : addr c1Out = sIn.reg 2#5 - 48#64 + 16#64 := by
    apply BitVec.eq_of_toNat_eq; dsimp only [addr, c1Out]
    rw [BitVec.toNat_ofNat, show ((sIn.reg 2#5).toNat - 32) % 2 ^ 64 = (sIn.reg 2#5).toNat - 32 from Nat.mod_eq_of_lt (by omega), hSp48_16_nat]
  have hc1Out_sub : ∀ p, Within c1Out 8 p → stack e p := fun p hp =>
    hSpFrameSub (off := 32) (len := 8) (by omega) p (by
      unfold Within at hp ⊢; rw [hSp64_nat]; dsimp only [c1Out] at hp; omega)
  have hc1Out_apartVal : Apart c1Out 8 a.validator 128 := by
    by_cases h1 : c1Out + 8 ≤ a.validator
    · exact Or.inl h1
    · by_cases h2 : a.validator + 128 ≤ c1Out
      · exact Or.inr h2
      · exfalso
        let overlap := max c1Out a.validator
        have hov_c1 : Within c1Out 8 (addr overlap) := by
          unfold Within; dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hc1Out_fit; omega)]
          dsimp only [overlap]; omega
        have hov_val : Within a.validator 128 (addr overlap) := by
          unfold Within; have hvf := hEnt.2.2.1; unfold Fits at hvf
          dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [overlap]; omega)]
          dsimp only [overlap]; omega
        exact (hadmBase.stackApart _ (hc1Out_sub _ hov_c1)).2.1 (Or.inl hov_val)
  have hc1Out_not0 : ∀ p, Within c1Out 8 p → ¬Within (sIn.reg 2#5 - 48#64).toNat 8 p := fun p h1 h2 => by
    unfold Within at h1 h2; dsimp only [c1Out] at h1; rw [hSp48_nat] at h2; omega
  have hc1Out_not8 : ∀ p, Within c1Out 8 p → ¬Within (sIn.reg 2#5 - 48#64 + 8#64).toNat 8 p := fun p h1 h2 => by
    unfold Within at h1 h2; dsimp only [c1Out] at h1; rw [hSp48_8_nat] at h2; omega
  have hc1Out_not32 : ∀ p, Within c1Out 8 p → ¬Within (sIn.reg 2#5 - 48#64 + 32#64).toNat 8 p := fun p h1 h2 => by
    unfold Within at h1 h2; dsimp only [c1Out] at h1; rw [hSp48_32_nat] at h2; omega
  have hTmpNotInC2Frame : ∀ p, Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 48#64 - 16#64).toNat 16 p := by
    rw [hSp48_sub16]; intro p hp hw; exact hTmpNotInFrame p hp (by unfold Within at hw ⊢; rw [hSp64_nat] at hw ⊢; omega)
  have hTmpNot0 : ∀ p, Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 48#64).toNat 8 p := fun p hp hw =>
    hTmpNotInFrame p hp (by unfold Within at hw ⊢; rw [hSp48_nat] at hw; rw [hSp64_nat]; omega)
  have hTmpNot8 : ∀ p, Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 48#64 + 8#64).toNat 8 p := fun p hp hw =>
    hTmpNotInFrame p hp (by unfold Within at hw ⊢; rw [hSp48_8_nat] at hw; rw [hSp64_nat]; omega)
  have hTmpNot32 : ∀ p, Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 48#64 + 32#64).toNat 8 p := fun p hp hw =>
    hTmpNotInFrame p hp (by unfold Within at hw ⊢; rw [hSp48_32_nat] at hw; rw [hSp64_nat]; omega)
  -- Step 0: exec +0 c.addi16sp -48 (execInst0 = 0x7179)
  have hWin4_0 : is_aligned_vaddr (.Virtaddr sIn.pc) 4 = true → RAMWindow sIn.pc 4 := fun _ => by
    rw [hPcIn]; simpa only [BitVec.add_zero] using hExecWin.offset (k := 0) (size := 4) (by decide)
  have hSpan2_0 : canReadSpan e.canRead sIn.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hExecImgRead
    rw [hPcIn]; unfold Within; have hnw := hExecWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
      show (execBase.toNat + j) % 2 ^ 64 = execBase.toNat + j from Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_0 : is_aligned_vaddr (.Virtaddr sIn.pc) 4 = true → canReadSpan e.canRead sIn.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hExecImgRead
    rw [hPcIn]; unfold Within; have hnw := hExecWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
      show (execBase.toNat + j) % 2 ^ 64 = execBase.toNat + j from Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_0 : readValue sIn.mem sIn.pc 2 = 0x7179#16 := by
    rw [hPcIn, ← BitVec.add_zero execBase, read16_exec sIn execBase hiE1 loE1 hiE2 loE2 0 (by decide) (hMemExec hNonStk)]
    simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
  have hexec0 : (executeSupported (.Make_instruction_I (.ITYPE ((61#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI)))).run
      (setNextPC mIn (cpuAdvance sIn 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC mIn (cpuAdvance sIn 2).pc) 2#5
        (sIn.reg 2#5 + (((61#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))) := by
    have h := exec_ITYPE (setNextPC mIn (cpuAdvance sIn 2).pc) sIn (hAIn.regs.next _)
      ((61#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
    dsimp only at h; exact h
  obtain ⟨m1, hs0, hB1, hA1⟩ :=
    step_c_gpr_expanded mIn sIn execBase 56 0 (by decide) (by decide) 0x7179#16 execInst0
      (.Make_instruction_I (.ITYPE ((61#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI)))
      2#5 (sIn.reg 2#5 + (((61#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))
      (execDec0 mIn hBIn) hw16_0 (by decide) rfl hexec0 rfl
      hBIn hAIn hExecWin hExecBase2 hSpan2_0 hWin4_0 hSpan4_0 (hPcIn.trans (BitVec.add_zero _).symm)
  obtain ⟨s1, h_our0⟩ : ∃ s1, s1 = cpuStep sIn execInst0 := ⟨_, rfl⟩
  have hA1' : StateAgrees e.canRead m1 s1 := by rwa [← h_our0] at hA1
  have hs1_def : s1 = cpuPut (cpuAdvance sIn 2) 2#5 (sIn.reg 2#5 + (((61#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) := by
    rw [h_our0]; rfl
  have hPc1 : s1.pc = execBase + BitVec.ofNat 64 2 := by rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPcIn]
  have hSp1 : s1.reg 2#5 = sIn.reg 2#5 - 48#64 := by
    rw [hs1_def, cpuPut_reg]; simp only [show (2#5 = 0) = False from by decide, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le h48le, show (48#64 : BitVec 64).toNat = 48 from rfl,
      show (((61#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64 : BitVec 64).toNat = 2 ^ 64 - 48 from rfl]
    omega
  have hRa1 : s1.reg 1#5 = retPc := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRaIn
  have hA0_1 : s1.reg 10#5 = addr a.validator := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0In
  have hA1_1 : s1.reg 11#5 = addr tmpOut := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1In
  have hMem1_eq : s1.mem = sIn.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk1 : ∀ p, ¬stack e p → s1.mem p = m p := fun p hp => hMem1_eq ▸ hNonStk p hp
  -- Step 1: exec +2 c.sdsp ra, 32(sp) (execInst1 = 0xf006)
  have hWin4_1 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → RAMWindow s1.pc 4 := fun h => by
    have hm4 := mod4_of_aligned4 s1.pc h; have hnw := hExecWin.noWrap
    rw [hPc1, BitVec.toNat_add, BitVec.toNat_ofNat, show (2 : Nat) % 2 ^ 64 = 2 from by decide,
      show (execBase.toNat + 2) % 2 ^ 64 = execBase.toNat + 2 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
  have hSpan2_1 : canReadSpan e.canRead s1.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hExecImgRead
    rw [hPc1, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2 + j) % 2 ^ 64 = 2 + j from Nat.mod_eq_of_lt (by omega),
      show (execBase.toNat + (2 + j)) % 2 ^ 64 = execBase.toNat + (2 + j) from Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_1 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan e.canRead s1.pc 4 = true := fun h => by
    have hm4 := mod4_of_aligned4 s1.pc h; have hnw := hExecWin.noWrap
    rw [hPc1, BitVec.toNat_add, BitVec.toNat_ofNat, show (2 : Nat) % 2 ^ 64 = 2 from by decide,
      show (execBase.toNat + 2) % 2 ^ 64 = execBase.toNat + 2 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
  have hw16_1 : readValue s1.mem s1.pc 2 = 0xf006#16 := by
    rw [hPc1, read16_exec s1 execBase hiE1 loE1 hiE2 loE2 2 (by decide) (hMemExec hNonStk1)]
    simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
  have hWin1 : RAMWindow (s1.reg 2#5 + (32#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hSp1]
    unfold RAMWindow; rw [hSp48_32_nat]; omega
  have hAlign1 : (s1.reg 2#5 + (32#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hSp1, hSp48_32_nat]; omega
  have hcpu1 : cpuStep s1 execInst1 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + (32#12 : BitVec 12).signExtend 64) (s1.reg 1#5) } := by
    simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep, exec_store64Mem_eq,
      show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl]
  obtain ⟨m2, hs1, hB2, hA2⟩ :=
    step_c_sdsp_gen m1 s1 execBase 56 2 (by decide) (by decide) 0xf006#16 execInst1 1#5 32#12
      (execDec1 m1 hB1) hw16_1 (by decide) rfl hcpu1
      hB1 hA1' hExecWin hExecBase2 hSpan2_1 hWin4_1 hSpan4_1 hPc1 hWin1 hAlign1
  obtain ⟨s2, h_our1⟩ : ∃ s2, s2 = cpuStep s1 execInst1 := ⟨_, rfl⟩
  have hA2' : StateAgrees e.canRead m2 s2 := by rwa [← h_our1] at hA2
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + 32#64) (s1.reg 1#5) } := by
    rw [h_our1]; simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep, exec_store64Mem_eq]
  have hPc2 : s2.pc = execBase + BitVec.ofNat 64 4 := by rw [hs2_def, cpuAdvance_pc, hPc1, BitVec.add_assoc]; rfl
  have hSp2 : s2.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp1
  have hA0_2 : s2.reg 10#5 = addr a.validator := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_1
  have hA1_2 : s2.reg 11#5 = addr tmpOut := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA1_1
  have hMem2_ra : ∀ j < 8, s2.mem (sIn.reg 2#5 - 48#64 + 32#64 + BitVec.ofNat 64 j) = retPc.extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs2_def]; dsimp only; rw [hSp1, hRa1]
    have hfit32 : Fits (sIn.reg 2#5 - 48#64 + 32#64).toNat 8 := by unfold Fits; rw [hSp48_32_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 48#64 + 32#64).toNat = sIn.reg 2#5 - 48#64 + 32#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have ha : sIn.reg 2#5 - 48#64 + 32#64 + BitVec.ofNat 64 j = addr ((sIn.reg 2#5 - 48#64 + 32#64).toNat + j) := by
      apply BitVec.eq_of_toNat_eq; dsimp only [addr]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((sIn.reg 2#5 - 48#64 + 32#64).toNat + j) % 2 ^ 64 = (sIn.reg 2#5 - 48#64 + 32#64).toNat + j from
          Nat.mod_eq_of_lt (by unfold Fits at hfit32; omega)]
    rw [ha]; have hsb := store64Mem_byte s1.mem (sIn.reg 2#5 - 48#64 + 32#64).toNat retPc hfit32 j hj
    rw [hsc] at hsb; exact hsb
  have hMem2_outside : ∀ p, ¬Within (sIn.reg 2#5 - 48#64 + 32#64).toNat 8 p → s2.mem p = sIn.mem p := fun p hnw => by
    rw [hs2_def]; dsimp only; rw [hSp1]
    have hfit32 : Fits (sIn.reg 2#5 - 48#64 + 32#64).toNat 8 := by unfold Fits; rw [hSp48_32_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 48#64 + 32#64).toNat = sIn.reg 2#5 - 48#64 + 32#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have hout := store64Mem_outside s1.mem (sIn.reg 2#5 - 48#64 + 32#64).toNat (s1.reg 1#5) hfit32 p hnw
    rw [hsc] at hout; rw [hout, hMem1_eq]
  have hNonStk2 : ∀ p, ¬stack e p → s2.mem p = m p := fun p hns => by
    rw [hMem2_outside p (fun hw => hns (hSpFrameSub (off := 48) (len := 8) (by omega) p (by
      unfold Within at hw ⊢; rw [hSp64_nat]; rw [hSp48_32_nat] at hw; omega))), hNonStk p hns]
  -- Step 2: exec +4 c.sdsp a0, 0(sp) (inst_sdsp_0_a0 = 0xe02a)
  have hWin4_2 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → RAMWindow s2.pc 4 := fun _ => by
    simpa only [← hPc2] using hExecWin.offset (k := 4) (size := 4) (by decide)
  have hSpan2_2 : canReadSpan e.canRead s2.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hExecImgRead
    rw [hPc2, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (4 + j) % 2 ^ 64 = 4 + j from Nat.mod_eq_of_lt (by omega),
      show (execBase.toNat + (4 + j)) % 2 ^ 64 = execBase.toNat + (4 + j) from Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_2 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan e.canRead s2.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hExecImgRead
    rw [hPc2, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (4 + j) % 2 ^ 64 = 4 + j from Nat.mod_eq_of_lt (by omega),
      show (execBase.toNat + (4 + j)) % 2 ^ 64 = execBase.toNat + (4 + j) from Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_2 : readValue s2.mem s2.pc 2 = 0xe02a#16 := by
    rw [hPc2, read16_exec s2 execBase hiE1 loE1 hiE2 loE2 4 (by decide) (hMemExec hNonStk2)]
    simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
  have hWin2 : RAMWindow (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp2]
    unfold RAMWindow; rw [hSp48_nat]; omega
  have hAlign2 : (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp2, hSp48_nat]; omega
  have hcpu2 : cpuStep s2 inst_sdsp_0_a0 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64) (s2.reg 10#5) } := by
    simp [cpuStep, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m3, hs2, hB3, hA3⟩ :=
    step_c_sdsp_gen m2 s2 execBase 56 4 (by decide) (by decide) 0xe02a#16 inst_sdsp_0_a0 10#5 0#12
      (dec_sdsp_0_a0 m2 hB2) hw16_2 (by decide) rfl hcpu2
      hB2 hA2' hExecWin hExecBase2 hSpan2_2 hWin4_2 hSpan4_2 hPc2 hWin2 hAlign2
  obtain ⟨s3, h_our2⟩ : ∃ s3, s3 = cpuStep s2 inst_sdsp_0_a0 := ⟨_, rfl⟩
  have hA3' : StateAgrees e.canRead m3 s3 := by rwa [← h_our2] at hA3
  have hs3_def : s3 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5) (s2.reg 10#5) } := by
    rw [h_our2]; rfl
  have hPc3 : s3.pc = execBase + BitVec.ofNat 64 6 := by rw [hs3_def, cpuAdvance_pc, hPc2, BitVec.add_assoc]; rfl
  have hSp3 : s3.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp2
  have hA1_3 : s3.reg 11#5 = addr tmpOut := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA1_2
  have hMem3_val : ∀ j < 8, s3.mem (sIn.reg 2#5 - 48#64 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs3_def]; dsimp only; rw [hSp2, hA0_2]
    have hfit0 : Fits (sIn.reg 2#5 - 48#64).toNat 8 := by unfold Fits; rw [hSp48_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 48#64).toNat = sIn.reg 2#5 - 48#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have ha : sIn.reg 2#5 - 48#64 + BitVec.ofNat 64 j = addr ((sIn.reg 2#5 - 48#64).toNat + j) := by
      apply BitVec.eq_of_toNat_eq; dsimp only [addr]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((sIn.reg 2#5 - 48#64).toNat + j) % 2 ^ 64 = (sIn.reg 2#5 - 48#64).toNat + j from
          Nat.mod_eq_of_lt (by unfold Fits at hfit0; omega)]
    rw [ha]; have hsb := store64Mem_byte s2.mem (sIn.reg 2#5 - 48#64).toNat (addr a.validator) hfit0 j hj
    rw [hsc] at hsb; exact hsb
  have hMem3_ra : ∀ j < 8, s3.mem (sIn.reg 2#5 - 48#64 + 32#64 + BitVec.ofNat 64 j) = retPc.extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs3_def]; dsimp only; rw [hSp2]
    have hfit0 : Fits (sIn.reg 2#5 - 48#64).toNat 8 := by unfold Fits; rw [hSp48_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 48#64).toNat = sIn.reg 2#5 - 48#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have hout := store64Mem_outside s2.mem (sIn.reg 2#5 - 48#64).toNat (s2.reg 10#5) hfit0
      (sIn.reg 2#5 - 48#64 + 32#64 + BitVec.ofNat 64 j) (fun hw => by
        unfold Within at hw; rw [BitVec.toNat_add (sIn.reg 2#5 - 48#64 + 32#64) (BitVec.ofNat 64 j), hSp48_32_nat, hSp48_nat, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 16 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 16 + j from Nat.mod_eq_of_lt (by omega)] at hw; omega)
    rw [hsc] at hout; rw [hout]; exact hMem2_ra j hj
  have hMem3_outside : ∀ p, ¬Within (sIn.reg 2#5 - 48#64).toNat 40 p → s3.mem p = sIn.mem p := fun p hnw => by
    rw [hs3_def]; dsimp only; rw [hSp2]
    have hfit0 : Fits (sIn.reg 2#5 - 48#64).toNat 8 := by unfold Fits; rw [hSp48_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 48#64).toNat = sIn.reg 2#5 - 48#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have hout := store64Mem_outside s2.mem (sIn.reg 2#5 - 48#64).toNat (s2.reg 10#5) hfit0 p (fun hw => hnw (by
      unfold Within at hw ⊢; omega))
    rw [hsc] at hout; rw [hout]
    exact hMem2_outside p (fun hw => hnw (by unfold Within at hw ⊢; rw [hSp48_32_nat] at hw; rw [hSp48_nat]; omega))
  have hNonStk3 : ∀ p, ¬stack e p → s3.mem p = m p := fun p hns => by
    rw [hMem3_outside p (fun hw => hns (hSpFrameSub (off := 16) (len := 40) (by omega) p (by
      unfold Within at hw ⊢; rw [hSp48_nat] at hw; rw [hSp64_nat]; omega))), hNonStk p hns]
  -- Step 3: exec +6 c.sdsp a1, 8(sp) (inst_sdsp_8_a1 = 0xe42e)
  have hWin4_3 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → RAMWindow s3.pc 4 := fun h => by
    have hm4 := mod4_of_aligned4 s3.pc h; have hnw := hExecWin.noWrap
    rw [hPc3, BitVec.toNat_add, BitVec.toNat_ofNat, show (6 : Nat) % 2 ^ 64 = 6 from by decide,
      show (execBase.toNat + 6) % 2 ^ 64 = execBase.toNat + 6 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
  have hSpan2_3 : canReadSpan e.canRead s3.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hExecImgRead
    rw [hPc3, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (6 + j) % 2 ^ 64 = 6 + j from Nat.mod_eq_of_lt (by omega),
      show (execBase.toNat + (6 + j)) % 2 ^ 64 = execBase.toNat + (6 + j) from Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_3 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan e.canRead s3.pc 4 = true := fun h => by
    have hm4 := mod4_of_aligned4 s3.pc h; have hnw := hExecWin.noWrap
    rw [hPc3, BitVec.toNat_add, BitVec.toNat_ofNat, show (6 : Nat) % 2 ^ 64 = 6 from by decide,
      show (execBase.toNat + 6) % 2 ^ 64 = execBase.toNat + 6 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
  have hw16_3 : readValue s3.mem s3.pc 2 = 0xe42e#16 := by
    rw [hPc3, read16_exec s3 execBase hiE1 loE1 hiE2 loE2 6 (by decide) (hMemExec hNonStk3)]
    simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
  have hWin3 : RAMWindow (s3.reg 2#5 + (8#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSp3]
    unfold RAMWindow; rw [hSp48_8_nat]; omega
  have hAlign3 : (s3.reg 2#5 + (8#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSp3, hSp48_8_nat]; omega
  have hcpu3 : cpuStep s3 inst_sdsp_8_a1 = { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 2#5 + (8#12 : BitVec 12).signExtend 64) (s3.reg 11#5) } := by
    simp [cpuStep, show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl]
  obtain ⟨m4, hs3, hB4, hA4⟩ :=
    step_c_sdsp_gen m3 s3 execBase 56 6 (by decide) (by decide) 0xe42e#16 inst_sdsp_8_a1 11#5 8#12
      (dec_sdsp_8_a1 m3 hB3) hw16_3 (by decide) rfl hcpu3
      hB3 hA3' hExecWin hExecBase2 hSpan2_3 hWin4_3 hSpan4_3 hPc3 hWin3 hAlign3
  obtain ⟨s4, h_our3⟩ : ∃ s4, s4 = cpuStep s3 inst_sdsp_8_a1 := ⟨_, rfl⟩
  have hA4' : StateAgrees e.canRead m4 s4 := by rwa [← h_our3] at hA4
  have hs4_def : s4 = { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 11#5) } := by
    rw [h_our3]; rfl
  have hPc4 : s4.pc = execBase + BitVec.ofNat 64 8 := by rw [hs4_def, cpuAdvance_pc, hPc3, BitVec.add_assoc]; rfl
  have hSp4 : s4.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs4_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp3
  have hA0_4 : s4.reg 10#5 = addr a.validator := by rw [hs4_def, cpu_with_mem_reg, cpuAdvance_reg]; rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_2
  have hMem4_val : ∀ j < 8, s4.mem (sIn.reg 2#5 - 48#64 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs4_def]; dsimp only; rw [hSp3]
    have hfit8 : Fits (sIn.reg 2#5 - 48#64 + 8#64).toNat 8 := by unfold Fits; rw [hSp48_8_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 48#64 + 8#64).toNat = sIn.reg 2#5 - 48#64 + 8#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have hout := store64Mem_outside s3.mem (sIn.reg 2#5 - 48#64 + 8#64).toNat (s3.reg 11#5) hfit8
      (sIn.reg 2#5 - 48#64 + BitVec.ofNat 64 j) (fun hw => by
        unfold Within at hw; rw [BitVec.toNat_add (sIn.reg 2#5 - 48#64) (BitVec.ofNat 64 j), hSp48_8_nat, hSp48_nat, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 48 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 48 + j from Nat.mod_eq_of_lt (by omega)] at hw; omega)
    rw [hsc] at hout; rw [hout]; exact hMem3_val j hj
  have hMem4_out : ∀ j < 8, s4.mem (sIn.reg 2#5 - 48#64 + 8#64 + BitVec.ofNat 64 j) = (addr tmpOut).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs4_def]; dsimp only; rw [hSp3, hA1_3]
    have hfit8 : Fits (sIn.reg 2#5 - 48#64 + 8#64).toNat 8 := by unfold Fits; rw [hSp48_8_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 48#64 + 8#64).toNat = sIn.reg 2#5 - 48#64 + 8#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have ha : sIn.reg 2#5 - 48#64 + 8#64 + BitVec.ofNat 64 j = addr ((sIn.reg 2#5 - 48#64 + 8#64).toNat + j) := by
      apply BitVec.eq_of_toNat_eq; dsimp only [addr]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((sIn.reg 2#5 - 48#64 + 8#64).toNat + j) % 2 ^ 64 = (sIn.reg 2#5 - 48#64 + 8#64).toNat + j from
          Nat.mod_eq_of_lt (by unfold Fits at hfit8; omega)]
    rw [ha]; have hsb := store64Mem_byte s3.mem (sIn.reg 2#5 - 48#64 + 8#64).toNat (addr tmpOut) hfit8 j hj
    rw [hsc] at hsb; exact hsb
  have hMem4_ra : ∀ j < 8, s4.mem (sIn.reg 2#5 - 48#64 + 32#64 + BitVec.ofNat 64 j) = retPc.extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs4_def]; dsimp only; rw [hSp3]
    have hfit8 : Fits (sIn.reg 2#5 - 48#64 + 8#64).toNat 8 := by unfold Fits; rw [hSp48_8_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 48#64 + 8#64).toNat = sIn.reg 2#5 - 48#64 + 8#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have hout := store64Mem_outside s3.mem (sIn.reg 2#5 - 48#64 + 8#64).toNat (s3.reg 11#5) hfit8
      (sIn.reg 2#5 - 48#64 + 32#64 + BitVec.ofNat 64 j) (fun hw => by
        unfold Within at hw; rw [BitVec.toNat_add (sIn.reg 2#5 - 48#64 + 32#64) (BitVec.ofNat 64 j), hSp48_32_nat, hSp48_8_nat, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 16 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 16 + j from Nat.mod_eq_of_lt (by omega)] at hw; omega)
    rw [hsc] at hout; rw [hout]; exact hMem3_ra j hj
  have hMem4_outside : ∀ p, ¬Within (sIn.reg 2#5 - 48#64).toNat 40 p → s4.mem p = sIn.mem p := fun p hnw => by
    rw [hs4_def]; dsimp only; rw [hSp3]
    have hfit8 : Fits (sIn.reg 2#5 - 48#64 + 8#64).toNat 8 := by unfold Fits; rw [hSp48_8_nat]; omega
    have hsc : addr (sIn.reg 2#5 - 48#64 + 8#64).toNat = sIn.reg 2#5 - 48#64 + 8#64 :=
      BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    have hout := store64Mem_outside s3.mem (sIn.reg 2#5 - 48#64 + 8#64).toNat (s3.reg 11#5) hfit8 p (fun hw => hnw (by
      unfold Within at hw ⊢; rw [hSp48_8_nat] at hw; rw [hSp48_nat]; omega))
    rw [hsc] at hout; rw [hout]; exact hMem3_outside p hnw
  have hNonStk4 : ∀ p, ¬stack e p → s4.mem p = m p := fun p hns => by
    rw [hMem4_outside p (fun hw => hns (hSpFrameSub (off := 16) (len := 40) (by omega) p (by
      unfold Within at hw ⊢; rw [hSp48_nat] at hw; rw [hSp64_nat]; omega))), hNonStk p hns]
  -- Step 4: exec +8 c.addi4spn a1, sp, 16 (execInst4 = 0x080c)
  have hWin4_4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → RAMWindow s4.pc 4 := fun _ => by
    simpa only [← hPc4] using hExecWin.offset (k := 8) (size := 4) (by decide)
  have hSpan2_4 : canReadSpan e.canRead s4.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hExecImgRead
    rw [hPc4, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 + j) % 2 ^ 64 = 8 + j from Nat.mod_eq_of_lt (by omega),
      show (execBase.toNat + (8 + j)) % 2 ^ 64 = execBase.toNat + (8 + j) from Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → canReadSpan e.canRead s4.pc 4 = true := fun _ => by
    apply canReadSpan_of; intro j hj; apply hExecImgRead
    rw [hPc4, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 + j) % 2 ^ 64 = 8 + j from Nat.mod_eq_of_lt (by omega),
      show (execBase.toNat + (8 + j)) % 2 ^ 64 = execBase.toNat + (8 + j) from Nat.mod_eq_of_lt (by omega)]; omega
  have hw16_4 : readValue s4.mem s4.pc 2 = 0x080c#16 := by
    rw [hPc4, read16_exec s4 execBase hiE1 loE1 hiE2 loE2 8 (by decide) (hMemExec hNonStk4)]
    simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
  have hexec4 : (executeSupported (.Make_instruction_I (.ITYPE (16#12, .Regidx 2#5, .Regidx 11#5, .ADDI)))).run
      (setNextPC m4 (cpuAdvance s4 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m4 (cpuAdvance s4 2).pc) 11#5 (s4.reg 2#5 + 16#64)) := by
    have h := exec_ITYPE (setNextPC m4 (cpuAdvance s4 2).pc) s4 (hA4'.regs.next _) 16#12 2#5 11#5 .ADDI
    dsimp only at h; simpa [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl] using h
  obtain ⟨m5, hs4, hB5, hA5⟩ :=
    step_c_gpr_expanded m4 s4 execBase 56 8 (by decide) (by decide) 0x080c#16 execInst4
      (.Make_instruction_I (.ITYPE (16#12, .Regidx 2#5, .Regidx 11#5, .ADDI)))
      11#5 (s4.reg 2#5 + 16#64) (execDec4 m4 hB4) hw16_4 (by decide) rfl hexec4 rfl
      hB4 hA4' hExecWin hExecBase2 hSpan2_4 hWin4_4 hSpan4_4 hPc4
  obtain ⟨s5, h_our4⟩ : ∃ s5, s5 = cpuStep s4 execInst4 := ⟨_, rfl⟩
  have hA5' : StateAgrees e.canRead m5 s5 := by rwa [← h_our4] at hA5
  have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 11#5 (s4.reg 2#5 + 16#64) := by rw [h_our4]; rfl
  have hPc5 : s5.pc = execBase + BitVec.ofNat 64 10 := by rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hPc4, BitVec.add_assoc]; rfl
  have hSp5 : s5.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp4
  have hA0_5 : s5.reg 10#5 = addr a.validator := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_4
  have hA1_5 : s5.reg 11#5 = addr c1Out := by
    rw [hs5_def, cpuPut_reg]; simp only [show (11#5 = 0) = False from by decide, ↓reduceIte, hSp4, hc1Out_addr]
  have hMem5_eq : s5.mem = s4.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk5 : ∀ p, ¬stack e p → s5.mem p = m p := fun p hp => hMem5_eq ▸ hNonStk4 p hp
  -- Step 5: exec +10 auipc ra, hiE1
  have hw32_5 : readValue s5.mem s5.pc 4 = auipcWord hiE1 := by
    rw [hPc5, read32_exec s5 execBase hiE1 loE1 hiE2 loE2 10 (by decide) (hMemExec hNonStk5)]
    simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]
    exact word32_bytes_roundtrip (auipcWord hiE1)
  have hnrvc_5 : isRVC (readValue s5.mem s5.pc 2) = false := by
    rw [hPc5, read16_exec s5 execBase hiE1 loE1 hiE2 loE2 10 (by decide) (hMemExec hNonStk5)]
    simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]
    exact isRVC_of_low3 _ _ (auipc_low_mod4 hiE1)
  obtain ⟨m6, hs5, hB6, hA6⟩ :=
    step_auipc_gen m5 s5 execBase 56 10 (by decide) (by decide) hiE1 hw32_5 hnrvc_5
      hB5 hA5' hExecWin hExecBase2 hExecImgRead hPc5
  obtain ⟨s6, h_our5⟩ : ∃ s6, s6 = cpuStep s5 (inst_auipc hiE1) := ⟨_, rfl⟩
  have hA6' : StateAgrees e.canRead m6 s6 := by rwa [← h_our5] at hA6
  have hs6_def : s6 = cpuPut (cpuAdvance s5 4) 1#5 (s5.pc + (hiE1 +++ 0#12).signExtend 64) := by
    rw [h_our5]; exact cpuStep_auipc s5 hiE1
  have hPc6 : s6.pc = execBase + BitVec.ofNat 64 14 := by rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hPc5, BitVec.add_assoc]; rfl
  have hSp6 : s6.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp5
  have hA0_6 : s6.reg 10#5 = addr a.validator := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_5
  have hA1_6 : s6.reg 11#5 = addr c1Out := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_5
  have hRa6_add : s6.reg 1#5 + loE1.signExtend 64 = c1Base := by
    rw [hs6_def, cpuPut_reg]; simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, hPc5]
    rw [signExtend_auipc_shift hiE1]; exact hRelocE1
  have hTarget6Mod : (s6.reg 1#5 + loE1.signExtend 64).toNat % 2 = 0 := by rw [hRa6_add]; exact hC1Base2
  have hMem6_eq : s6.mem = s4.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem, hMem5_eq]
  have hNonStk6 : ∀ p, ¬stack e p → s6.mem p = m p := fun p hp => hMem6_eq ▸ hNonStk4 p hp
  -- Step 6: exec +14 jalr ra, loE1(ra) -> c1Base
  have hw32_6 : readValue s6.mem s6.pc 4 = jalrWord loE1 := by
    rw [hPc6, read32_exec s6 execBase hiE1 loE1 hiE2 loE2 14 (by decide) (hMemExec hNonStk6)]
    simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]
    exact word32_bytes_roundtrip (jalrWord loE1)
  have hnrvc_6 : isRVC (readValue s6.mem s6.pc 2) = false := by
    rw [hPc6, read16_exec s6 execBase hiE1 loE1 hiE2 loE2 14 (by decide) (hMemExec hNonStk6)]
    simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]
    exact isRVC_of_low3 _ _ (jalr_low_mod4 loE1)
  obtain ⟨m7, hs6, hB7, hA7⟩ :=
    step_jalr_gen m6 s6 execBase 56 14 (by decide) (by decide) loE1 hw32_6 hnrvc_6
      hB6 hA6' hExecWin hExecBase2 hExecImgRead hPc6 hTarget6Mod
  obtain ⟨s7, h_our6⟩ : ∃ s7, s7 = cpuStep s6 (inst_jalr loE1) := ⟨_, rfl⟩
  have hA7' : StateAgrees e.canRead m7 s7 := by rwa [← h_our6] at hA7
  have hs7_def : s7 = { cpuPut s6 1#5 (cpuAdvance s6 4).pc with pc := Sail.BitVec.update (s6.reg 1#5 + loE1.signExtend 64) 0 0#1 } := by
    rw [h_our6]; exact cpuStep_jalr s6 loE1
  have hPc7 : s7.pc = c1Base := by rw [hs7_def]; dsimp only; rw [sail_update_even _ hTarget6Mod, hRa6_add]
  have hRa7 : s7.reg 1#5 = execBase + BitVec.ofNat 64 18 := by
    rw [hs7_def, cpu_with_pc_reg, cpuPut_reg, cpuAdvance_pc, hPc6]
    simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, BitVec.add_assoc]; rfl
  have hRa7Mod : (s7.reg 1#5).toNat % 2 = 0 := by
    rw [hRa7]; have hnw := hExecWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (18 : Nat) % 2 ^ 64 = 18 from by decide,
      show (execBase.toNat + 18) % 2 ^ 64 = execBase.toNat + 18 from Nat.mod_eq_of_lt (by omega)]; omega
  have hSp7 : s7.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs7_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hSp6
  have hA0_7 : s7.reg 10#5 = addr a.validator := by rw [hs7_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA0_6
  have hA1_7 : s7.reg 11#5 = addr c1Out := by rw [hs7_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA1_6
  have hMem7_eq : s7.mem = s4.mem := by rw [hs7_def, cpu_with_pc_mem, cpuPut_mem, hMem6_eq]
  have hNonStk7 : ∀ p, ¬stack e p → s7.mem p = m p := fun p hp => hMem7_eq ▸ hNonStk4 p hp
  have hPres7 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s7.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r) := by
    intro r hr h2
    obtain ⟨hn0, hn1, _, _, _, _, hn11, _, _⟩ := lp64d_preserved_ne r hr h2
    have hn2 := lp64d_preserved_ne2 r hr h2
    rw [hs7_def, cpu_with_pc_reg, cpuPut_reg_ne _ hn0 hn1,
      hs6_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg,
      hs5_def, cpuPut_reg_ne _ hn0 hn11, cpuAdvance_reg,
      hs4_def, cpu_with_mem_reg, cpuAdvance_reg,
      hs3_def, cpu_with_mem_reg, cpuAdvance_reg,
      hs2_def, cpu_with_mem_reg, cpuAdvance_reg,
      hs1_def, cpuPut_reg_ne _ hn0 hn2, cpuAdvance_reg]
  -- Call c1 (`lantern_has_eth1_withdrawal_credential`, 6 steps)
  obtain ⟨f1Sail, f1Cpu, evsC1, hWalkC1, _, hBF1, hAF1, hLenC1, hStkC1,
      hPcF1, hSpF1, _, hPresF1, hOutC1, hUnchC1, hNonStkF1, hReadsC1, hWritesC1, hCallsC1⟩ :=
    eval_c1_phase e m a hadmBase hEnt c1Base (execBase + BitVec.ofNat 64 18) c1Out
      hCR hC1Name hC1Win hC1Align hC1Props hMemInitC1 hc1Out_sub hc1Out_align hc1Out_fit hc1Out_apartVal hStackBound
      m7 s7 hB7 hA7' hPc7 hRa7 (by rw [← hRa7]; exact hRa7Mod)
      (by rw [hSp7]; exact hSpSub128_48) (by rw [hSp7, hSp48_nat]; omega) (by rw [hSp7, hSp48_nat]; omega)
      hA0_7 hA1_7 hNonStk7
  have hSpF1' : f1Cpu.reg 2#5 = sIn.reg 2#5 - 48#64 := hSpF1.trans hSp7
  have hMemF1_val : ∀ j < 8, f1Cpu.mem (sIn.reg 2#5 - 48#64 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8 := fun j hj => by
    have hnot : ¬Within c1Out 8 (sIn.reg 2#5 - 48#64 + BitVec.ofNat 64 j) := fun hw =>
      hc1Out_not0 _ hw (by unfold Within; rw [BitVec.toNat_add, hSp48_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((sIn.reg 2#5).toNat - 48 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 48 + j from Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hUnchC1 _ hnot, hMem7_eq]; exact hMem4_val j hj
  have hMemF1_out : ∀ j < 8, f1Cpu.mem (sIn.reg 2#5 - 48#64 + 8#64 + BitVec.ofNat 64 j) = (addr tmpOut).extractLsb' (8 * j) 8 := fun j hj => by
    have hnot : ¬Within c1Out 8 (sIn.reg 2#5 - 48#64 + 8#64 + BitVec.ofNat 64 j) := fun hw =>
      hc1Out_not8 _ hw (by unfold Within; rw [BitVec.toNat_add (sIn.reg 2#5 - 48#64 + 8#64) (BitVec.ofNat 64 j), hSp48_8_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((sIn.reg 2#5).toNat - 40 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 40 + j from Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hUnchC1 _ hnot, hMem7_eq]; exact hMem4_out j hj
  have hMemF1_ra : ∀ j < 8, f1Cpu.mem (sIn.reg 2#5 - 48#64 + 32#64 + BitVec.ofNat 64 j) = retPc.extractLsb' (8 * j) 8 := fun j hj => by
    have hnot : ¬Within c1Out 8 (sIn.reg 2#5 - 48#64 + 32#64 + BitVec.ofNat 64 j) := fun hw =>
      hc1Out_not32 _ hw (by unfold Within; rw [BitVec.toNat_add (sIn.reg 2#5 - 48#64 + 32#64) (BitVec.ofNat 64 j), hSp48_32_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((sIn.reg 2#5).toNat - 16 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 16 + j from Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hUnchC1 _ hnot, hMem7_eq]; exact hMem4_ra j hj
  have hMemF1_outside : ∀ p, ¬Within (sIn.reg 2#5 - 48#64).toNat 40 p → f1Cpu.mem p = sIn.mem p := fun p hp => by
    have hnot : ¬Within c1Out 8 p := fun hw => hp (by unfold Within at hw ⊢; dsimp only [c1Out] at hw; rw [hSp48_nat]; omega)
    rw [hUnchC1 p hnot, hMem7_eq]; exact hMem4_outside p hp
  -- Step 7: exec +18 c.ldsp t0, 16(sp) (execInst7 = 0x62c2)
  have hWin4_7 : is_aligned_vaddr (.Virtaddr f1Cpu.pc) 4 = true → RAMWindow f1Cpu.pc 4 := fun h => by
    have hm4 := mod4_of_aligned4 f1Cpu.pc h; have hnw := hExecWin.noWrap
    rw [hPcF1, BitVec.toNat_add, BitVec.toNat_ofNat, show (18 : Nat) % 2 ^ 64 = 18 from by decide,
      show (execBase.toNat + 18) % 2 ^ 64 = execBase.toNat + 18 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
  have hSpan2_7 : canReadSpan e.canRead f1Cpu.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hExecImgRead
    rw [hPcF1, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (18 + j) % 2 ^ 64 = 18 + j from Nat.mod_eq_of_lt (by omega),
      show (execBase.toNat + (18 + j)) % 2 ^ 64 = execBase.toNat + (18 + j) from Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_7 : is_aligned_vaddr (.Virtaddr f1Cpu.pc) 4 = true → canReadSpan e.canRead f1Cpu.pc 4 = true := fun h => by
    have hm4 := mod4_of_aligned4 f1Cpu.pc h; have hnw := hExecWin.noWrap
    rw [hPcF1, BitVec.toNat_add, BitVec.toNat_ofNat, show (18 : Nat) % 2 ^ 64 = 18 from by decide,
      show (execBase.toNat + 18) % 2 ^ 64 = execBase.toNat + 18 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
  have hw16_7 : readValue f1Cpu.mem f1Cpu.pc 2 = 0x62c2#16 := by
    rw [hPcF1, read16_exec f1Cpu execBase hiE1 loE1 hiE2 loE2 18 (by decide) (hMemExec hNonStkF1)]
    simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
  have hSpanSp7 : canReadSpan e.canRead (f1Cpu.reg 2#5 + (16#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hSpF1', ← hc1Out_addr]
    apply canReadSpan_of; intro j hj
    exact (hadmBase.stackPerm _ (hc1Out_sub _ (SailData.Mem.addr_within_sub hc1Out_fit (off := 0) (by omega) hj))).1
  have hWinSp7 : RAMWindow (f1Cpu.reg 2#5 + (16#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hSpF1', ← hc1Out_addr]
    unfold RAMWindow; dsimp only [addr]
    rw [BitVec.toNat_ofNat, show c1Out % 2 ^ 64 = c1Out from Nat.mod_eq_of_lt (by unfold Fits at hc1Out_fit; omega)]
    dsimp only [c1Out]; omega
  have hAlignSp7 : (f1Cpu.reg 2#5 + (16#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hSpF1', ← hc1Out_addr]
    dsimp only [addr]; rw [BitVec.toNat_ofNat, show c1Out % 2 ^ 64 = c1Out from Nat.mod_eq_of_lt (by unfold Fits at hc1Out_fit; omega)]
    exact hc1Out_align
  have hcpu7 : cpuStep f1Cpu execInst7 = cpuPut (cpuAdvance f1Cpu 2) 5#5 (read64Mem f1Cpu.mem (f1Cpu.reg 2#5 + (16#12 : BitVec 12).signExtend 64)) := by
    simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep,
      show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl]
  obtain ⟨m8, hs7, hB8, hA8⟩ :=
    step_c_ldsp_gen f1Sail f1Cpu execBase 56 18 (by decide) (by decide) 0x62c2#16 execInst7 5#5 16#12
      (execDec7 f1Sail hBF1) hw16_7 (by decide) rfl hcpu7
      hBF1 hAF1 hExecWin hExecBase2 hSpan2_7 hWin4_7 hSpan4_7 hPcF1 hWinSp7 hAlignSp7 hSpanSp7
  obtain ⟨s8, h_our7⟩ : ∃ s8, s8 = cpuStep f1Cpu execInst7 := ⟨_, rfl⟩
  have hA8' : StateAgrees e.canRead m8 s8 := by rwa [← h_our7] at hA8
  have hs8_def : s8 = cpuPut (cpuAdvance f1Cpu 2) 5#5 (read64Mem f1Cpu.mem (f1Cpu.reg 2#5 + 16#64)) := by
    rw [h_our7]; simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep]
  have hPc8 : s8.pc = execBase + BitVec.ofNat 64 20 := by rw [hs8_def, cpuPut_pc, cpuAdvance_pc, hPcF1, BitVec.add_assoc]; rfl
  have hSp8 : s8.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSpF1'
  have hT0_8 : s8.reg 5#5 = if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1#64 else 0#64 := by
    rw [hs8_def, cpuPut_reg]; simp only [show (5#5 = 0) = False from by decide, ↓reduceIte, hSpF1', ← hc1Out_addr]
    rw [SailData.Mem.read64Mem_eq_ofNat_u64At f1Cpu.mem c1Out hc1Out_fit, hOutC1.2]
    by_cases he : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true <;> simp [he]
  have hMem8_eq : s8.mem = f1Cpu.mem := by rw [hs8_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk8 : ∀ p, ¬stack e p → s8.mem p = m p := fun p hp => hMem8_eq ▸ hNonStkF1 p hp
  -- Step 8: exec +20 bne t0, zero, +22 (execInst8 = 0x00029b63)
  have hPc8_2 : s8.pc.toNat % 2 = 0 := by
    have hnw := hExecWin.noWrap; rw [hPc8, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (20 : Nat) % 2 ^ 64 = 20 from by decide,
      show (execBase.toNat + 20) % 2 ^ 64 = execBase.toNat + 20 from Nat.mod_eq_of_lt (by omega)]; omega
  have hw32_8 : readValue s8.mem s8.pc 4 = 0x00029b63#32 := by
    rw [hPc8, read32_exec s8 execBase hiE1 loE1 hiE2 loE2 20 (by decide) (hMemExec hNonStk8)]
    simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]
  have hnrvc_8 : isRVC (readValue s8.mem s8.pc 2) = false := by
    rw [hPc8, read16_exec s8 execBase hiE1 loE1 hiE2 loE2 20 (by decide) (hMemExec hNonStk8)]
    simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
  have hexec8 : (executeSupported execInst8).run (setNextPC m8 (cpuAdvance s8 4).pc) =
      .ok (.Retire_Success ())
        (if decide (s8.reg 5#5 ≠ 0#64) then setNextPC (setNextPC m8 (cpuAdvance s8 4).pc) (s8.pc + (22#13 : BitVec 13).signExtend 64)
         else setNextPC m8 (cpuAdvance s8 4).pc) := by
    have h := run_BTYPE_BNE (setNextPC m8 (cpuAdvance s8 4).pc) s8 (hA8'.regs.next _)
      (hB8.of_system (SystemRegistersAgree.setNextPC m8 _)) 5#5 0#5 22#13 (by decide) hPc8_2
    have h0 : s8.reg 0#5 = 0#64 := rfl
    simpa [execInst8, h0] using h
  have hcpu8 : cpuStep s8 execInst8 = { s8 with pc := if decide (s8.reg 5#5 ≠ 0#64) then s8.pc + (22#13 : BitVec 13).signExtend 64 else (cpuAdvance s8 4).pc } := by
    simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep]
  obtain ⟨m9, hs8, hB9, hA9⟩ :=
    step_btype_gen m8 s8 execBase 56 20 (by decide) (by decide) 0x00029b63#32 execInst8
      (decide (s8.reg 5#5 ≠ 0#64)) (s8.pc + (22#13 : BitVec 13).signExtend 64)
      (execDec8 m8 hB8) hw32_8 hnrvc_8 hexec8 hcpu8
      hB8 hA8' hExecWin hExecBase2 hExecImgRead hPc8
  obtain ⟨s9, h_our8⟩ : ∃ s9, s9 = cpuStep s8 execInst8 := ⟨_, rfl⟩
  have hA9' : StateAgrees e.canRead m9 s9 := by rwa [← h_our8] at hA9
  have hs9_def : s9 = { s8 with pc := if s8.reg 5#5 ≠ 0#64 then s8.pc + (22#13 : BitVec 13).signExtend 64 else (cpuAdvance s8 4).pc } := by
    rw [h_our8]; simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep]
  have hSp9 : s9.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs9_def, cpu_with_pc_reg]; exact hSp8
  have hT0_9 : s9.reg 5#5 = s8.reg 5#5 := by rw [hs9_def, cpu_with_pc_reg]
  have hMem9_eq : s9.mem = f1Cpu.mem := by rw [hs9_def, cpu_with_pc_mem, hMem8_eq]
  have hNonStk9 : ∀ p, ¬stack e p → s9.mem p = m p := fun p hp => hMem9_eq ▸ hNonStkF1 p hp
  have hPresPre9 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r) := by
    intro r hr h2
    obtain ⟨hn0, _, hn5, _, _, _, _, _, _⟩ := lp64d_preserved_ne r hr h2
    have hpc7 : f1Cpu.reg (BitVec.ofNat 5 r) = s7.reg (BitVec.ofNat 5 r) := hPresF1 r hr
    rw [hs9_def, cpu_with_pc_reg, hs8_def, cpuPut_reg_ne _ hn0 hn5, cpuAdvance_reg, hpc7]
    exact hPres7 r hr h2
  let evsPre : List Event :=
    [mkEvent sIn execInst0, mkEvent s1 execInst1, mkEvent s2 inst_sdsp_0_a0,
     mkEvent s3 inst_sdsp_8_a1, mkEvent s4 execInst4, mkEvent s5 (inst_auipc hiE1),
     mkEvent s6 (inst_jalr loE1)]
  let evsMid : List Event := [mkEvent f1Cpu execInst7, mkEvent s8 execInst8]
  have hStkPre : ∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
    intro ev hev; simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [mkEvent] using (show (e.cpu.reg 2#5 - sIn.reg 2#5).toNat ≤ 128 by
        have hle : sIn.reg 2#5 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr hSpLe; rw [BitVec.toNat_sub_of_le hle]; omega)
    · simpa [mkEvent, hSp1] using hSpSub128_48
    · simpa [mkEvent, hSp2] using hSpSub128_48
    · simpa [mkEvent, hSp3] using hSpSub128_48
    · simpa [mkEvent, hSp4] using hSpSub128_48
    · simpa [mkEvent, hSp5] using hSpSub128_48
    · simpa [mkEvent, hSp6] using hSpSub128_48
  have hStkMid : ∀ ev ∈ evsMid, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
    intro ev hev; simp only [evsMid, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · simpa [mkEvent, hSpF1'] using hSpSub128_48
    · simpa [mkEvent, hSp8] using hSpSub128_48
  have hdaP0 : dataAccessesAt sIn execInst0 = [] := rfl
  have hdaP1 : dataAccessesAt s1 execInst1 = [⟨true, s1.reg 2#5 + 32#64, 8⟩] := rfl
  have hdaP2 : dataAccessesAt s2 inst_sdsp_0_a0 = [⟨true, s2.reg 2#5, 8⟩] := rfl
  have hdaP3 : dataAccessesAt s3 inst_sdsp_8_a1 = [⟨true, s3.reg 2#5 + 8#64, 8⟩] := rfl
  have hdaP4 : dataAccessesAt s4 execInst4 = [] := rfl
  have hdaP5 : dataAccessesAt s5 (inst_auipc hiE1) = [] := rfl
  have hdaP6 : dataAccessesAt s6 (inst_jalr loE1) = [] := rfl
  have hdaM0 : dataAccessesAt f1Cpu execInst7 = [⟨false, f1Cpu.reg 2#5 + 16#64, 8⟩] := rfl
  have hdaM1 : dataAccessesAt s8 execInst8 = [] := rfl
  have hF1 : ((List.range 8).map (fun k => s1.reg 2#5 + 32#64 + BitVec.ofNat 64 k)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩
    have hstk : stack e (s1.reg 2#5 + 32#64 + BitVec.ofNat 64 k) := hSpFrameSub (off := 48) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), hSp1, hSp64_nat, hSp48_32_nat, BitVec.toNat_ofNat,
        show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega),
        show ((sIn.reg 2#5).toNat - 16 + k) % 2 ^ 64 = (sIn.reg 2#5).toNat - 16 + k from Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hstk]
  have hF2 : ((List.range 8).map (fun k => s2.reg 2#5 + BitVec.ofNat 64 k)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩
    have hstk : stack e (s2.reg 2#5 + BitVec.ofNat 64 k) := hSpFrameSub (off := 16) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), hSp2, hSp64_nat, hSp48_nat, BitVec.toNat_ofNat,
        show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega),
        show ((sIn.reg 2#5).toNat - 48 + k) % 2 ^ 64 = (sIn.reg 2#5).toNat - 48 + k from Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hstk]
  have hF3 : ((List.range 8).map (fun k => s3.reg 2#5 + 8#64 + BitVec.ofNat 64 k)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩
    have hstk : stack e (s3.reg 2#5 + 8#64 + BitVec.ofNat 64 k) := hSpFrameSub (off := 24) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), hSp3, hSp64_nat, hSp48_8_nat, BitVec.toNat_ofNat,
        show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega),
        show ((sIn.reg 2#5).toNat - 40 + k) % 2 ^ 64 = (sIn.reg 2#5).toNat - 40 + k from Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hstk]
  have hFM0 : ((List.range 8).map (fun k => f1Cpu.reg 2#5 + 16#64 + BitVec.ofNat 64 k)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩
    have hstk : stack e (f1Cpu.reg 2#5 + 16#64 + BitVec.ofNat 64 k) := hSpFrameSub (off := 32) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), hSpF1', hSp64_nat, hSp48_16_nat, BitVec.toNat_ofNat,
        show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega),
        show ((sIn.reg 2#5).toNat - 32 + k) % 2 ^ 64 = (sIn.reg 2#5).toNat - 32 + k from Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hstk]
  have hReadsPre : dataBytes e false evsPre = [] := by
    dsimp only [evsPre, dataBytes, mkEvent]
    rw [hdaP0, hdaP1, hdaP2, hdaP3, hdaP4, hdaP5, hdaP6]; simp
  have hWritesPre : dataBytes e true evsPre = [] := by
    dsimp only [evsPre, dataBytes, mkEvent]
    rw [hdaP0, hdaP1, hdaP2, hdaP3, hdaP4, hdaP5, hdaP6]
    simp [DataAccess.addresses, hF1, hF2, hF3]
  have hCallsPre : calls e evsPre = [e.calleeName c1Base] := by
    have hTc1 : Sail.BitVec.update (s6.reg 1#5 + loE1.signExtend 64) 0 0#1 = c1Base := by
      rw [sail_update_even _ hTarget6Mod, hRa6_add]
    dsimp only [evsPre, calls, mkEvent, targetAt, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
    simp only [List.filterMap_cons, List.filterMap_nil, Option.map_none, Option.map_some, hTc1]
  have hReadsMid : dataBytes e false evsMid = [] := by
    dsimp only [evsMid, dataBytes, mkEvent]; rw [hdaM0, hdaM1]
    simp [DataAccess.addresses, hFM0]
  have hWritesMid : dataBytes e true evsMid = [] := by
    dsimp only [evsMid, dataBytes, mkEvent]; rw [hdaM0, hdaM1]; simp
  have hCallsMid : calls e evsMid = [] := by
    dsimp only [evsMid, calls, mkEvent, targetAt, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
    rfl
  have hWalkPreMid : ∀ d mEnd sEnd evsRest,
      SailDWalk e.canRead (d + 1) m9 s9 mEnd sEnd evsRest →
      SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd ((evsPre ++ evsC1 ++ evsMid) ++ evsRest) := by
    intro d mEnd sEnd evsRest hWRest
    have h1 : SailDWalk e.canRead (d + 1) f1Sail f1Cpu mEnd sEnd (evsMid ++ evsRest) :=
      SailDWalk.step (by decide) (by decide) hs7 h_our7 hA8'
        (SailDWalk.step (by decide) (by decide) hs8 h_our8 hA9' hWRest)
    have h2 : SailDWalk e.canRead (d + 2) m7 s7 mEnd sEnd (evsC1 ++ (evsMid ++ evsRest)) :=
      hWalkC1 (d + 1) mEnd sEnd _ h1
    have h3 : SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evsPre ++ (evsC1 ++ (evsMid ++ evsRest))) :=
      SailDWalk.step (by decide) (by decide) hs0 h_our0 hA1'
        (SailDWalk.step (by decide) (by decide) hs1 h_our1 hA2'
          (SailDWalk.step (by decide) (by decide) hs2 h_our2 hA3'
            (SailDWalk.step (by decide) (by decide) hs3 h_our3 hA4'
              (SailDWalk.step (by decide) (by decide) hs4 h_our4 hA5'
                (SailDWalk.step rfl rfl hs5 h_our5 hA6'
                  (SailDWalk.call rfl hs6 h_our6 hA7' h2))))))
    simpa only [List.append_assoc] using h3
  by_cases hEth1 : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true
  · -- Branch 1: hasEth1 = true -> bne taken to exec +42
    have hPc9 : s9.pc = execBase + BitVec.ofNat 64 42 := by
      rw [hs9_def]; dsimp only
      have hne : s8.reg 5#5 ≠ 0#64 := by rw [hT0_8, hEth1]; decide
      simp [hne, hPc8, show (22#13 : BitVec 13).signExtend 64 = 22#64 from by decide, BitVec.add_assoc]
    -- Step 9: exec +42 c.ldsp a1, 8(sp) (inst_ldsp_8_a1 = 0x65a2)
    have hWin4_9 : is_aligned_vaddr (.Virtaddr s9.pc) 4 = true → RAMWindow s9.pc 4 := fun h => by
      have hm4 := mod4_of_aligned4 s9.pc h; have hnw := hExecWin.noWrap
      rw [hPc9, BitVec.toNat_add, BitVec.toNat_ofNat, show (42 : Nat) % 2 ^ 64 = 42 from by decide,
        show (execBase.toNat + 42) % 2 ^ 64 = execBase.toNat + 42 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
    have hSpan2_9 : canReadSpan e.canRead s9.pc 2 = true := by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPc9, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (42 + j) % 2 ^ 64 = 42 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (42 + j)) % 2 ^ 64 = execBase.toNat + (42 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hSpan4_9 : is_aligned_vaddr (.Virtaddr s9.pc) 4 = true → canReadSpan e.canRead s9.pc 4 = true := fun h => by
      have hm4 := mod4_of_aligned4 s9.pc h; have hnw := hExecWin.noWrap
      rw [hPc9, BitVec.toNat_add, BitVec.toNat_ofNat, show (42 : Nat) % 2 ^ 64 = 42 from by decide,
        show (execBase.toNat + 42) % 2 ^ 64 = execBase.toNat + 42 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
    have hw16_9 : readValue s9.mem s9.pc 2 = 0x65a2#16 := by
      rw [hPc9, read16_exec s9 execBase hiE1 loE1 hiE2 loE2 42 (by decide) (hMemExec hNonStk9)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
    have hSpanSp9 : canReadSpan e.canRead (s9.reg 2#5 + (8#12 : BitVec 12).signExtend 64) 8 = true := by
      rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSp9]
      apply canReadSpan_of; intro j hj
      exact (hadmBase.stackPerm _ (hSpFrameSub (off := 24) (len := 8) (by omega) _ (by
        unfold Within; rw [BitVec.toNat_add, hSp64_nat, hSp48_8_nat, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 40 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 40 + j from Nat.mod_eq_of_lt (by omega)]; omega))).1
    have hWinSp9 : RAMWindow (s9.reg 2#5 + (8#12 : BitVec 12).signExtend 64) 8 := by
      rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSp9]
      unfold RAMWindow; rw [hSp48_8_nat]; omega
    have hAlignSp9 : (s9.reg 2#5 + (8#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSp9, hSp48_8_nat]; omega
    have hcpu9 : cpuStep s9 inst_ldsp_8_a1 = cpuPut (cpuAdvance s9 2) 11#5 (read64Mem s9.mem (s9.reg 2#5 + (8#12 : BitVec 12).signExtend 64)) := by
      simp [cpuStep, show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl]
    obtain ⟨m10, hs9, hB10, hA10⟩ :=
      step_c_ldsp_gen m9 s9 execBase 56 42 (by decide) (by decide) 0x65a2#16 inst_ldsp_8_a1 11#5 8#12
        (dec_ldsp_8_a1 m9 hB9) hw16_9 (by decide) rfl hcpu9
        hB9 hA9' hExecWin hExecBase2 hSpan2_9 hWin4_9 hSpan4_9 hPc9 hWinSp9 hAlignSp9 hSpanSp9
    obtain ⟨s10, h_our9⟩ : ∃ s10, s10 = cpuStep s9 inst_ldsp_8_a1 := ⟨_, rfl⟩
    have hA10' : StateAgrees e.canRead m10 s10 := by rwa [← h_our9] at hA10
    have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 11#5 (read64Mem s9.mem (s9.reg 2#5 + 8#64)) := by
      rw [h_our9]; rfl
    have hPc10 : s10.pc = execBase + BitVec.ofNat 64 44 := by rw [hs10_def, cpuPut_pc, cpuAdvance_pc, hPc9, BitVec.add_assoc]; rfl
    have hSp10 : s10.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp9
    have hT0_10 : s10.reg 5#5 = 1#64 := by
      rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hT0_9, hT0_8, hEth1]; simp
    have hA1_10 : s10.reg 11#5 = addr tmpOut := by
      rw [hs10_def, cpuPut_reg]; simp only [show (11#5 = 0) = False from by decide, ↓reduceIte, hMem9_eq, hSp9]
      exact read64Mem_of_bytes (fun j hj => hMemF1_out j hj)
    have hMem10_eq : s10.mem = f1Cpu.mem := by rw [hs10_def, cpuPut_mem, cpuAdvance_mem, hMem9_eq]
    have hNonStk10 : ∀ p, ¬stack e p → s10.mem p = m p := fun p hp => hMem10_eq ▸ hNonStkF1 p hp
    -- Step 10: exec +44 sd t0, 0(a1) (execInst16 = 0x0055b023)
    have hw32_10 : readValue s10.mem s10.pc 4 = 0x0055b023#32 := by
      rw [hPc10, read32_exec s10 execBase hiE1 loE1 hiE2 loE2 44 (by decide) (hMemExec hNonStk10)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
    have hnrvc_10 : isRVC (readValue s10.mem s10.pc 2) = false := by
      rw [hPc10, read16_exec s10 execBase hiE1 loE1 hiE2 loE2 44 (by decide) (hMemExec hNonStk10)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
    have hTmpWin10 : RAMWindow (s10.reg 11#5) 8 := by
      have ha0 : (addr tmpOut).toNat = tmpOut := by
        dsimp only [addr]; rw [BitVec.toNat_ofNat, show tmpOut % 2 ^ 64 = tmpOut from Nat.mod_eq_of_lt (by unfold Fits at hTmpFit; omega)]
      have ha7 : (addr (tmpOut + 7)).toNat = tmpOut + 7 := by
        dsimp only [addr]; rw [BitVec.toNat_ofNat, show (tmpOut + 7) % 2 ^ 64 = tmpOut + 7 from Nat.mod_eq_of_lt (by unfold Fits at hTmpFit; omega)]
      rw [hA1_10]; unfold RAMWindow; rw [ha0]
      have h0 := hTmpSub (addr tmpOut) (by unfold Within; rw [ha0]; omega)
      have h7 := hTmpSub (addr (tmpOut + 7)) (by unfold Within; rw [ha7]; omega)
      unfold stack at h0 h7; rw [ha0] at h0; rw [ha7] at h7
      have hsr := hadmBase.stackRAM
      have hsb : spec.stackBound .riscv64 m a = 128 := rfl
      rw [hsb] at hsr
      have heqb : e.bound = 128 := hStackBound
      omega
    have hTmpAlign10 : (s10.reg 11#5).toNat % 8 = 0 := by
      rw [hA1_10]; dsimp only [addr]; rw [BitVec.toNat_ofNat, show tmpOut % 2 ^ 64 = tmpOut from Nat.mod_eq_of_lt (by unfold Fits at hTmpFit; omega)]; exact hTmpAlign
    have hcpu10 : cpuStep s10 execInst16 = { cpuAdvance s10 4 with mem := store64Mem s10.mem (s10.reg 11#5) (s10.reg 5#5) } := by
      simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep, exec_store64Mem_eq]
    obtain ⟨m11, hs10, hB11, hA11⟩ :=
      step_store64_gen m10 s10 execBase 56 44 (by decide) (by decide) 0x0055b023#32 execInst16 5#5 11#5
        (execDec16 m10 hB10) hw32_10 hnrvc_10 rfl hcpu10
        hB10 hA10' hExecWin hExecBase2 hExecImgRead hPc10 hTmpWin10 hTmpAlign10
    obtain ⟨s11, h_our10⟩ : ∃ s11, s11 = cpuStep s10 execInst16 := ⟨_, rfl⟩
    have hA11' : StateAgrees e.canRead m11 s11 := by rwa [← h_our10] at hA11
    have hs11_def : s11 = { cpuAdvance s10 4 with mem := store64Mem s10.mem (s10.reg 11#5) (s10.reg 5#5) } := by
      rw [h_our10]; simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep, exec_store64Mem_eq]
    have hPc11 : s11.pc = execBase + BitVec.ofNat 64 48 := by rw [hs11_def, cpuAdvance_pc, hPc10, BitVec.add_assoc]; rfl
    have hSp11 : s11.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs11_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp10
    have hOut11 : HoldsU64 s11.mem tmpOut 1 := by
      refine ⟨by unfold Fits at hTmpFit; omega, ?_⟩
      rw [hs11_def]; dsimp only; rw [hA1_10, hT0_10]
      simpa using SailData.Mem.u64At_store64Mem s10.mem tmpOut 1#64 hTmpFit
    have hMem11_outside : ∀ p, ¬Within tmpOut 8 p → s11.mem p = f1Cpu.mem p := fun p hnw => by
      rw [hs11_def]; dsimp only; rw [hA1_10, store64Mem_outside _ _ _ hTmpFit p hnw, hMem10_eq]
    have hNonStk11 : ∀ p, ¬stack e p → s11.mem p = m p := fun p hns => by
      rw [hMem11_outside p (fun hw => hns (hTmpSub p hw)), hNonStkF1 p hns]
    -- Step 11: exec +48 c.li a0, 0 (inst_li_a0_0 = 0x4501)
    have hWin4_11 : is_aligned_vaddr (.Virtaddr s11.pc) 4 = true → RAMWindow s11.pc 4 := fun _ => by
      simpa only [← hPc11] using hExecWin.offset (k := 48) (size := 4) (by decide)
    have hSpan2_11 : canReadSpan e.canRead s11.pc 2 = true := by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPc11, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (48 + j) % 2 ^ 64 = 48 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (48 + j)) % 2 ^ 64 = execBase.toNat + (48 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hSpan4_11 : is_aligned_vaddr (.Virtaddr s11.pc) 4 = true → canReadSpan e.canRead s11.pc 4 = true := fun _ => by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPc11, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (48 + j) % 2 ^ 64 = 48 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (48 + j)) % 2 ^ 64 = execBase.toNat + (48 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hw16_11 : readValue s11.mem s11.pc 2 = 0x4501#16 := by
      rw [hPc11, read16_exec s11 execBase hiE1 loE1 hiE2 loE2 48 (by decide) (hMemExec hNonStk11)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
    have hexec11 : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))).run
        (setNextPC m11 (cpuAdvance s11 2).pc) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m11 (cpuAdvance s11 2).pc) 10#5 0#64) := by
      have h := exec_ITYPE (setNextPC m11 (cpuAdvance s11 2).pc) s11 (hA11'.regs.next _) 0#12 0#5 10#5 .ADDI
      dsimp only at h
      simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, show CPU.reg s11 0#5 = 0#64 from by simp [CPU.reg]] using h
    obtain ⟨m12, hs11, hB12, hA12⟩ :=
      step_c_gpr_expanded m11 s11 execBase 56 48 (by decide) (by decide) 0x4501#16 inst_li_a0_0
        (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
        10#5 0#64 (dec_li_a0_0 m11 hB11) hw16_11 (by decide) rfl hexec11 rfl
        hB11 hA11' hExecWin hExecBase2 hSpan2_11 hWin4_11 hSpan4_11 hPc11
    obtain ⟨s12, h_our11⟩ : ∃ s12, s12 = cpuStep s11 inst_li_a0_0 := ⟨_, rfl⟩
    have hA12' : StateAgrees e.canRead m12 s12 := by rwa [← h_our11] at hA12
    have hs12_def : s12 = cpuPut (cpuAdvance s11 2) 10#5 0#64 := by rw [h_our11]; exact cpuStep_li_a0_0 s11
    have hPc12 : s12.pc = execBase + BitVec.ofNat 64 50 := by rw [hs12_def, cpuPut_pc, cpuAdvance_pc, hPc11, BitVec.add_assoc]; rfl
    have hSp12 : s12.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp11
    have hA0_12 : s12.reg 10#5 = 0#64 := by rw [hs12_def, cpuPut_reg]; rfl
    have hMem12_eq : s12.mem = s11.mem := by rw [hs12_def, cpuPut_mem, cpuAdvance_mem]
    have hNonStk12 : ∀ p, ¬stack e p → s12.mem p = m p := fun p hp => hMem12_eq ▸ hNonStk11 p hp
    -- Step 12: exec +50 c.ldsp ra, 32(sp) (execInst13 = 0x7082)
    have hWin4_12 : is_aligned_vaddr (.Virtaddr s12.pc) 4 = true → RAMWindow s12.pc 4 := fun h => by
      have hm4 := mod4_of_aligned4 s12.pc h; have hnw := hExecWin.noWrap
      rw [hPc12, BitVec.toNat_add, BitVec.toNat_ofNat, show (50 : Nat) % 2 ^ 64 = 50 from by decide,
        show (execBase.toNat + 50) % 2 ^ 64 = execBase.toNat + 50 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
    have hSpan2_12 : canReadSpan e.canRead s12.pc 2 = true := by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPc12, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (50 + j) % 2 ^ 64 = 50 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (50 + j)) % 2 ^ 64 = execBase.toNat + (50 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hSpan4_12 : is_aligned_vaddr (.Virtaddr s12.pc) 4 = true → canReadSpan e.canRead s12.pc 4 = true := fun h => by
      have hm4 := mod4_of_aligned4 s12.pc h; have hnw := hExecWin.noWrap
      rw [hPc12, BitVec.toNat_add, BitVec.toNat_ofNat, show (50 : Nat) % 2 ^ 64 = 50 from by decide,
        show (execBase.toNat + 50) % 2 ^ 64 = execBase.toNat + 50 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
    have hw16_12 : readValue s12.mem s12.pc 2 = 0x7082#16 := by
      rw [hPc12, read16_exec s12 execBase hiE1 loE1 hiE2 loE2 50 (by decide) (hMemExec hNonStk12)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
    have hSpanSp12 : canReadSpan e.canRead (s12.reg 2#5 + (32#12 : BitVec 12).signExtend 64) 8 = true := by
      rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hSp12]
      apply canReadSpan_of; intro j hj
      exact (hadmBase.stackPerm _ (hSpFrameSub (off := 48) (len := 8) (by omega) _ (by
        unfold Within; rw [BitVec.toNat_add, hSp64_nat, hSp48_32_nat, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 16 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 16 + j from Nat.mod_eq_of_lt (by omega)]; omega))).1
    have hWinSp12 : RAMWindow (s12.reg 2#5 + (32#12 : BitVec 12).signExtend 64) 8 := by
      rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hSp12]; unfold RAMWindow; rw [hSp48_32_nat]; omega
    have hAlignSp12 : (s12.reg 2#5 + (32#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hSp12, hSp48_32_nat]; omega
    have hcpu12 : cpuStep s12 execInst13 = cpuPut (cpuAdvance s12 2) 1#5 (read64Mem s12.mem (s12.reg 2#5 + (32#12 : BitVec 12).signExtend 64)) := by
      simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep,
        show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl]
    obtain ⟨m13, hs12, hB13, hA13⟩ :=
      step_c_ldsp_gen m12 s12 execBase 56 50 (by decide) (by decide) 0x7082#16 execInst13 1#5 32#12
        (execDec13 m12 hB12) hw16_12 (by decide) rfl hcpu12
        hB12 hA12' hExecWin hExecBase2 hSpan2_12 hWin4_12 hSpan4_12 hPc12 hWinSp12 hAlignSp12 hSpanSp12
    obtain ⟨s13, h_our12⟩ : ∃ s13, s13 = cpuStep s12 execInst13 := ⟨_, rfl⟩
    have hA13' : StateAgrees e.canRead m13 s13 := by rwa [← h_our12] at hA13
    have hs13_def : s13 = cpuPut (cpuAdvance s12 2) 1#5 (read64Mem s12.mem (s12.reg 2#5 + 32#64)) := by
      rw [h_our12]; simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep]
    have hPc13 : s13.pc = execBase + BitVec.ofNat 64 52 := by rw [hs13_def, cpuPut_pc, cpuAdvance_pc, hPc12, BitVec.add_assoc]; rfl
    have hSp13 : s13.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp12
    have hA0_13 : s13.reg 10#5 = 0#64 := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_12
    have hRa13 : s13.reg 1#5 = retPc := by
      rw [hs13_def, cpuPut_reg]; simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, hSp12, hMem12_eq]
      exact read64Mem_of_bytes (fun j hj => by
        rw [hMem11_outside _ (fun hw => hTmpNot32 _ hw (by
          unfold Within; rw [BitVec.toNat_add (sIn.reg 2#5 - 48#64 + 32#64) (BitVec.ofNat 64 j), hSp48_32_nat, BitVec.toNat_ofNat,
            show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
            show ((sIn.reg 2#5).toNat - 16 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 16 + j from Nat.mod_eq_of_lt (by omega)]; omega))]
        exact hMemF1_ra j hj)
    have hMem13_eq : s13.mem = s11.mem := by rw [hs13_def, cpuPut_mem, cpuAdvance_mem, hMem12_eq]
    have hNonStk13 : ∀ p, ¬stack e p → s13.mem p = m p := fun p hp => hMem13_eq ▸ hNonStk11 p hp
    -- Step 13: exec +52 c.addi16sp +48 (execInst14 = 0x6145)
    have hWin4_13 : is_aligned_vaddr (.Virtaddr s13.pc) 4 = true → RAMWindow s13.pc 4 := fun _ => by
      simpa only [← hPc13] using hExecWin.offset (k := 52) (size := 4) (by decide)
    have hSpan2_13 : canReadSpan e.canRead s13.pc 2 = true := by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPc13, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (52 + j) % 2 ^ 64 = 52 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (52 + j)) % 2 ^ 64 = execBase.toNat + (52 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hSpan4_13 : is_aligned_vaddr (.Virtaddr s13.pc) 4 = true → canReadSpan e.canRead s13.pc 4 = true := fun _ => by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPc13, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (52 + j) % 2 ^ 64 = 52 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (52 + j)) % 2 ^ 64 = execBase.toNat + (52 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hw16_13 : readValue s13.mem s13.pc 2 = 0x6145#16 := by
      rw [hPc13, read16_exec s13 execBase hiE1 loE1 hiE2 loE2 52 (by decide) (hMemExec hNonStk13)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
    have hexec13 : (executeSupported (.Make_instruction_I (.ITYPE ((3#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI)))).run
        (setNextPC m13 (cpuAdvance s13 2).pc) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m13 (cpuAdvance s13 2).pc) 2#5 (s13.reg 2#5 + 48#64)) := by
      have h := exec_ITYPE (setNextPC m13 (cpuAdvance s13 2).pc) s13 (hA13'.regs.next _)
        ((3#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
      dsimp only at h
      simpa [show (((3#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64 : BitVec 64) = 48#64 from rfl] using h
    obtain ⟨m14, hs13, hB14, hA14⟩ :=
      step_c_gpr_expanded m13 s13 execBase 56 52 (by decide) (by decide) 0x6145#16 execInst14
        (.Make_instruction_I (.ITYPE ((3#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI)))
        2#5 (s13.reg 2#5 + 48#64) (execDec14 m13 hB13) hw16_13 (by decide) rfl hexec13
        (by simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep])
        hB13 hA13' hExecWin hExecBase2 hSpan2_13 hWin4_13 hSpan4_13 hPc13
    obtain ⟨s14, h_our13⟩ : ∃ s14, s14 = cpuStep s13 execInst14 := ⟨_, rfl⟩
    have hA14' : StateAgrees e.canRead m14 s14 := by rwa [← h_our13] at hA14
    have hs14_def : s14 = cpuPut (cpuAdvance s13 2) 2#5 (s13.reg 2#5 + 48#64) := by
      rw [h_our13]; simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep]
    have hPc14 : s14.pc = execBase + BitVec.ofNat 64 54 := by rw [hs14_def, cpuPut_pc, cpuAdvance_pc, hPc13, BitVec.add_assoc]; rfl
    have hSp14 : s14.reg 2#5 = sIn.reg 2#5 := by
      rw [hs14_def, cpuPut_reg]; simp only [show (2#5 = 0) = False from by decide, ↓reduceIte, hSp13]; exact hSp48_add48
    have hRa14 : s14.reg 1#5 = retPc := by rw [hs14_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRa13
    have hA0_14 : s14.reg 10#5 = 0#64 := by rw [hs14_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_13
    have hMem14_eq : s14.mem = s11.mem := by rw [hs14_def, cpuPut_mem, cpuAdvance_mem, hMem13_eq]
    have hNonStk14 : ∀ p, ¬stack e p → s14.mem p = m p := fun p hp => hMem14_eq ▸ hNonStk11 p hp
    -- Step 14: exec +54 c.jr ra (inst_jr_ra = 0x8082)
    have hWin4_14 : is_aligned_vaddr (.Virtaddr s14.pc) 4 = true → RAMWindow s14.pc 4 := fun h => by
      have hm4 := mod4_of_aligned4 s14.pc h; have hnw := hExecWin.noWrap
      rw [hPc14, BitVec.toNat_add, BitVec.toNat_ofNat, show (54 : Nat) % 2 ^ 64 = 54 from by decide,
        show (execBase.toNat + 54) % 2 ^ 64 = execBase.toNat + 54 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
    have hSpan2_14 : canReadSpan e.canRead s14.pc 2 = true := by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPc14, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (54 + j) % 2 ^ 64 = 54 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (54 + j)) % 2 ^ 64 = execBase.toNat + (54 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hSpan4_14 : is_aligned_vaddr (.Virtaddr s14.pc) 4 = true → canReadSpan e.canRead s14.pc 4 = true := fun h => by
      have hm4 := mod4_of_aligned4 s14.pc h; have hnw := hExecWin.noWrap
      rw [hPc14, BitVec.toNat_add, BitVec.toNat_ofNat, show (54 : Nat) % 2 ^ 64 = 54 from by decide,
        show (execBase.toNat + 54) % 2 ^ 64 = execBase.toNat + 54 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
    have hw16_14 : readValue s14.mem s14.pc 2 = 0x8082#16 := by
      rw [hPc14, read16_exec s14 execBase hiE1 loE1 hiE2 loE2 54 (by decide) (hMemExec hNonStk14)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
    obtain ⟨m15, hs14, hB15, hA15⟩ :=
      step_c_jr_ra_gen m14 s14 execBase 56 54 (by decide) (by decide) hw16_14
        hB14 hA14' hExecWin hExecBase2 hSpan2_14 hWin4_14 hSpan4_14 hPc14 (by rw [hRa14]; exact hRaMod)
    obtain ⟨s15, h_our14⟩ : ∃ s15, s15 = cpuStep s14 inst_jr_ra := ⟨_, rfl⟩
    have hA15' : StateAgrees e.canRead m15 s15 := by rwa [← h_our14] at hA15
    have hs15_def : s15 = { s14 with pc := s14.reg 1#5 } := by
      rw [h_our14]; simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep]
    have hPc15 : s15.pc = retPc := by rw [hs15_def]; exact hRa14
    have hSp15 : s15.reg 2#5 = sIn.reg 2#5 := by rw [hs15_def, cpu_with_pc_reg]; exact hSp14
    have hA0_15 : s15.reg 10#5 = 0#64 := by rw [hs15_def, cpu_with_pc_reg]; exact hA0_14
    have hMem15_eq : s15.mem = s11.mem := by rw [hs15_def, cpu_with_pc_mem, hMem14_eq]
    have hNonStk15 : ∀ p, ¬stack e p → s15.mem p = m p := fun p hp => hMem15_eq ▸ hNonStk11 p hp
    have hOut15 : HoldsU64 s15.mem tmpOut (if HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ then 1 else 0) := by
      rw [HasExecutionWithdrawalCredential.hasExecutionBool_eq_or, hEth1, Bool.true_or]; simp only [↓reduceIte]
      rw [hMem15_eq]; exact hOut11
    have hUnch15 : ∀ p, ¬Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 64#64).toNat 64 p → s15.mem p = sIn.mem p := fun p h1 h2 => by
      rw [hMem15_eq, hMem11_outside p h1]
      exact hMemF1_outside p (fun hw => h2 (by unfold Within at hw ⊢; rw [hSp48_nat] at hw; rw [hSp64_nat]; omega))
    have hPres15 : ∀ r ∈ lp64dPreservedRegs, s15.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r) := by
      intro r hr; by_cases h2 : r = 2
      · subst h2; exact hSp15
      · obtain ⟨hn0, hn1, _, _, _, hn10, hn11, _, _⟩ := lp64d_preserved_ne r hr h2
        have hn2 := lp64d_preserved_ne2 r hr h2
        rw [hs15_def, cpu_with_pc_reg,
          hs14_def, cpuPut_reg_ne _ hn0 hn2, cpuAdvance_reg,
          hs13_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg,
          hs12_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg,
          hs11_def, cpu_with_mem_reg, cpuAdvance_reg,
          hs10_def, cpuPut_reg_ne _ hn0 hn11, cpuAdvance_reg]
        exact hPresPre9 r hr h2
    let evsPost : List Event :=
      [mkEvent s9 inst_ldsp_8_a1, mkEvent s10 execInst16, mkEvent s11 inst_li_a0_0,
       mkEvent s12 execInst13, mkEvent s13 execInst14, mkEvent s14 inst_jr_ra]
    let evs := evsPre ++ evsC1 ++ evsMid ++ evsPost
    have hWalkAll : ∀ d mEnd sEnd evsRest,
        SailDWalk e.canRead d m15 s15 mEnd sEnd evsRest →
        SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest) := fun d mEnd sEnd evsRest hWRest => by
      have hp1 : SailDWalk e.canRead (d + 1) m9 s9 mEnd sEnd (evsPost ++ evsRest) :=
        SailDWalk.step (by decide) (by decide) hs9 h_our9 hA10'
          (SailDWalk.step (by decide) (by decide) hs10 h_our10 hA11'
            (SailDWalk.step (by decide) (by decide) hs11 h_our11 hA12'
              (SailDWalk.step (by decide) (by decide) hs12 h_our12 hA13'
                (SailDWalk.step (by decide) (by decide) hs13 h_our13 hA14'
                  (SailDWalk.ret rfl hs14 h_our14 hA15' hWRest)))))
      have h1 := hWalkPreMid d mEnd sEnd (evsPost ++ evsRest) hp1
      simpa only [evs, List.append_assoc] using h1
    have hLenAll : evs.length = Lantern.RISCV64.lantern_has_execution_withdrawal_credential.stepBound m ⟨a.validator, 0⟩ := by
      have he0 : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, 0⟩ = true := hEth1
      simp only [evs, evsPre, evsMid, evsPost, List.length_append, List.length_cons, List.length_nil, hLenC1,
        Lantern.RISCV64.lantern_has_execution_withdrawal_credential.stepBound,
        Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.stepBound, he0, ↓reduceIte]
    have hStkPost : ∀ ev ∈ evsPost, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
      intro ev hev; simp only [evsPost, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [mkEvent, hSp9] using hSpSub128_48
      · simpa [mkEvent, hSp10] using hSpSub128_48
      · simpa [mkEvent, hSp11] using hSpSub128_48
      · simpa [mkEvent, hSp12] using hSpSub128_48
      · simpa [mkEvent, hSp13] using hSpSub128_48
      · simpa [mkEvent, hSp14] using (show (e.cpu.reg 2#5 - sIn.reg 2#5).toNat ≤ 128 by
          have hle : sIn.reg 2#5 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr hSpLe; rw [BitVec.toNat_sub_of_le hle]; omega)
    have hStkAll : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
      intro ev hev; simp only [evs, List.mem_append] at hev
      rcases hev with ((hp | hc1) | hm) | hpo
      · exact hStkPre ev hp
      · exact hStkC1 ev hc1
      · exact hStkMid ev hm
      · exact hStkPost ev hpo
    have hdaPo0 : dataAccessesAt s9 inst_ldsp_8_a1 = [⟨false, s9.reg 2#5 + 8#64, 8⟩] := rfl
    have hdaPo1 : dataAccessesAt s10 execInst16 = [⟨true, s10.reg 11#5, 8⟩] := rfl
    have hdaPo2 : dataAccessesAt s11 inst_li_a0_0 = [] := rfl
    have hdaPo3 : dataAccessesAt s12 execInst13 = [⟨false, s12.reg 2#5 + 32#64, 8⟩] := rfl
    have hdaPo4 : dataAccessesAt s13 execInst14 = [] := rfl
    have hdaPo5 : dataAccessesAt s14 inst_jr_ra = [] := rfl
    have hFPo0 : ((List.range 8).map (fun k => s9.reg 2#5 + 8#64 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]; intro p hp
      simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩
      have hstk : stack e (s9.reg 2#5 + 8#64 + BitVec.ofNat 64 k) := hSpFrameSub (off := 24) (len := 8) (by omega) _ (by
        unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), hSp9, hSp64_nat, hSp48_8_nat, BitVec.toNat_ofNat,
          show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 40 + k) % 2 ^ 64 = (sIn.reg 2#5).toNat - 40 + k from Nat.mod_eq_of_lt (by omega)]; omega)
      simp [hstk]
    have hFPo1 : ((List.range 8).map (fun k => s10.reg 11#5 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]; intro p hp
      simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩
      have hstk : stack e (s10.reg 11#5 + BitVec.ofNat 64 k) := by
        apply hTmpSub; rw [hA1_10]; exact SailData.Mem.addr_within_sub hTmpFit (off := 0) (by omega) hk
      simp [hstk]
    have hFPo3 : ((List.range 8).map (fun k => s12.reg 2#5 + 32#64 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]; intro p hp
      simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩
      have hstk : stack e (s12.reg 2#5 + 32#64 + BitVec.ofNat 64 k) := hSpFrameSub (off := 48) (len := 8) (by omega) _ (by
        unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), hSp12, hSp64_nat, hSp48_32_nat, BitVec.toNat_ofNat,
          show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 16 + k) % 2 ^ 64 = (sIn.reg 2#5).toNat - 16 + k from Nat.mod_eq_of_lt (by omega)]; omega)
      simp [hstk]
    have hReadsPost : dataBytes e false evsPost = [] := by
      dsimp only [evsPost, dataBytes, mkEvent]; rw [hdaPo0, hdaPo1, hdaPo2, hdaPo3, hdaPo4, hdaPo5]
      simp [DataAccess.addresses, hFPo0, hFPo3]
    have hWritesPost : dataBytes e true evsPost = [] := by
      dsimp only [evsPost, dataBytes, mkEvent]; rw [hdaPo0, hdaPo1, hdaPo2, hdaPo3, hdaPo4, hdaPo5]
      simp [DataAccess.addresses, hFPo1]
    have hCallsPost : calls e evsPost = [] := by
      dsimp only [evsPost, calls, mkEvent, targetAt, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]; rfl
    have hReadsAll : dataBytes e false evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])
        else
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])) := by
      simp only [hEth1, ↓reduceIte, evs, dataBytes_append, hReadsPre, hReadsC1, hReadsMid, hReadsPost,
        List.nil_append, List.append_nil]
    have hWritesAll : dataBytes e true evs = [] := by
      simp only [evs, dataBytes_append, hWritesPre, hWritesC1, hWritesMid, hWritesPost, List.append_nil]
    have hCallsAll : calls e evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          [e.calleeName c1Base]
        else
          [e.calleeName c1Base, e.calleeName c2Base, e.calleeName c3Base]) := by
      simp only [hEth1, ↓reduceIte, evs, calls_append, hCallsPre, hCallsC1, hCallsMid, hCallsPost, List.append_nil]
    exact ⟨m15, s15, evs, hWalkAll, hB15, hA15', hLenAll, hStkAll, hPc15, hSp15, hA0_15, hPres15,
      hOut15, hUnch15, hNonStk15, hReadsAll, hWritesAll, hCallsAll⟩
  · -- Branch 2: hasEth1 = false -> bne not taken -> exec +24, tail call c2
    have hPc9 : s9.pc = execBase + BitVec.ofNat 64 24 := by
      rw [hs9_def]; dsimp only
      have heq0 : ¬(s8.reg 5#5 ≠ 0#64) := by rw [hT0_8, Bool.eq_false_iff.mpr hEth1]; decide
      simp [heq0, cpuAdvance_pc, hPc8, BitVec.add_assoc]
    -- Step 9: exec +24 c.ldsp a0, 0(sp) (inst_ldsp_0_a0 = 0x6502)
    have hWin4_9 : is_aligned_vaddr (.Virtaddr s9.pc) 4 = true → RAMWindow s9.pc 4 := fun _ => by
      simpa only [← hPc9] using hExecWin.offset (k := 24) (size := 4) (by decide)
    have hSpan2_9 : canReadSpan e.canRead s9.pc 2 = true := by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPc9, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (24 + j) % 2 ^ 64 = 24 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (24 + j)) % 2 ^ 64 = execBase.toNat + (24 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hSpan4_9 : is_aligned_vaddr (.Virtaddr s9.pc) 4 = true → canReadSpan e.canRead s9.pc 4 = true := fun _ => by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPc9, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (24 + j) % 2 ^ 64 = 24 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (24 + j)) % 2 ^ 64 = execBase.toNat + (24 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hw16_9 : readValue s9.mem s9.pc 2 = 0x6502#16 := by
      rw [hPc9, read16_exec s9 execBase hiE1 loE1 hiE2 loE2 24 (by decide) (hMemExec hNonStk9)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
    have hSpanSp9 : canReadSpan e.canRead (s9.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp9]
      apply canReadSpan_of; intro j hj
      exact (hadmBase.stackPerm _ (hSpFrameSub (off := 16) (len := 8) (by omega) _ (by
        unfold Within; rw [BitVec.toNat_add, hSp64_nat, hSp48_nat, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 48 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 48 + j from Nat.mod_eq_of_lt (by omega)]; omega))).1
    have hWinSp9 : RAMWindow (s9.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp9]
      unfold RAMWindow; rw [hSp48_nat]; omega
    have hAlignSp9 : (s9.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp9, hSp48_nat]; omega
    have hcpu9 : cpuStep s9 inst_ldsp_0_a0 = cpuPut (cpuAdvance s9 2) 10#5 (read64Mem s9.mem (s9.reg 2#5 + (0#12 : BitVec 12).signExtend 64)) := by
      simp [cpuStep, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨m10, hs9, hB10, hA10⟩ :=
      step_c_ldsp_gen m9 s9 execBase 56 24 (by decide) (by decide) 0x6502#16 inst_ldsp_0_a0 10#5 0#12
        (dec_ldsp_0_a0 m9 hB9) hw16_9 (by decide) rfl hcpu9
        hB9 hA9' hExecWin hExecBase2 hSpan2_9 hWin4_9 hSpan4_9 hPc9 hWinSp9 hAlignSp9 hSpanSp9
    obtain ⟨s10, h_our9⟩ : ∃ s10, s10 = cpuStep s9 inst_ldsp_0_a0 := ⟨_, rfl⟩
    have hA10' : StateAgrees e.canRead m10 s10 := by rwa [← h_our9] at hA10
    have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 10#5 (read64Mem s9.mem (s9.reg 2#5)) := by
      rw [h_our9]; rfl
    have hPc10 : s10.pc = execBase + BitVec.ofNat 64 26 := by rw [hs10_def, cpuPut_pc, cpuAdvance_pc, hPc9, BitVec.add_assoc]; rfl
    have hSp10 : s10.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp9
    have hA0_10 : s10.reg 10#5 = addr a.validator := by
      rw [hs10_def, cpuPut_reg]; simp only [show (10#5 = 0) = False from by decide, ↓reduceIte, hMem9_eq, hSp9]
      exact read64Mem_of_bytes (fun j hj => hMemF1_val j hj)
    have hMem10_eq : s10.mem = f1Cpu.mem := by rw [hs10_def, cpuPut_mem, cpuAdvance_mem, hMem9_eq]
    have hNonStk10 : ∀ p, ¬stack e p → s10.mem p = m p := fun p hp => hMem10_eq ▸ hNonStkF1 p hp
    -- Step 10: exec +26 c.ldsp a1, 8(sp) (inst_ldsp_8_a1 = 0x65a2)
    have hWin4_10 : is_aligned_vaddr (.Virtaddr s10.pc) 4 = true → RAMWindow s10.pc 4 := fun h => by
      have hm4 := mod4_of_aligned4 s10.pc h; have hnw := hExecWin.noWrap
      rw [hPc10, BitVec.toNat_add, BitVec.toNat_ofNat, show (26 : Nat) % 2 ^ 64 = 26 from by decide,
        show (execBase.toNat + 26) % 2 ^ 64 = execBase.toNat + 26 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
    have hSpan2_10 : canReadSpan e.canRead s10.pc 2 = true := by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPc10, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (26 + j) % 2 ^ 64 = 26 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (26 + j)) % 2 ^ 64 = execBase.toNat + (26 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hSpan4_10 : is_aligned_vaddr (.Virtaddr s10.pc) 4 = true → canReadSpan e.canRead s10.pc 4 = true := fun h => by
      have hm4 := mod4_of_aligned4 s10.pc h; have hnw := hExecWin.noWrap
      rw [hPc10, BitVec.toNat_add, BitVec.toNat_ofNat, show (26 : Nat) % 2 ^ 64 = 26 from by decide,
        show (execBase.toNat + 26) % 2 ^ 64 = execBase.toNat + 26 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
    have hw16_10 : readValue s10.mem s10.pc 2 = 0x65a2#16 := by
      rw [hPc10, read16_exec s10 execBase hiE1 loE1 hiE2 loE2 26 (by decide) (hMemExec hNonStk10)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
    have hSpanSp10 : canReadSpan e.canRead (s10.reg 2#5 + (8#12 : BitVec 12).signExtend 64) 8 = true := by
      rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSp10]
      apply canReadSpan_of; intro j hj
      exact (hadmBase.stackPerm _ (hSpFrameSub (off := 24) (len := 8) (by omega) _ (by
        unfold Within; rw [BitVec.toNat_add, hSp64_nat, hSp48_8_nat, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 40 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 40 + j from Nat.mod_eq_of_lt (by omega)]; omega))).1
    have hWinSp10 : RAMWindow (s10.reg 2#5 + (8#12 : BitVec 12).signExtend 64) 8 := by
      rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSp10]
      unfold RAMWindow; rw [hSp48_8_nat]; omega
    have hAlignSp10 : (s10.reg 2#5 + (8#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSp10, hSp48_8_nat]; omega
    have hcpu10 : cpuStep s10 inst_ldsp_8_a1 = cpuPut (cpuAdvance s10 2) 11#5 (read64Mem s10.mem (s10.reg 2#5 + (8#12 : BitVec 12).signExtend 64)) := by
      simp [cpuStep, show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl]
    obtain ⟨m11, hs10, hB11, hA11⟩ :=
      step_c_ldsp_gen m10 s10 execBase 56 26 (by decide) (by decide) 0x65a2#16 inst_ldsp_8_a1 11#5 8#12
        (dec_ldsp_8_a1 m10 hB10) hw16_10 (by decide) rfl hcpu10
        hB10 hA10' hExecWin hExecBase2 hSpan2_10 hWin4_10 hSpan4_10 hPc10 hWinSp10 hAlignSp10 hSpanSp10
    obtain ⟨s11, h_our10⟩ : ∃ s11, s11 = cpuStep s10 inst_ldsp_8_a1 := ⟨_, rfl⟩
    have hA11' : StateAgrees e.canRead m11 s11 := by rwa [← h_our10] at hA11
    have hs11_def : s11 = cpuPut (cpuAdvance s10 2) 11#5 (read64Mem s10.mem (s10.reg 2#5 + 8#64)) := by
      rw [h_our10]; rfl
    have hPc11 : s11.pc = execBase + BitVec.ofNat 64 28 := by rw [hs11_def, cpuPut_pc, cpuAdvance_pc, hPc10, BitVec.add_assoc]; rfl
    have hSp11 : s11.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp10
    have hA0_11 : s11.reg 10#5 = addr a.validator := by rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_10
    have hA1_11 : s11.reg 11#5 = addr tmpOut := by
      rw [hs11_def, cpuPut_reg]; simp only [show (11#5 = 0) = False from by decide, ↓reduceIte, hMem10_eq, hSp10]
      exact read64Mem_of_bytes (fun j hj => hMemF1_out j hj)
    have hMem11_eq : s11.mem = f1Cpu.mem := by rw [hs11_def, cpuPut_mem, cpuAdvance_mem, hMem10_eq]
    have hNonStk11 : ∀ p, ¬stack e p → s11.mem p = m p := fun p hp => hMem11_eq ▸ hNonStkF1 p hp
    -- Step 11: exec +28 auipc ra, hiE2
    have hw32_11 : readValue s11.mem s11.pc 4 = auipcWord hiE2 := by
      rw [hPc11, read32_exec s11 execBase hiE1 loE1 hiE2 loE2 28 (by decide) (hMemExec hNonStk11)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]
      exact word32_bytes_roundtrip (auipcWord hiE2)
    have hnrvc_11 : isRVC (readValue s11.mem s11.pc 2) = false := by
      rw [hPc11, read16_exec s11 execBase hiE1 loE1 hiE2 loE2 28 (by decide) (hMemExec hNonStk11)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]
      exact isRVC_of_low3 _ _ (auipc_low_mod4 hiE2)
    obtain ⟨m12, hs11, hB12, hA12⟩ :=
      step_auipc_gen m11 s11 execBase 56 28 (by decide) (by decide) hiE2 hw32_11 hnrvc_11
        hB11 hA11' hExecWin hExecBase2 hExecImgRead hPc11
    obtain ⟨s12, h_our11⟩ : ∃ s12, s12 = cpuStep s11 (inst_auipc hiE2) := ⟨_, rfl⟩
    have hA12' : StateAgrees e.canRead m12 s12 := by rwa [← h_our11] at hA12
    have hs12_def : s12 = cpuPut (cpuAdvance s11 4) 1#5 (s11.pc + (hiE2 +++ 0#12).signExtend 64) := by
      rw [h_our11]; exact cpuStep_auipc s11 hiE2
    have hPc12 : s12.pc = execBase + BitVec.ofNat 64 32 := by rw [hs12_def, cpuPut_pc, cpuAdvance_pc, hPc11, BitVec.add_assoc]; rfl
    have hSp12 : s12.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp11
    have hA0_12 : s12.reg 10#5 = addr a.validator := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_11
    have hA1_12 : s12.reg 11#5 = addr tmpOut := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_11
    have hRa12_add : s12.reg 1#5 + loE2.signExtend 64 = c2Base := by
      rw [hs12_def, cpuPut_reg]; simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, hPc11]
      rw [signExtend_auipc_shift hiE2]; exact hRelocE2
    have hTarget12Mod : (s12.reg 1#5 + loE2.signExtend 64).toNat % 2 = 0 := by rw [hRa12_add]; exact hC2Base2
    have hMem12_eq : s12.mem = f1Cpu.mem := by rw [hs12_def, cpuPut_mem, cpuAdvance_mem, hMem11_eq]
    have hNonStk12 : ∀ p, ¬stack e p → s12.mem p = m p := fun p hp => hMem12_eq ▸ hNonStkF1 p hp
    -- Step 12: exec +32 jalr ra, loE2(ra) -> c2Base
    have hw32_12 : readValue s12.mem s12.pc 4 = jalrWord loE2 := by
      rw [hPc12, read32_exec s12 execBase hiE1 loE1 hiE2 loE2 32 (by decide) (hMemExec hNonStk12)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]
      exact word32_bytes_roundtrip (jalrWord loE2)
    have hnrvc_12 : isRVC (readValue s12.mem s12.pc 2) = false := by
      rw [hPc12, read16_exec s12 execBase hiE1 loE1 hiE2 loE2 32 (by decide) (hMemExec hNonStk12)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]
      exact isRVC_of_low3 _ _ (jalr_low_mod4 loE2)
    obtain ⟨m13, hs12, hB13, hA13⟩ :=
      step_jalr_gen m12 s12 execBase 56 32 (by decide) (by decide) loE2 hw32_12 hnrvc_12
        hB12 hA12' hExecWin hExecBase2 hExecImgRead hPc12 hTarget12Mod
    obtain ⟨s13, h_our12⟩ : ∃ s13, s13 = cpuStep s12 (inst_jalr loE2) := ⟨_, rfl⟩
    have hA13' : StateAgrees e.canRead m13 s13 := by rwa [← h_our12] at hA13
    have hs13_def : s13 = { cpuPut s12 1#5 (cpuAdvance s12 4).pc with pc := Sail.BitVec.update (s12.reg 1#5 + loE2.signExtend 64) 0 0#1 } := by
      rw [h_our12]; exact cpuStep_jalr s12 loE2
    have hPc13 : s13.pc = c2Base := by rw [hs13_def]; dsimp only; rw [sail_update_even _ hTarget12Mod, hRa12_add]
    have hRa13 : s13.reg 1#5 = execBase + BitVec.ofNat 64 36 := by
      rw [hs13_def, cpu_with_pc_reg, cpuPut_reg, cpuAdvance_pc, hPc12]
      simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, BitVec.add_assoc]; rfl
    have hRa13Mod : (s13.reg 1#5).toNat % 2 = 0 := by
      rw [hRa13]; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (36 : Nat) % 2 ^ 64 = 36 from by decide,
        show (execBase.toNat + 36) % 2 ^ 64 = execBase.toNat + 36 from Nat.mod_eq_of_lt (by omega)]; omega
    have hSp13 : s13.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs13_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hSp12
    have hA0_13 : s13.reg 10#5 = addr a.validator := by rw [hs13_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA0_12
    have hA1_13 : s13.reg 11#5 = addr tmpOut := by rw [hs13_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA1_12
    have hMem13_eq : s13.mem = f1Cpu.mem := by rw [hs13_def, cpu_with_pc_mem, cpuPut_mem, hMem12_eq]
    have hNonStk13 : ∀ p, ¬stack e p → s13.mem p = m p := fun p hp => hMem13_eq ▸ hNonStkF1 p hp
    -- Call c2 (`lantern_has_compounding_withdrawal_credential`, 14 steps)
    obtain ⟨f2Sail, f2Cpu, evsC2, hWalkC2, _, _, hBF2, hAF2, hLenC2, hStkC2, _,
        hPcF2, hSpF2, hA0F2, hPresF2, hOutC2, hUnchC2, hNonStkF2, hReadsC2, hWritesC2, hCallsC2⟩ :=
      eval_c2_phase e m a hadmBase hEnt c2Base c3Base (execBase + BitVec.ofNat 64 36) hiC3 loC3 tmpOut
        hCR hC2Name hC3Name hRelocC3 hC2Win hC2Align hC2Pad22 hC2Pad23 hC2Props hC2Disj3 hMemInitC2
        hC3Win hC3Align hC3Props hMemInitC3 hTmpSub hTmpAlign hTmpFit hTmpApartVal hStackBound
        m13 s13 hB13 hA13' hPc13 hRa13 (by rw [← hRa13]; exact hRa13Mod)
        (by rw [hSp13]; exact hSpSub112) (by rw [hSp13, hSp48_nat]; omega)
        (by rw [hSp13]; exact hFrameC2) (by rw [hSp13]; exact hTmpNotInC2Frame)
        (by rw [hSp13, hSp48_nat]; omega) (by rw [hSp13, hSp48_nat]; omega) hA0_13 hA1_13 hNonStk13
    have hSpF2' : f2Cpu.reg 2#5 = sIn.reg 2#5 - 48#64 := hSpF2.trans hSp13
    have hMemF2_ra : ∀ j < 8, f2Cpu.mem (sIn.reg 2#5 - 48#64 + 32#64 + BitVec.ofNat 64 j) = retPc.extractLsb' (8 * j) 8 := fun j hj => by
      have hpNotTmp : ¬Within tmpOut 8 (sIn.reg 2#5 - 48#64 + 32#64 + BitVec.ofNat 64 j) := fun hw =>
        hTmpNot32 _ hw (by unfold Within; rw [BitVec.toNat_add (sIn.reg 2#5 - 48#64 + 32#64) (BitVec.ofNat 64 j), hSp48_32_nat, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 16 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 16 + j from Nat.mod_eq_of_lt (by omega)]; omega)
      have hpNotC2Fr : ¬Within (s13.reg 2#5 - 16#64).toNat 16 (sIn.reg 2#5 - 48#64 + 32#64 + BitVec.ofNat 64 j) := by
        rw [hSp13, hSp48_sub16]; unfold Within
        rw [BitVec.toNat_add (sIn.reg 2#5 - 48#64 + 32#64) (BitVec.ofNat 64 j), hSp48_32_nat, hSp64_nat, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 16 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 16 + j from Nat.mod_eq_of_lt (by omega)]; omega
      rw [hUnchC2 _ hpNotTmp hpNotC2Fr, hMem13_eq]; exact hMemF1_ra j hj
    have hMemF2_outside : ∀ p, ¬Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 64#64).toNat 64 p → f2Cpu.mem p = sIn.mem p := fun p h1 h2 => by
      have hpNotC2Fr : ¬Within (s13.reg 2#5 - 16#64).toNat 16 p := by
        rw [hSp13, hSp48_sub16]; exact fun hw => h2 (by unfold Within at hw ⊢; omega)
      rw [hUnchC2 p h1 hpNotC2Fr, hMem13_eq]
      exact hMemF1_outside p (fun hw => h2 (by unfold Within at hw ⊢; rw [hSp48_nat] at hw; rw [hSp64_nat]; omega))
    -- Step 13: exec +36 c.ldsp ra, 32(sp) (execInst13 = 0x7082)
    have hWin4_13 : is_aligned_vaddr (.Virtaddr f2Cpu.pc) 4 = true → RAMWindow f2Cpu.pc 4 := fun _ => by
      simpa only [← hPcF2] using hExecWin.offset (k := 36) (size := 4) (by decide)
    have hSpan2_13 : canReadSpan e.canRead f2Cpu.pc 2 = true := by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPcF2, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (36 + j) % 2 ^ 64 = 36 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (36 + j)) % 2 ^ 64 = execBase.toNat + (36 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hSpan4_13 : is_aligned_vaddr (.Virtaddr f2Cpu.pc) 4 = true → canReadSpan e.canRead f2Cpu.pc 4 = true := fun _ => by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPcF2, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (36 + j) % 2 ^ 64 = 36 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (36 + j)) % 2 ^ 64 = execBase.toNat + (36 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hw16_13 : readValue f2Cpu.mem f2Cpu.pc 2 = 0x7082#16 := by
      rw [hPcF2, read16_exec f2Cpu execBase hiE1 loE1 hiE2 loE2 36 (by decide) (hMemExec hNonStkF2)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
    have hSpanSp13 : canReadSpan e.canRead (f2Cpu.reg 2#5 + (32#12 : BitVec 12).signExtend 64) 8 = true := by
      rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hSpF2']
      apply canReadSpan_of; intro j hj
      exact (hadmBase.stackPerm _ (hSpFrameSub (off := 48) (len := 8) (by omega) _ (by
        unfold Within; rw [BitVec.toNat_add, hSp64_nat, hSp48_32_nat, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 16 + j) % 2 ^ 64 = (sIn.reg 2#5).toNat - 16 + j from Nat.mod_eq_of_lt (by omega)]; omega))).1
    have hWinSp13 : RAMWindow (f2Cpu.reg 2#5 + (32#12 : BitVec 12).signExtend 64) 8 := by
      rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hSpF2']; unfold RAMWindow; rw [hSp48_32_nat]; omega
    have hAlignSp13 : (f2Cpu.reg 2#5 + (32#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
      rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hSpF2', hSp48_32_nat]; omega
    have hcpu13 : cpuStep f2Cpu execInst13 = cpuPut (cpuAdvance f2Cpu 2) 1#5 (read64Mem f2Cpu.mem (f2Cpu.reg 2#5 + (32#12 : BitVec 12).signExtend 64)) := by
      simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep,
        show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl]
    obtain ⟨m14, hs13, hB14, hA14⟩ :=
      step_c_ldsp_gen f2Sail f2Cpu execBase 56 36 (by decide) (by decide) 0x7082#16 execInst13 1#5 32#12
        (execDec13 f2Sail hBF2) hw16_13 (by decide) rfl hcpu13
        hBF2 hAF2 hExecWin hExecBase2 hSpan2_13 hWin4_13 hSpan4_13 hPcF2 hWinSp13 hAlignSp13 hSpanSp13
    obtain ⟨s14, h_our13⟩ : ∃ s14, s14 = cpuStep f2Cpu execInst13 := ⟨_, rfl⟩
    have hA14' : StateAgrees e.canRead m14 s14 := by rwa [← h_our13] at hA14
    have hs14_def : s14 = cpuPut (cpuAdvance f2Cpu 2) 1#5 (read64Mem f2Cpu.mem (f2Cpu.reg 2#5 + 32#64)) := by
      rw [h_our13]; simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep]
    have hPc14 : s14.pc = execBase + BitVec.ofNat 64 38 := by rw [hs14_def, cpuPut_pc, cpuAdvance_pc, hPcF2, BitVec.add_assoc]; rfl
    have hSp14 : s14.reg 2#5 = sIn.reg 2#5 - 48#64 := by rw [hs14_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSpF2'
    have hA0_14 : s14.reg 10#5 = 0#64 := by rw [hs14_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0F2
    have hRa14 : s14.reg 1#5 = retPc := by
      rw [hs14_def, cpuPut_reg]; simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, hSpF2']
      exact read64Mem_of_bytes (fun j hj => hMemF2_ra j hj)
    have hMem14_eq : s14.mem = f2Cpu.mem := by rw [hs14_def, cpuPut_mem, cpuAdvance_mem]
    have hNonStk14 : ∀ p, ¬stack e p → s14.mem p = m p := fun p hp => hMem14_eq ▸ hNonStkF2 p hp
    -- Step 14: exec +38 c.addi16sp +48 (execInst14 = 0x6145)
    have hWin4_14 : is_aligned_vaddr (.Virtaddr s14.pc) 4 = true → RAMWindow s14.pc 4 := fun h => by
      have hm4 := mod4_of_aligned4 s14.pc h; have hnw := hExecWin.noWrap
      rw [hPc14, BitVec.toNat_add, BitVec.toNat_ofNat, show (38 : Nat) % 2 ^ 64 = 38 from by decide,
        show (execBase.toNat + 38) % 2 ^ 64 = execBase.toNat + 38 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
    have hSpan2_14 : canReadSpan e.canRead s14.pc 2 = true := by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPc14, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (38 + j) % 2 ^ 64 = 38 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (38 + j)) % 2 ^ 64 = execBase.toNat + (38 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hSpan4_14 : is_aligned_vaddr (.Virtaddr s14.pc) 4 = true → canReadSpan e.canRead s14.pc 4 = true := fun h => by
      have hm4 := mod4_of_aligned4 s14.pc h; have hnw := hExecWin.noWrap
      rw [hPc14, BitVec.toNat_add, BitVec.toNat_ofNat, show (38 : Nat) % 2 ^ 64 = 38 from by decide,
        show (execBase.toNat + 38) % 2 ^ 64 = execBase.toNat + 38 from Nat.mod_eq_of_lt (by omega)] at hm4; omega
    have hw16_14 : readValue s14.mem s14.pc 2 = 0x6145#16 := by
      rw [hPc14, read16_exec s14 execBase hiE1 loE1 hiE2 loE2 38 (by decide) (hMemExec hNonStk14)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
    have hexec14 : (executeSupported (.Make_instruction_I (.ITYPE ((3#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI)))).run
        (setNextPC m14 (cpuAdvance s14 2).pc) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m14 (cpuAdvance s14 2).pc) 2#5 (s14.reg 2#5 + 48#64)) := by
      have h := exec_ITYPE (setNextPC m14 (cpuAdvance s14 2).pc) s14 (hA14'.regs.next _)
        ((3#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
      dsimp only at h
      simpa [show (((3#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64 : BitVec 64) = 48#64 from rfl] using h
    obtain ⟨m15, hs14, hB15, hA15⟩ :=
      step_c_gpr_expanded m14 s14 execBase 56 38 (by decide) (by decide) 0x6145#16 execInst14
        (.Make_instruction_I (.ITYPE ((3#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI)))
        2#5 (s14.reg 2#5 + 48#64) (execDec14 m14 hB14) hw16_14 (by decide) rfl hexec14
        (by simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep])
        hB14 hA14' hExecWin hExecBase2 hSpan2_14 hWin4_14 hSpan4_14 hPc14
    obtain ⟨s15, h_our14⟩ : ∃ s15, s15 = cpuStep s14 execInst14 := ⟨_, rfl⟩
    have hA15' : StateAgrees e.canRead m15 s15 := by rwa [← h_our14] at hA15
    have hs15_def : s15 = cpuPut (cpuAdvance s14 2) 2#5 (s14.reg 2#5 + 48#64) := by
      rw [h_our14]; simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep]
    have hPc15 : s15.pc = execBase + BitVec.ofNat 64 40 := by rw [hs15_def, cpuPut_pc, cpuAdvance_pc, hPc14, BitVec.add_assoc]; rfl
    have hSp15 : s15.reg 2#5 = sIn.reg 2#5 := by
      rw [hs15_def, cpuPut_reg]; simp only [show (2#5 = 0) = False from by decide, ↓reduceIte, hSp14]; exact hSp48_add48
    have hRa15 : s15.reg 1#5 = retPc := by rw [hs15_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRa14
    have hA0_15 : s15.reg 10#5 = 0#64 := by rw [hs15_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_14
    have hMem15_eq : s15.mem = f2Cpu.mem := by rw [hs15_def, cpuPut_mem, cpuAdvance_mem, hMem14_eq]
    have hNonStk15 : ∀ p, ¬stack e p → s15.mem p = m p := fun p hp => hMem15_eq ▸ hNonStkF2 p hp
    -- Step 15: exec +40 c.jr ra (inst_jr_ra = 0x8082)
    have hWin4_15 : is_aligned_vaddr (.Virtaddr s15.pc) 4 = true → RAMWindow s15.pc 4 := fun _ => by
      simpa only [← hPc15] using hExecWin.offset (k := 40) (size := 4) (by decide)
    have hSpan2_15 : canReadSpan e.canRead s15.pc 2 = true := by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPc15, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (40 + j) % 2 ^ 64 = 40 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (40 + j)) % 2 ^ 64 = execBase.toNat + (40 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hSpan4_15 : is_aligned_vaddr (.Virtaddr s15.pc) 4 = true → canReadSpan e.canRead s15.pc 4 = true := fun _ => by
      apply canReadSpan_of; intro j hj; apply hExecImgRead
      rw [hPc15, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (40 + j) % 2 ^ 64 = 40 + j from Nat.mod_eq_of_lt (by omega),
        show (execBase.toNat + (40 + j)) % 2 ^ 64 = execBase.toNat + (40 + j) from Nat.mod_eq_of_lt (by omega)]; omega
    have hw16_15 : readValue s15.mem s15.pc 2 = 0x8082#16 := by
      rw [hPc15, read16_exec s15 execBase hiE1 loE1 hiE2 loE2 40 (by decide) (hMemExec hNonStk15)]
      simp [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.linkedByte]; decide
    obtain ⟨m16, hs15, hB16, hA16⟩ :=
      step_c_jr_ra_gen m15 s15 execBase 56 40 (by decide) (by decide) hw16_15
        hB15 hA15' hExecWin hExecBase2 hSpan2_15 hWin4_15 hSpan4_15 hPc15 (by rw [hRa15]; exact hRaMod)
    obtain ⟨s16, h_our15⟩ : ∃ s16, s16 = cpuStep s15 inst_jr_ra := ⟨_, rfl⟩
    have hA16' : StateAgrees e.canRead m16 s16 := by rwa [← h_our15] at hA16
    have hs16_def : s16 = { s15 with pc := s15.reg 1#5 } := by
      rw [h_our15]; simp [cpuStep, Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.cpuStep]
    have hPc16 : s16.pc = retPc := by rw [hs16_def]; exact hRa15
    have hSp16 : s16.reg 2#5 = sIn.reg 2#5 := by rw [hs16_def, cpu_with_pc_reg]; exact hSp15
    have hA0_16 : s16.reg 10#5 = 0#64 := by rw [hs16_def, cpu_with_pc_reg]; exact hA0_15
    have hMem16_eq : s16.mem = f2Cpu.mem := by rw [hs16_def, cpu_with_pc_mem, hMem15_eq]
    have hNonStk16 : ∀ p, ¬stack e p → s16.mem p = m p := fun p hp => hMem16_eq ▸ hNonStkF2 p hp
    have hOut16 : HoldsU64 s16.mem tmpOut (if HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ then 1 else 0) := by
      rw [HasExecutionWithdrawalCredential.hasExecutionBool_eq_or, Bool.eq_false_iff.mpr hEth1, Bool.false_or]
      rw [hMem16_eq]; exact hOutC2
    have hUnch16 : ∀ p, ¬Within tmpOut 8 p → ¬Within (sIn.reg 2#5 - 64#64).toNat 64 p → s16.mem p = sIn.mem p := fun p h1 h2 => by
      rw [hMem16_eq]; exact hMemF2_outside p h1 h2
    have hPres16 : ∀ r ∈ lp64dPreservedRegs, s16.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r) := by
      intro r hr; by_cases h2 : r = 2
      · subst h2; exact hSp16
      · obtain ⟨hn0, hn1, _, _, _, hn10, hn11, _, _⟩ := lp64d_preserved_ne r hr h2
        have hn2 := lp64d_preserved_ne2 r hr h2
        have hf2 : f2Cpu.reg (BitVec.ofNat 5 r) = s13.reg (BitVec.ofNat 5 r) := hPresF2 r hr
        have hs13_pres : s13.reg (BitVec.ofNat 5 r) = sIn.reg (BitVec.ofNat 5 r) := by
          rw [hs13_def, cpu_with_pc_reg, cpuPut_reg_ne _ hn0 hn1,
            hs12_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg,
            hs11_def, cpuPut_reg_ne _ hn0 hn11, cpuAdvance_reg,
            hs10_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg]
          exact hPresPre9 r hr h2
        rw [hs16_def, cpu_with_pc_reg,
          hs15_def, cpuPut_reg_ne _ hn0 hn2, cpuAdvance_reg,
          hs14_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg, hf2, hs13_pres]
    let evsMid1 : List Event :=
      [mkEvent s9 inst_ldsp_0_a0, mkEvent s10 inst_ldsp_8_a1,
       mkEvent s11 (inst_auipc hiE2), mkEvent s12 (inst_jalr loE2)]
    let evsPost : List Event :=
      [mkEvent f2Cpu execInst13, mkEvent s14 execInst14, mkEvent s15 inst_jr_ra]
    let evs := evsPre ++ evsC1 ++ evsMid ++ evsMid1 ++ evsC2 ++ evsPost
    have hWalkAll : ∀ d mEnd sEnd evsRest,
        SailDWalk e.canRead d m16 s16 mEnd sEnd evsRest →
        SailDWalk e.canRead (d + 1) mIn sIn mEnd sEnd (evs ++ evsRest) := fun d mEnd sEnd evsRest hWRest => by
      have hp : SailDWalk e.canRead (d + 1) f2Sail f2Cpu mEnd sEnd (evsPost ++ evsRest) :=
        SailDWalk.step (by decide) (by decide) hs13 h_our13 hA14'
          (SailDWalk.step (by decide) (by decide) hs14 h_our14 hA15'
            (SailDWalk.ret rfl hs15 h_our15 hA16' hWRest))
      have hc2w : SailDWalk e.canRead (d + 2) m13 s13 mEnd sEnd (evsC2 ++ (evsPost ++ evsRest)) :=
        hWalkC2 (d + 1) mEnd sEnd _ hp
      have hm1 : SailDWalk e.canRead (d + 1) m9 s9 mEnd sEnd (evsMid1 ++ (evsC2 ++ (evsPost ++ evsRest))) :=
        SailDWalk.step (by decide) (by decide) hs9 h_our9 hA10'
          (SailDWalk.step (by decide) (by decide) hs10 h_our10 hA11'
            (SailDWalk.step rfl rfl hs11 h_our11 hA12'
              (SailDWalk.call rfl hs12 h_our12 hA13' hc2w)))
      have h1 := hWalkPreMid d mEnd sEnd (evsMid1 ++ (evsC2 ++ (evsPost ++ evsRest))) hm1
      simpa only [evs, List.append_assoc] using h1
    have hLenAll : evs.length = Lantern.RISCV64.lantern_has_execution_withdrawal_credential.stepBound m ⟨a.validator, 0⟩ := by
      have he0 : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, 0⟩ = false := Bool.eq_false_iff.mpr hEth1
      simp only [evs, evsPre, evsMid, evsMid1, evsPost, List.length_append, List.length_cons, List.length_nil, hLenC1, hLenC2,
        Lantern.RISCV64.lantern_has_execution_withdrawal_credential.stepBound,
        Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.stepBound, he0, Bool.false_eq_true, ↓reduceIte]
    have hStkMid1 : ∀ ev ∈ evsMid1, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
      intro ev hev; simp only [evsMid1, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl
      · simpa [mkEvent, hSp9] using hSpSub128_48
      · simpa [mkEvent, hSp10] using hSpSub128_48
      · simpa [mkEvent, hSp11] using hSpSub128_48
      · simpa [mkEvent, hSp12] using hSpSub128_48
    have hStkPost : ∀ ev ∈ evsPost, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
      intro ev hev; simp only [evsPost, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · simpa [mkEvent, hSpF2'] using hSpSub128_48
      · simpa [mkEvent, hSp14] using hSpSub128_48
      · simpa [mkEvent, hSp15] using (show (e.cpu.reg 2#5 - sIn.reg 2#5).toNat ≤ 128 by
          have hle : sIn.reg 2#5 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr hSpLe; rw [BitVec.toNat_sub_of_le hle]; omega)
    have hStkAll : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
      intro ev hev; simp only [evs, List.mem_append] at hev
      rcases hev with ((((hp | hc1) | hm) | hm1) | hc2m) | hpo
      · exact hStkPre ev hp
      · exact hStkC1 ev hc1
      · exact hStkMid ev hm
      · exact hStkMid1 ev hm1
      · exact hStkC2 ev hc2m
      · exact hStkPost ev hpo
    have hdaM1_0 : dataAccessesAt s9 inst_ldsp_0_a0 = [⟨false, s9.reg 2#5, 8⟩] := rfl
    have hdaM1_1 : dataAccessesAt s10 inst_ldsp_8_a1 = [⟨false, s10.reg 2#5 + 8#64, 8⟩] := rfl
    have hdaM1_2 : dataAccessesAt s11 (inst_auipc hiE2) = [] := rfl
    have hdaM1_3 : dataAccessesAt s12 (inst_jalr loE2) = [] := rfl
    have hdaPo0 : dataAccessesAt f2Cpu execInst13 = [⟨false, f2Cpu.reg 2#5 + 32#64, 8⟩] := rfl
    have hdaPo1 : dataAccessesAt s14 execInst14 = [] := rfl
    have hdaPo2 : dataAccessesAt s15 inst_jr_ra = [] := rfl
    have hFM1_0 : ((List.range 8).map (fun k => s9.reg 2#5 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]; intro p hp
      simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩
      have hstk : stack e (s9.reg 2#5 + BitVec.ofNat 64 k) := hSpFrameSub (off := 16) (len := 8) (by omega) _ (by
        unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), hSp9, hSp64_nat, hSp48_nat, BitVec.toNat_ofNat,
          show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 48 + k) % 2 ^ 64 = (sIn.reg 2#5).toNat - 48 + k from Nat.mod_eq_of_lt (by omega)]; omega)
      simp [hstk]
    have hFM1_1 : ((List.range 8).map (fun k => s10.reg 2#5 + 8#64 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]; intro p hp
      simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩
      have hstk : stack e (s10.reg 2#5 + 8#64 + BitVec.ofNat 64 k) := hSpFrameSub (off := 24) (len := 8) (by omega) _ (by
        unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), hSp10, hSp64_nat, hSp48_8_nat, BitVec.toNat_ofNat,
          show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 40 + k) % 2 ^ 64 = (sIn.reg 2#5).toNat - 40 + k from Nat.mod_eq_of_lt (by omega)]; omega)
      simp [hstk]
    have hFPo0 : ((List.range 8).map (fun k => f2Cpu.reg 2#5 + 32#64 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]; intro p hp
      simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩
      have hstk : stack e (f2Cpu.reg 2#5 + 32#64 + BitVec.ofNat 64 k) := hSpFrameSub (off := 48) (len := 8) (by omega) _ (by
        unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), hSpF2', hSp64_nat, hSp48_32_nat, BitVec.toNat_ofNat,
          show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega),
          show ((sIn.reg 2#5).toNat - 16 + k) % 2 ^ 64 = (sIn.reg 2#5).toNat - 16 + k from Nat.mod_eq_of_lt (by omega)]; omega)
      simp [hstk]
    have hReadsMid1 : dataBytes e false evsMid1 = [] := by
      dsimp only [evsMid1, dataBytes, mkEvent]; rw [hdaM1_0, hdaM1_1, hdaM1_2, hdaM1_3]
      simp [DataAccess.addresses, hFM1_0, hFM1_1]
    have hWritesMid1 : dataBytes e true evsMid1 = [] := by
      dsimp only [evsMid1, dataBytes, mkEvent]; rw [hdaM1_0, hdaM1_1, hdaM1_2, hdaM1_3]; simp
    have hCallsMid1 : calls e evsMid1 = [e.calleeName c2Base] := by
      have hTc2 : Sail.BitVec.update (s12.reg 1#5 + loE2.signExtend 64) 0 0#1 = c2Base := by
        rw [sail_update_even _ hTarget12Mod, hRa12_add]
      dsimp only [evsMid1, calls, mkEvent, targetAt, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
      simp only [List.filterMap_cons, List.filterMap_nil, Option.map_none, Option.map_some, hTc2]
    have hReadsPost : dataBytes e false evsPost = [] := by
      dsimp only [evsPost, dataBytes, mkEvent]; rw [hdaPo0, hdaPo1, hdaPo2]
      simp [DataAccess.addresses, hFPo0]
    have hWritesPost : dataBytes e true evsPost = [] := by
      dsimp only [evsPost, dataBytes, mkEvent]; rw [hdaPo0, hdaPo1, hdaPo2]; simp
    have hCallsPost : calls e evsPost = [] := by
      dsimp only [evsPost, calls, mkEvent, targetAt, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]; rfl
    have hReadsAll : dataBytes e false evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])
        else
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])) := by
      simp only [Bool.eq_false_iff.mpr hEth1, Bool.false_eq_true, ↓reduceIte, evs, dataBytes_append,
        hReadsPre, hReadsC1, hReadsMid, hReadsMid1, hReadsC2, hReadsPost, List.nil_append, List.append_nil]
    have hWritesAll : dataBytes e true evs = [] := by
      simp only [evs, dataBytes_append, hWritesPre, hWritesC1, hWritesMid, hWritesMid1, hWritesC2, hWritesPost, List.append_nil]
    have hCallsAll : calls e evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          [e.calleeName c1Base]
        else
          [e.calleeName c1Base, e.calleeName c2Base, e.calleeName c3Base]) := by
      simp only [Bool.eq_false_iff.mpr hEth1, Bool.false_eq_true, ↓reduceIte, evs, calls_append,
        hCallsPre, hCallsC1, hCallsMid, hCallsMid1, hCallsC2, hCallsPost, List.append_nil]; rfl
    exact ⟨m16, s16, evs, hWalkAll, hB16, hA16', hLenAll, hStkAll, hPc16, hSp16, hA0_16, hPres16,
      hOut16, hUnch16, hNonStk16, hReadsAll, hWritesAll, hCallsAll⟩

set_option maxHeartbeats 2000000 in
private theorem u64At_eq_of_mem_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a := by
  have hk : ∀ k < 8, byteAt m₁ (a + k) = byteAt m₂ (a + k) := fun k hk => by
    simp only [byteAt, h k hk]
  have h0 : byteAt m₁ a = byteAt m₂ a := by simpa using hk 0 (by omega)
  have h1 : byteAt m₁ (a + 1) = byteAt m₂ (a + 1) := hk 1 (by omega)
  have h2 : byteAt m₁ (a + 1 + 1) = byteAt m₂ (a + 1 + 1) := hk 2 (by omega)
  have h3 : byteAt m₁ (a + 1 + 1 + 1) = byteAt m₂ (a + 1 + 1 + 1) := hk 3 (by omega)
  have h4 : byteAt m₁ (a + 1 + 1 + 1 + 1) = byteAt m₂ (a + 1 + 1 + 1 + 1) := hk 4 (by omega)
  have h5 : byteAt m₁ (a + 1 + 1 + 1 + 1 + 1) = byteAt m₂ (a + 1 + 1 + 1 + 1 + 1) := hk 5 (by omega)
  have h6 : byteAt m₁ (a + 1 + 1 + 1 + 1 + 1 + 1) = byteAt m₂ (a + 1 + 1 + 1 + 1 + 1 + 1) := hk 6 (by omega)
  have h7 : byteAt m₁ (a + 1 + 1 + 1 + 1 + 1 + 1 + 1) = byteAt m₂ (a + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hk 7 (by omega)
  simp only [u64At, readLE, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (tailOff : Nat) (hTailOff2 : tailOff % 2 = 0) (hTailOffEnd : tailOff + 42 ≤ 76)
    (hCR : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hPlaced76 : RAMWindow e.base 76) (hBase4 : e.base.toNat % 4 = 0)
    (hImgRead76 : ∀ p, Within e.base.toNat 76 p → e.canRead p 1 = true)
    (hTailNoOut : ∀ i < 42, ¬Within a.out 8 (e.base + BitVec.ofNat 64 (tailOff + i)))
    (mT : SailMachine) (sT : CPU)
    (hBT : ScalarBoard mT) (hAT : StateAgrees e.canRead mT sT)
    (hPcT : sT.pc = e.base + BitVec.ofNat 64 tailOff)
    (hSpT : sT.reg 2#5 = e.cpu.reg 2#5 - 64#64)
    (hPresT : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hMemT_val : ∀ j < 8, sT.mem (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8)
    (hMemT_bal : ∀ j < 8, sT.mem (e.cpu.reg 2#5 - 64#64 + 8#64 + BitVec.ofNat 64 j) = (addr a.balance).extractLsb' (8 * j) 8)
    (hMemT_out : ∀ j < 8, sT.mem (e.cpu.reg 2#5 - 64#64 + 16#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8)
    (hMemT_max : HoldsU64 sT.mem (e.cpu.reg 2#5 - 64#64 + 24#64).toNat (maxEffVal m a))
    (hMemT_cred : HoldsU64 sT.mem (e.cpu.reg 2#5 - 64#64 + 32#64).toNat (if credFlag m a then 1 else 0))
    (hMemT_ra : ∀ j < 8, sT.mem (e.cpu.reg 2#5 - 64#64 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8)
    (hNonStkT : ∀ p, ¬stack e p → sT.mem p = m p)
    (hMemTail : ∀ i < 42, sT.mem (e.base + BitVec.ofNat 64 (tailOff + i)) = tailByte i) :
    ∃ (fSail : SailMachine) (fCpu : CPU) (evs : List Event),
      SailDWalk e.canRead 0 mT sT fSail fCpu evs ∧
      evs.length = 14 + tailExtraSteps m a ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      HoldsU64 fCpu.mem a.out (if isPartiallyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → fCpu.mem p = m p) ∧
      dataBytes e false evs =
        ((List.range 8).map (fun k => addr (a.validator + 80) + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) ++
        ((List.range 8).map (fun k => addr a.balance + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) ∧
      dataBytes e true evs = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) ∧
      calls e evs = [] := by
  have hBase2 : e.base.toNat % 2 = 0 := by omega
  have hStackBound : e.bound = 128 := by simpa [spec] using hadmBase.stackBound
  have hSpRAM := hadmBase.stackRAM
  have hSpAlign := hadmBase.spAligned
  have hRaMod := hadmBase.raEven
  have hr2_eq : (e.cpu.reg 2 : Addr) = e.cpu.reg 2#5 := rfl
  rw [show spec.stackBound .riscv64 m a = 128 from rfl, hr2_eq] at hSpRAM
  rw [hr2_eq] at hSpAlign
  have h64le : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hSp64_nat : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
    rw [BitVec.toNat_sub_of_le h64le]; rfl
  have hSpOff_nat : ∀ k ≤ 56, (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 64 + k := by
    intro k hk; rw [BitVec.toNat_add, hSp64_nat, BitVec.toNat_ofNat,
      show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega),
      show ((e.cpu.reg 2#5).toNat - 64 + k) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + k from Nat.mod_eq_of_lt (by omega)]
  have hSp64_sub128 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 64#64)).toNat ≤ 128 := by
    have hle : e.cpu.reg 2#5 - 64#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [hSp64_nat]; omega)
    rw [BitVec.toNat_sub_of_le hle, hSp64_nat]; omega
  have hSp64_add64 : e.cpu.reg 2#5 - 64#64 + 64#64 = e.cpu.reg 2#5 := BitVec.sub_add_cancel _ _
  have hSpFrameSub : ∀ {off len : Nat}, off + len ≤ 64 →
      ∀ p, Within ((e.cpu.reg 2#5 - 64#64).toNat + off) len p → stack e p := by
    intro off len hlen p hp; unfold stack; unfold Within at hp
    rw [hr2_eq, hStackBound]; rw [hSp64_nat] at hp; omega
  have hWin4_tail : ∀ off, off + 2 ≤ 42 → is_aligned_vaddr (.Virtaddr (e.base + BitVec.ofNat 64 (tailOff + off))) 4 = true →
      RAMWindow (e.base + BitVec.ofNat 64 (tailOff + off)) 4 := fun off hoff h => by
    by_cases h4 : tailOff + off + 4 ≤ 76
    · exact hPlaced76.offset (k := tailOff + off) (size := 4) h4
    · have hm4 := mod4_of_aligned4 _ h; have hnw := hPlaced76.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (tailOff + off) % 2 ^ 64 = tailOff + off from Nat.mod_eq_of_lt (by omega),
        show (e.base.toNat + (tailOff + off)) % 2 ^ 64 = e.base.toNat + (tailOff + off) from Nat.mod_eq_of_lt (by omega)] at hm4
      omega
  have hSpan2_tail : ∀ off, off + 2 ≤ 42 → canReadSpan e.canRead (e.base + BitVec.ofNat 64 (tailOff + off)) 2 = true := fun off hoff => by
    apply canReadSpan_of; intro j hj; apply hImgRead76
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hPlaced76.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (tailOff + off + j) % 2 ^ 64 = tailOff + off + j from Nat.mod_eq_of_lt (by omega),
      show (e.base.toNat + (tailOff + off + j)) % 2 ^ 64 = e.base.toNat + (tailOff + off + j) from Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_tail : ∀ off, off + 2 ≤ 42 → is_aligned_vaddr (.Virtaddr (e.base + BitVec.ofNat 64 (tailOff + off))) 4 = true →
      canReadSpan e.canRead (e.base + BitVec.ofNat 64 (tailOff + off)) 4 = true := fun off hoff h => by
    by_cases h4 : tailOff + off + 4 ≤ 76
    · apply canReadSpan_of; intro j hj; apply hImgRead76
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hPlaced76.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (tailOff + off + j) % 2 ^ 64 = tailOff + off + j from Nat.mod_eq_of_lt (by omega),
        show (e.base.toNat + (tailOff + off + j)) % 2 ^ 64 = e.base.toNat + (tailOff + off + j) from Nat.mod_eq_of_lt (by omega)]; omega
    · have hm4 := mod4_of_aligned4 _ h; have hnw := hPlaced76.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (tailOff + off) % 2 ^ 64 = tailOff + off from Nat.mod_eq_of_lt (by omega),
        show (e.base.toNat + (tailOff + off)) % 2 ^ 64 = e.base.toNat + (tailOff + off) from Nat.mod_eq_of_lt (by omega)] at hm4
      omega
  have hSpSlotWin : ∀ k ≤ 48, k % 8 = 0 → RAMWindow ((e.cpu.reg 2#5 - 64#64) + BitVec.ofNat 64 k) 8 := fun k hk _ => by
    unfold RAMWindow; rw [hSpOff_nat k (by omega)]; omega
  have hSpSlotAlign : ∀ k ≤ 48, k % 8 = 0 → ((e.cpu.reg 2#5 - 64#64) + BitVec.ofNat 64 k).toNat % 8 = 0 := fun k hk h8 => by
    rw [hSpOff_nat k (by omega)]; omega
  have hSpSlotSpan : ∀ k ≤ 48, canReadSpan e.canRead ((e.cpu.reg 2#5 - 64#64) + BitVec.ofNat 64 k) 8 = true := fun k hk => by
    apply canReadSpan_of; intro j hj
    exact (hadmBase.stackPerm _ (hSpFrameSub (off := k) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat k (by omega), hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + k + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + k + j from Nat.mod_eq_of_lt (by omega)]; omega))).1
  have hSpSlotFilt : ∀ (spReg : Addr) (k : Nat), k ≤ 48 → spReg = e.cpu.reg 2#5 - 64#64 →
      ((List.range 8).map (fun j => spReg + BitVec.ofNat 64 k + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := fun spReg k hk hsp => by
    rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩
    have hstk : stack e (spReg + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := hSpFrameSub (off := k) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hsp, hSpOff_nat k (by omega), hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + k + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + k + j from Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hstk]
  -- Step 0: tail +0 c.ldsp a0, 0(sp) (inst_ldsp_0_a0 = 0x6502)
  have hw16_0 : readValue sT.mem sT.pc 2 = 0x6502#16 := by
    rw [hPcT, ← Nat.add_zero tailOff, read16_tail sT e.base 76 tailOff 0 (by omega) (by decide) hMemTail]
    simp [tailByte, linkedByte0]; try decide
  have hcpu0 : cpuStep sT inst_ldsp_0_a0 = cpuPut (cpuAdvance sT 2) 10#5 (read64Mem sT.mem (sT.reg 2#5 + (0#12 : BitVec 12).signExtend 64)) := by
    simp [cpuStep, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m1, hs0, hB1, hA1⟩ :=
    step_c_ldsp_gen mT sT e.base 76 (tailOff + 0) (by omega) (by omega) 0x6502#16 inst_ldsp_0_a0 10#5 0#12
      (dec_ldsp_0_a0 mT hBT) hw16_0 (by decide) rfl hcpu0
      hBT hAT hPlaced76 hBase2 (by rw [hPcT]; exact hSpan2_tail 0 (by decide))
      (by rw [hPcT]; exact hWin4_tail 0 (by decide)) (by rw [hPcT]; exact hSpan4_tail 0 (by decide))
      hPcT (by rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSpT]; simpa only [BitVec.add_zero] using hSpSlotWin 0 (by omega) (by decide))
      (by rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSpT]; simpa only [BitVec.add_zero] using hSpSlotAlign 0 (by omega) (by decide))
      (by rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSpT]; simpa only [BitVec.add_zero] using hSpSlotSpan 0 (by omega))
  obtain ⟨s1, h_our0⟩ : ∃ s1, s1 = cpuStep sT inst_ldsp_0_a0 := ⟨_, rfl⟩
  have hA1' : StateAgrees e.canRead m1 s1 := by rwa [← h_our0] at hA1
  have hs1_def : s1 = cpuPut (cpuAdvance sT 2) 10#5 (read64Mem sT.mem (sT.reg 2#5)) := by rw [h_our0]; rfl
  have hPc1 : s1.pc = e.base + BitVec.ofNat 64 (tailOff + 2) := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPcT, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSp1 : s1.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSpT
  have hA0_1 : s1.reg 10#5 = addr a.validator := by
    rw [hs1_def, cpuPut_reg]; simp only [show (10#5 = 0) = False from by decide, ↓reduceIte, hSpT]
    exact read64Mem_of_bytes (fun j hj => hMemT_val j hj)
  have hMem1_eq : s1.mem = sT.mem := by rw [hs1_def, cpuPut_mem, cpuAdvance_mem]
  -- Step 1: tail +2 c.ldsp a1, 8(sp) (inst_ldsp_8_a1 = 0x65a2)
  have hw16_1 : readValue s1.mem s1.pc 2 = 0x65a2#16 := by
    rw [hPc1, read16_tail s1 e.base 76 tailOff 2 (by omega) (by decide) (fun i hi => hMem1_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hcpu1 : cpuStep s1 inst_ldsp_8_a1 = cpuPut (cpuAdvance s1 2) 11#5 (read64Mem s1.mem (s1.reg 2#5 + (8#12 : BitVec 12).signExtend 64)) := by
    simp [cpuStep, show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl]
  obtain ⟨m2, hs1, hB2, hA2⟩ :=
    step_c_ldsp_gen m1 s1 e.base 76 (tailOff + 2) (by omega) (by omega) 0x65a2#16 inst_ldsp_8_a1 11#5 8#12
      (dec_ldsp_8_a1 m1 hB1) hw16_1 (by decide) rfl hcpu1
      hB1 hA1' hPlaced76 hBase2 (by rw [hPc1]; exact hSpan2_tail 2 (by decide))
      (by rw [hPc1]; exact hWin4_tail 2 (by decide)) (by rw [hPc1]; exact hSpan4_tail 2 (by decide))
      hPc1 (by rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSp1]; exact hSpSlotWin 8 (by omega) (by decide))
      (by rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSp1]; exact hSpSlotAlign 8 (by omega) (by decide))
      (by rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSp1]; exact hSpSlotSpan 8 (by omega))
  obtain ⟨s2, h_our1⟩ : ∃ s2, s2 = cpuStep s1 inst_ldsp_8_a1 := ⟨_, rfl⟩
  have hA2' : StateAgrees e.canRead m2 s2 := by rwa [← h_our1] at hA2
  have hs2_def : s2 = cpuPut (cpuAdvance s1 2) 11#5 (read64Mem s1.mem (s1.reg 2#5 + 8#64)) := by rw [h_our1]; rfl
  have hPc2 : s2.pc = e.base + BitVec.ofNat 64 (tailOff + 4) := by
    rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hPc1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSp2 : s2.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp1
  have hA0_2 : s2.reg 10#5 = addr a.validator := by rw [hs2_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_1
  have hA1_2 : s2.reg 11#5 = addr a.balance := by
    rw [hs2_def, cpuPut_reg]; simp only [show (11#5 = 0) = False from by decide, ↓reduceIte, hSp1, hMem1_eq]
    exact read64Mem_of_bytes (fun j hj => hMemT_bal j hj)
  have hMem2_eq : s2.mem = sT.mem := by rw [hs2_def, cpuPut_mem, cpuAdvance_mem, hMem1_eq]
  -- Step 2: tail +4 c.ldsp t0, 32(sp) (inst_ldsp_32_t0 = 0x7282)
  have hw16_2 : readValue s2.mem s2.pc 2 = 0x7282#16 := by
    rw [hPc2, read16_tail s2 e.base 76 tailOff 4 (by omega) (by decide) (fun i hi => hMem2_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hcpu2 : cpuStep s2 inst_ldsp_32_t0 = cpuPut (cpuAdvance s2 2) 5#5 (read64Mem s2.mem (s2.reg 2#5 + (32#12 : BitVec 12).signExtend 64)) := by
    simp [cpuStep, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl]
  obtain ⟨m3, hs2, hB3, hA3⟩ :=
    step_c_ldsp_gen m2 s2 e.base 76 (tailOff + 4) (by omega) (by omega) 0x7282#16 inst_ldsp_32_t0 5#5 32#12
      (dec_ldsp_32_t0 m2 hB2) hw16_2 (by decide) rfl hcpu2
      hB2 hA2' hPlaced76 hBase2 (by rw [hPc2]; exact hSpan2_tail 4 (by decide))
      (by rw [hPc2]; exact hWin4_tail 4 (by decide)) (by rw [hPc2]; exact hSpan4_tail 4 (by decide))
      hPc2 (by rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hSp2]; exact hSpSlotWin 32 (by omega) (by decide))
      (by rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hSp2]; exact hSpSlotAlign 32 (by omega) (by decide))
      (by rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hSp2]; exact hSpSlotSpan 32 (by omega))
  obtain ⟨s3, h_our2⟩ : ∃ s3, s3 = cpuStep s2 inst_ldsp_32_t0 := ⟨_, rfl⟩
  have hA3' : StateAgrees e.canRead m3 s3 := by rwa [← h_our2] at hA3
  have hs3_def : s3 = cpuPut (cpuAdvance s2 2) 5#5 (read64Mem s2.mem (s2.reg 2#5 + 32#64)) := by rw [h_our2]; rfl
  have hPc3 : s3.pc = e.base + BitVec.ofNat 64 (tailOff + 6) := by
    rw [hs3_def, cpuPut_pc, cpuAdvance_pc, hPc2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSp3 : s3.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp2
  have hA0_3 : s3.reg 10#5 = addr a.validator := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_2
  have hA1_3 : s3.reg 11#5 = addr a.balance := by rw [hs3_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_2
  have hT0_3 : s3.reg 5#5 = if credFlag m a then 1#64 else 0#64 := by
    rw [hs3_def, cpuPut_reg]; simp only [show (5#5 = 0) = False from by decide, ↓reduceIte, hSp2, hMem2_eq]
    have hfit32 : Fits (e.cpu.reg 2#5 - 64#64 + 32#64).toNat 8 := by unfold Fits; rw [hSpOff_nat 32 (by omega)]; omega
    have hsc : e.cpu.reg 2#5 - 64#64 + 32#64 = addr (e.cpu.reg 2#5 - 64#64 + 32#64).toNat :=
      (BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])).symm
    rw [hsc, SailData.Mem.read64Mem_eq_ofNat_u64At sT.mem _ hfit32, hMemT_cred.2]
    by_cases hc : credFlag m a = true <;> simp [hc]
  have hMem3_eq : s3.mem = sT.mem := by rw [hs3_def, cpuPut_mem, cpuAdvance_mem, hMem2_eq]
  -- Step 3: tail +6 c.ldsp t1, 24(sp) (inst_ldsp_24_t1 = 0x6362)
  have hw16_3 : readValue s3.mem s3.pc 2 = 0x6362#16 := by
    rw [hPc3, read16_tail s3 e.base 76 tailOff 6 (by omega) (by decide) (fun i hi => hMem3_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hcpu3 : cpuStep s3 inst_ldsp_24_t1 = cpuPut (cpuAdvance s3 2) 6#5 (read64Mem s3.mem (s3.reg 2#5 + (24#12 : BitVec 12).signExtend 64)) := by
    simp [cpuStep, show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl]
  obtain ⟨m4, hs3, hB4, hA4⟩ :=
    step_c_ldsp_gen m3 s3 e.base 76 (tailOff + 6) (by omega) (by omega) 0x6362#16 inst_ldsp_24_t1 6#5 24#12
      (dec_ldsp_24_t1 m3 hB3) hw16_3 (by decide) rfl hcpu3
      hB3 hA3' hPlaced76 hBase2 (by rw [hPc3]; exact hSpan2_tail 6 (by decide))
      (by rw [hPc3]; exact hWin4_tail 6 (by decide)) (by rw [hPc3]; exact hSpan4_tail 6 (by decide))
      hPc3 (by rw [show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl, hSp3]; exact hSpSlotWin 24 (by omega) (by decide))
      (by rw [show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl, hSp3]; exact hSpSlotAlign 24 (by omega) (by decide))
      (by rw [show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl, hSp3]; exact hSpSlotSpan 24 (by omega))
  obtain ⟨s4, h_our3⟩ : ∃ s4, s4 = cpuStep s3 inst_ldsp_24_t1 := ⟨_, rfl⟩
  have hA4' : StateAgrees e.canRead m4 s4 := by rwa [← h_our3] at hA4
  have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 6#5 (read64Mem s3.mem (s3.reg 2#5 + 24#64)) := by rw [h_our3]; rfl
  have hPc4 : s4.pc = e.base + BitVec.ofNat 64 (tailOff + 8) := by
    rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hPc3, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSp4 : s4.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp3
  have hA0_4 : s4.reg 10#5 = addr a.validator := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_3
  have hA1_4 : s4.reg 11#5 = addr a.balance := by rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_3
  have hT0_4 : s4.reg 5#5 = if credFlag m a then 1#64 else 0#64 := by
    rw [hs4_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hT0_3
  have hT1_4 : s4.reg 6#5 = BitVec.ofNat 64 (maxEffVal m a) := by
    rw [hs4_def, cpuPut_reg]; simp only [show (6#5 = 0) = False from by decide, ↓reduceIte, hSp3, hMem3_eq]
    have hfit24 : Fits (e.cpu.reg 2#5 - 64#64 + 24#64).toNat 8 := by unfold Fits; rw [hSpOff_nat 24 (by omega)]; omega
    have hsc : e.cpu.reg 2#5 - 64#64 + 24#64 = addr (e.cpu.reg 2#5 - 64#64 + 24#64).toNat :=
      (BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])).symm
    rw [hsc, SailData.Mem.read64Mem_eq_ofNat_u64At sT.mem _ hfit24, hMemT_max.2]
  have hMem4_eq : s4.mem = sT.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem, hMem3_eq]
  -- Step 4: tail +8 ld t2, 80(a0) (inst_ld_80_t2 = 0x05053383)
  have hw32_4 : readValue s4.mem s4.pc 4 = 0x05053383#32 := by
    rw [hPc4, read32_tail s4 e.base 76 tailOff 8 (by omega) (by decide) (fun i hi => hMem4_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hnrvc_4 : isRVC (readValue s4.mem s4.pc 2) = false := by
    rw [hPc4, read16_tail s4 e.base 76 tailOff 8 (by omega) (by decide) (fun i hi => hMem4_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have ha80eq : addr a.validator + (80#12 : BitVec 12).signExtend 64 = addr (a.validator + 80) := by
    apply BitVec.eq_of_toNat_eq; have hvf := hEnt.2.2.1; unfold Fits at hvf
    dsimp only [addr]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show ((80#12 : BitVec 12).signExtend 64).toNat = 80 from rfl,
      show a.validator % 2 ^ 64 = a.validator from Nat.mod_eq_of_lt (by omega),
      show (a.validator + 80) % 2 ^ 64 = a.validator + 80 from Nat.mod_eq_of_lt (by omega)]
  have hVal80_fit : Fits (a.validator + 80) 8 := by unfold Fits; have hvf := hEnt.2.2.1; unfold Fits at hvf; omega
  have hVal80_read : ∀ j < 8, e.canRead (addr (a.validator + 80) + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hadmBase.readPerm _ (Or.inl (SailData.Mem.addr_within_sub hEnt.2.2.1 (off := 80) (by omega) hj))
  have hVal80_win : RAMWindow (s4.reg 10#5 + (80#12 : BitVec 12).signExtend 64) 8 := by
    rw [hA0_4, ha80eq]; exact ramWindow_of_canRead8 e.canRead hCR hVal80_fit hVal80_read
  have hVal80_align : (s4.reg 10#5 + (80#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hA0_4, ha80eq]; dsimp only [addr]; rw [BitVec.toNat_ofNat,
      show (a.validator + 80) % 2 ^ 64 = a.validator + 80 from Nat.mod_eq_of_lt (by unfold Fits at hVal80_fit; omega)]
    have hva := hEnt.2.1; omega
  have hVal80_span : canReadSpan e.canRead (s4.reg 10#5 + (80#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hA0_4, ha80eq]; exact canReadSpan_of hVal80_read
  have hVal80_nonStk : ∀ j < 8, ¬stack e (addr (a.validator + 80 + j)) := fun j hj hst =>
    (hadmBase.stackApart _ hst).2.1 (Or.inl (by
      unfold Within; dsimp only [addr]; rw [BitVec.toNat_ofNat,
        show (a.validator + 80 + j) % 2 ^ 64 = a.validator + 80 + j from Nat.mod_eq_of_lt (by unfold Fits at hVal80_fit; omega)]; omega))
  obtain ⟨m5, hs4, hB5, hA5⟩ :=
    step_load64_gen m4 s4 e.base 76 (tailOff + 8) (by omega) (by omega) 0x05053383#32 inst_ld_80_t2 80#12 10#5 7#5
      (dec_ld_80_t2 m4 hB4) hw32_4 hnrvc_4 rfl rfl
      hB4 hA4' hPlaced76 hBase2 hImgRead76 hPc4 hVal80_win hVal80_align hVal80_span
  obtain ⟨s5, h_our4⟩ : ∃ s5, s5 = cpuStep s4 inst_ld_80_t2 := ⟨_, rfl⟩
  have hA5' : StateAgrees e.canRead m5 s5 := by rwa [← h_our4] at hA5
  have hs5_def : s5 = cpuPut (cpuAdvance s4 4) 7#5 (read64Mem s4.mem (s4.reg 10#5 + (80#12 : BitVec 12).signExtend 64)) := by
    rw [h_our4]; rfl
  have hPc5 : s5.pc = e.base + BitVec.ofNat 64 (tailOff + 12) := by
    rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hPc4, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSp5 : s5.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp4
  have hA1_5 : s5.reg 11#5 = addr a.balance := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_4
  have hT0_5 : s5.reg 5#5 = if credFlag m a then 1#64 else 0#64 := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hT0_4
  have hT1_5 : s5.reg 6#5 = BitVec.ofNat 64 (maxEffVal m a) := by rw [hs5_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hT1_4
  have hT2_5 : s5.reg 7#5 = BitVec.ofNat 64 (u64At m (a.validator + 80)) := by
    rw [hs5_def, cpuPut_reg]; simp only [show (7#5 = 0) = False from by decide, ↓reduceIte, hA0_4, ha80eq, hMem4_eq]
    rw [SailData.Mem.read64Mem_eq_ofNat_u64At sT.mem _ hVal80_fit]
    exact congrArg (BitVec.ofNat 64) (u64At_eq_of_mem_agree (fun j hj => hNonStkT _ (hVal80_nonStk j hj)))
  have hMem5_eq : s5.mem = sT.mem := by rw [hs5_def, cpuPut_mem, cpuAdvance_mem, hMem4_eq]
  -- Step 5: tail +12 beq t2, t1, +6 (inst_beq = 0x00638363)
  have hPc5_2 : s5.pc.toNat % 2 = 0 := by
    have hnw := hPlaced76.noWrap; rw [hPc5, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (tailOff + 12) % 2 ^ 64 = tailOff + 12 from Nat.mod_eq_of_lt (by omega),
      show (e.base.toNat + (tailOff + 12)) % 2 ^ 64 = e.base.toNat + (tailOff + 12) from Nat.mod_eq_of_lt (by omega)]; omega
  have hw32_5 : readValue s5.mem s5.pc 4 = 0x00638363#32 := by
    rw [hPc5, read32_tail s5 e.base 76 tailOff 12 (by omega) (by decide) (fun i hi => hMem5_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hnrvc_5 : isRVC (readValue s5.mem s5.pc 2) = false := by
    rw [hPc5, read16_tail s5 e.base 76 tailOff 12 (by omega) (by decide) (fun i hi => hMem5_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hexec5 : (executeSupported inst_beq).run (setNextPC m5 (cpuAdvance s5 4).pc) =
      .ok (.Retire_Success ())
        (if decide (s5.reg 7#5 = s5.reg 6#5) then setNextPC (setNextPC m5 (cpuAdvance s5 4).pc) (s5.pc + (6#13 : BitVec 13).signExtend 64)
         else setNextPC m5 (cpuAdvance s5 4).pc) := by
    have h := run_BTYPE_BEQ (setNextPC m5 (cpuAdvance s5 4).pc) s5 (hA5'.regs.next _)
      (hB5.of_system (SystemRegistersAgree.setNextPC m5 _)) 7#5 6#5 6#13 (by decide) hPc5_2
    simpa [inst_beq] using h
  obtain ⟨m6, hs5, hB6, hA6⟩ :=
    step_btype_gen m5 s5 e.base 76 (tailOff + 12) (by omega) (by omega) 0x00638363#32 inst_beq
      (decide (s5.reg 7#5 = s5.reg 6#5)) (s5.pc + (6#13 : BitVec 13).signExtend 64)
      (dec_beq m5 hB5) hw32_5 hnrvc_5 hexec5 (by simp [cpuStep])
      hB5 hA5' hPlaced76 hBase2 hImgRead76 hPc5
  obtain ⟨s6, h_our5⟩ : ∃ s6, s6 = cpuStep s5 inst_beq := ⟨_, rfl⟩
  have hA6' : StateAgrees e.canRead m6 s6 := by rwa [← h_our5] at hA6
  have hs6_def : s6 = { s5 with pc := if s5.reg 7#5 = s5.reg 6#5 then s5.pc + (6#13 : BitVec 13).signExtend 64 else (cpuAdvance s5 4).pc } := by
    rw [h_our5]; rfl
  have hEffIff : s5.reg 7#5 = s5.reg 6#5 ↔ u64At m (a.validator + 80) = maxEffVal m a := by
    rw [hT2_5, hT1_5]; constructor
    · intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt m (a.validator + 80)),
        Nat.mod_eq_of_lt (maxEffVal_lt m a)] at ht; exact ht
    · intro h; rw [h]
  -- Join after BEQ at tail +18
  obtain ⟨m7, s7, evsBeq, hWalkBeq, hB7, hA7', hLenBeq, hStkBeq, hPc7, hSp7, hA1_7, hT0_7, hT1_7, hMem7_eq, hPres7, hReadsBeq, hWritesBeq, hCallsBeq⟩ :
      ∃ (m7 : SailMachine) (s7 : CPU) (evsBeq : List Event),
        (∀ d mEnd sEnd evsRest,
          SailDWalk e.canRead d m7 s7 mEnd sEnd evsRest →
          SailDWalk e.canRead d m6 s6 mEnd sEnd (evsBeq ++ evsRest)) ∧
        ScalarBoard m7 ∧ StateAgrees e.canRead m7 s7 ∧
        evsBeq.length = (if u64At m (a.validator + 80) = maxEffVal m a then 0 else 1) ∧
        (∀ ev ∈ evsBeq, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
        s7.pc = e.base + BitVec.ofNat 64 (tailOff + 18) ∧
        s7.reg 2#5 = e.cpu.reg 2#5 - 64#64 ∧
        s7.reg 11#5 = addr a.balance ∧
        s7.reg 5#5 = (if credFlag m a && decide (u64At m (a.validator + 80) = maxEffVal m a) then 1#64 else 0#64) ∧
        s7.reg 6#5 = BitVec.ofNat 64 (maxEffVal m a) ∧
        s7.mem = sT.mem ∧
        (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s7.reg (BitVec.ofNat 5 r) = sT.reg (BitVec.ofNat 5 r)) ∧
        dataBytes e false evsBeq = [] ∧
        dataBytes e true evsBeq = [] ∧
        calls e evsBeq = [] := by
    by_cases hEff : u64At m (a.validator + 80) = maxEffVal m a
    · have hPc6 : s6.pc = e.base + BitVec.ofNat 64 (tailOff + 18) := by
        rw [hs6_def]; dsimp only; have h76 : s5.reg 7#5 = s5.reg 6#5 := hEffIff.mpr hEff
        simp [h76, hPc5, show (6#13 : BitVec 13).signExtend 64 = 6#64 from by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hPres6 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s6.reg (BitVec.ofNat 5 r) = sT.reg (BitVec.ofNat 5 r) := by
        intro r hr h2
        obtain ⟨hn0, _, hn5, hn6, hn7, hn10, hn11, _, _⟩ := lp64d_preserved_ne r hr h2
        rw [hs6_def, cpu_with_pc_reg, hs5_def, cpuPut_reg_ne _ hn0 hn7, cpuAdvance_reg,
          hs4_def, cpuPut_reg_ne _ hn0 hn6, cpuAdvance_reg,
          hs3_def, cpuPut_reg_ne _ hn0 hn5, cpuAdvance_reg,
          hs2_def, cpuPut_reg_ne _ hn0 hn11, cpuAdvance_reg,
          hs1_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg]
      refine ⟨m6, s6, [], fun _ _ _ _ h => h, hB6, hA6', by simp [hEff], by simp, hPc6,
        by rw [hs6_def, cpu_with_pc_reg]; exact hSp5, by rw [hs6_def, cpu_with_pc_reg]; exact hA1_5,
        by rw [hs6_def, cpu_with_pc_reg, hT0_5, hEff]; simp,
        by rw [hs6_def, cpu_with_pc_reg]; exact hT1_5,
        by rw [hs6_def, cpu_with_pc_mem]; exact hMem5_eq,
        hPres6, rfl, rfl, rfl⟩
    · have hPc6 : s6.pc = e.base + BitVec.ofNat 64 (tailOff + 16) := by
        rw [hs6_def]; dsimp only; have hne : s5.reg 7#5 ≠ s5.reg 6#5 := mt hEffIff.mp hEff
        simp [hne, cpuAdvance_pc, hPc5, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hSp6 : s6.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs6_def, cpu_with_pc_reg]; exact hSp5
      have hA1_6 : s6.reg 11#5 = addr a.balance := by rw [hs6_def, cpu_with_pc_reg]; exact hA1_5
      have hT1_6 : s6.reg 6#5 = BitVec.ofNat 64 (maxEffVal m a) := by rw [hs6_def, cpu_with_pc_reg]; exact hT1_5
      have hMem6_eq : s6.mem = sT.mem := by rw [hs6_def, cpu_with_pc_mem]; exact hMem5_eq
      -- Step +16: c.li t0, 0 (inst_li_t0_0 = 0x4281)
      have hw16_6 : readValue s6.mem s6.pc 2 = 0x4281#16 := by
        rw [hPc6, read16_tail s6 e.base 76 tailOff 16 (by omega) (by decide) (fun i hi => hMem6_eq ▸ hMemTail i hi)]
        simp [tailByte, linkedByte0]; try decide
      have hexec6 : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 5#5, .ADDI)))).run
          (setNextPC m6 (cpuAdvance s6 2).pc) =
          .ok (.Retire_Success ()) (writeGpr (setNextPC m6 (cpuAdvance s6 2).pc) 5#5 0#64) := by
        have h := exec_ITYPE (setNextPC m6 (cpuAdvance s6 2).pc) s6 (hA6'.regs.next _) 0#12 0#5 5#5 .ADDI
        dsimp only at h; simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, show CPU.reg s6 0#5 = 0#64 from by simp [CPU.reg]] using h
      obtain ⟨m7, hs6, hB7, hA7⟩ :=
        step_c_gpr_expanded m6 s6 e.base 76 (tailOff + 16) (by omega) (by omega) 0x4281#16 inst_li_t0_0
          (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 5#5, .ADDI)))
          5#5 0#64 (dec_li_t0_0 m6 hB6) hw16_6 (by decide) rfl hexec6 rfl
          hB6 hA6' hPlaced76 hBase2 (by rw [hPc6]; exact hSpan2_tail 16 (by decide))
          (by rw [hPc6]; exact hWin4_tail 16 (by decide)) (by rw [hPc6]; exact hSpan4_tail 16 (by decide)) hPc6
      obtain ⟨s7, h_our6⟩ : ∃ s7, s7 = cpuStep s6 inst_li_t0_0 := ⟨_, rfl⟩
      have hA7' : StateAgrees e.canRead m7 s7 := by rwa [← h_our6] at hA7
      have hs7_def : s7 = cpuPut (cpuAdvance s6 2) 5#5 0#64 := by rw [h_our6]; rfl
      have hPc7 : s7.pc = e.base + BitVec.ofNat 64 (tailOff + 18) := by
        rw [hs7_def, cpuPut_pc, cpuAdvance_pc, hPc6, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hSp7 : s7.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp6
      have hA1_7 : s7.reg 11#5 = addr a.balance := by rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_6
      have hT0_7 : s7.reg 5#5 = (if credFlag m a && decide (u64At m (a.validator + 80) = maxEffVal m a) then 1#64 else 0#64) := by
        rw [hs7_def, cpuPut_reg]; simp [hEff]
      have hT1_7 : s7.reg 6#5 = BitVec.ofNat 64 (maxEffVal m a) := by rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hT1_6
      have hMem7_eq : s7.mem = sT.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem, hMem6_eq]
      have hPres7 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s7.reg (BitVec.ofNat 5 r) = sT.reg (BitVec.ofNat 5 r) := by
        intro r hr h2
        obtain ⟨hn0, _, hn5, hn6, hn7, hn10, hn11, _, _⟩ := lp64d_preserved_ne r hr h2
        rw [hs7_def, cpuPut_reg_ne _ hn0 hn5, cpuAdvance_reg,
          hs6_def, cpu_with_pc_reg, hs5_def, cpuPut_reg_ne _ hn0 hn7, cpuAdvance_reg,
          hs4_def, cpuPut_reg_ne _ hn0 hn6, cpuAdvance_reg,
          hs3_def, cpuPut_reg_ne _ hn0 hn5, cpuAdvance_reg,
          hs2_def, cpuPut_reg_ne _ hn0 hn11, cpuAdvance_reg,
          hs1_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg]
      refine ⟨m7, s7, [mkEvent s6 inst_li_t0_0],
        fun d mEnd sEnd evsRest hW => SailDWalk.step (by decide) (by decide) hs6 h_our6 hA7' hW,
        hB7, hA7', by simp [hEff],
        by intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev; subst hev; simpa [mkEvent, hSp6] using hSp64_sub128,
        hPc7, hSp7, hA1_7, hT0_7, hT1_7, hMem7_eq, hPres7, rfl, rfl, rfl⟩
  -- Step 6 (at tail +18): ld t2, 0(a1) (inst_ld_0_t2 = 0x0005b383)
  have hw32_7 : readValue s7.mem s7.pc 4 = 0x0005b383#32 := by
    rw [hPc7, read32_tail s7 e.base 76 tailOff 18 (by omega) (by decide) (fun i hi => hMem7_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hnrvc_7 : isRVC (readValue s7.mem s7.pc 2) = false := by
    rw [hPc7, read16_tail s7 e.base 76 tailOff 18 (by omega) (by decide) (fun i hi => hMem7_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have haBalEq : addr a.balance + (0#12 : BitVec 12).signExtend 64 = addr a.balance := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hBal_fit : Fits a.balance 8 := hEnt.2.2.2.2.1
  have hBal_read : ∀ j < 8, e.canRead (addr a.balance + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hadmBase.readPerm _ (Or.inr (SailData.Mem.addr_within_sub hBal_fit (off := 0) (by omega) hj))
  have hBal_win : RAMWindow (s7.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hA1_7, haBalEq]; exact ramWindow_of_canRead8 e.canRead hCR hBal_fit hBal_read
  have hBal_align : (s7.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hA1_7, haBalEq]; dsimp only [addr]; rw [BitVec.toNat_ofNat,
      show a.balance % 2 ^ 64 = a.balance from Nat.mod_eq_of_lt (by unfold Fits at hBal_fit; omega)]
    exact hEnt.2.2.2.1
  have hBal_span : canReadSpan e.canRead (s7.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hA1_7, haBalEq]; exact canReadSpan_of hBal_read
  have hBal_nonStk : ∀ j < 8, ¬stack e (addr (a.balance + j)) := fun j hj hst =>
    (hadmBase.stackApart _ hst).2.1 (Or.inr (by
      unfold Within; dsimp only [addr]; rw [BitVec.toNat_ofNat,
        show (a.balance + j) % 2 ^ 64 = a.balance + j from Nat.mod_eq_of_lt (by unfold Fits at hBal_fit; omega)]; omega))
  obtain ⟨m8, hs7, hB8, hA8⟩ :=
    step_load64_gen m7 s7 e.base 76 (tailOff + 18) (by omega) (by omega) 0x0005b383#32 inst_ld_0_t2 0#12 11#5 7#5
      (dec_ld_0_t2 m7 hB7) hw32_7 hnrvc_7 rfl rfl
      hB7 hA7' hPlaced76 hBase2 hImgRead76 hPc7 hBal_win hBal_align hBal_span
  obtain ⟨s8, h_our7⟩ : ∃ s8, s8 = cpuStep s7 inst_ld_0_t2 := ⟨_, rfl⟩
  have hA8' : StateAgrees e.canRead m8 s8 := by rwa [← h_our7] at hA8
  have hs8_def : s8 = cpuPut (cpuAdvance s7 4) 7#5 (read64Mem s7.mem (s7.reg 11#5 + (0#12 : BitVec 12).signExtend 64)) := by
    rw [h_our7]; rfl
  have hPc8 : s8.pc = e.base + BitVec.ofNat 64 (tailOff + 22) := by
    rw [hs8_def, cpuPut_pc, cpuAdvance_pc, hPc7, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSp8 : s8.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp7
  have hT0_8 : s8.reg 5#5 = (if credFlag m a && decide (u64At m (a.validator + 80) = maxEffVal m a) then 1#64 else 0#64) := by
    rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hT0_7
  have hT1_8 : s8.reg 6#5 = BitVec.ofNat 64 (maxEffVal m a) := by
    rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hT1_7
  have hT2_8 : s8.reg 7#5 = BitVec.ofNat 64 (u64At m a.balance) := by
    rw [hs8_def, cpuPut_reg]; simp only [show (7#5 = 0) = False from by decide, ↓reduceIte, hA1_7, haBalEq, hMem7_eq]
    rw [SailData.Mem.read64Mem_eq_ofNat_u64At sT.mem _ hBal_fit]
    exact congrArg (BitVec.ofNat 64) (u64At_eq_of_mem_agree (fun j hj => hNonStkT _ (hBal_nonStk j hj)))
  have hMem8_eq : s8.mem = sT.mem := by rw [hs8_def, cpuPut_mem, cpuAdvance_mem, hMem7_eq]
  -- Step 7 (at tail +22): bltu t1, t2, +6 (inst_bltu = 0x00736363)
  have hPc8_2 : s8.pc.toNat % 2 = 0 := by
    have hnw := hPlaced76.noWrap; rw [hPc8, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (tailOff + 22) % 2 ^ 64 = tailOff + 22 from Nat.mod_eq_of_lt (by omega),
      show (e.base.toNat + (tailOff + 22)) % 2 ^ 64 = e.base.toNat + (tailOff + 22) from Nat.mod_eq_of_lt (by omega)]; omega
  have hw32_8 : readValue s8.mem s8.pc 4 = 0x00736363#32 := by
    rw [hPc8, read32_tail s8 e.base 76 tailOff 22 (by omega) (by decide) (fun i hi => hMem8_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hnrvc_8 : isRVC (readValue s8.mem s8.pc 2) = false := by
    rw [hPc8, read16_tail s8 e.base 76 tailOff 22 (by omega) (by decide) (fun i hi => hMem8_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hTarget8Mod : Sail.BitVec.access (s8.pc + (6#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    have hBaseMax : e.base.toNat + 76 ≤ 0x100000000 := hPlaced76.2
    have hPc8_nat : s8.pc.toNat = e.base.toNat + (tailOff + 22) := by
      rw [hPc8, BitVec.toNat_add, BitVec.toNat_ofNat,
        show (tailOff + 22) % 2 ^ 64 = tailOff + 22 from Nat.mod_eq_of_lt (by omega),
        show (e.base.toNat + (tailOff + 22)) % 2 ^ 64 = e.base.toNat + (tailOff + 22) from Nat.mod_eq_of_lt (by omega)]
    have hlt64 : e.base.toNat + (tailOff + 22) + 6 < 2 ^ 64 := by omega
    apply access0_of_mod2_local
    rw [BitVec.toNat_add, hPc8_nat, show ((6#13 : BitVec 13).signExtend 64).toNat = 6 from by decide,
      Nat.mod_eq_of_lt hlt64]
    omega
  have hexec8 : (executeSupported inst_bltu).run (setNextPC m8 (cpuAdvance s8 4).pc) =
      .ok (.Retire_Success ())
        (if decide ((s8.reg 6#5).toNat < (s8.reg 7#5).toNat) then setNextPC (setNextPC m8 (cpuAdvance s8 4).pc) (s8.pc + (6#13 : BitVec 13).signExtend 64)
         else setNextPC m8 (cpuAdvance s8 4).pc) := by
    have h := exec_BLTU (setNextPC m8 (cpuAdvance s8 4).pc) s8 (hA8'.regs.next _)
      (hB8.of_system (SystemRegistersAgree.setNextPC m8 _)).bare 6#13 7#5 6#5 (by simpa [cpuAdvance] using hTarget8Mod)
    simpa [inst_bltu, cpuAdvance] using h
  obtain ⟨m9, hs8, hB9, hA9⟩ :=
    step_btype_gen m8 s8 e.base 76 (tailOff + 22) (by omega) (by omega) 0x00736363#32 inst_bltu
      (decide ((s8.reg 6#5).toNat < (s8.reg 7#5).toNat)) (s8.pc + (6#13 : BitVec 13).signExtend 64)
      (dec_bltu m8 hB8) hw32_8 hnrvc_8 hexec8 (by simp [cpuStep])
      hB8 hA8' hPlaced76 hBase2 hImgRead76 hPc8
  obtain ⟨s9, h_our8⟩ : ∃ s9, s9 = cpuStep s8 inst_bltu := ⟨_, rfl⟩
  have hA9' : StateAgrees e.canRead m9 s9 := by rwa [← h_our8] at hA9
  have hs9_def : s9 = { s8 with pc := if (s8.reg 6#5).toNat < (s8.reg 7#5).toNat then s8.pc + (6#13 : BitVec 13).signExtend 64 else (cpuAdvance s8 4).pc } := by
    rw [h_our8]; rfl
  have hBalIff : (s8.reg 6#5).toNat < (s8.reg 7#5).toNat ↔ maxEffVal m a < u64At m a.balance := by
    rw [hT1_8, hT2_8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (maxEffVal_lt m a), Nat.mod_eq_of_lt (u64At_lt m a.balance)]
  -- Join after BLTU at tail +28
  obtain ⟨m10, s10, evsBltu, hWalkBltu, hB10, hA10', hLenBltu, hStkBltu, hPc10, hSp10, hT0_10, hMem10_eq, hPres10, hReadsBltu, hWritesBltu, hCallsBltu⟩ :
      ∃ (m10 : SailMachine) (s10 : CPU) (evsBltu : List Event),
        (∀ d mEnd sEnd evsRest,
          SailDWalk e.canRead d m10 s10 mEnd sEnd evsRest →
          SailDWalk e.canRead d m9 s9 mEnd sEnd (evsBltu ++ evsRest)) ∧
        ScalarBoard m10 ∧ StateAgrees e.canRead m10 s10 ∧
        evsBltu.length = (if maxEffVal m a < u64At m a.balance then 0 else 1) ∧
        (∀ ev ∈ evsBltu, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
        s10.pc = e.base + BitVec.ofNat 64 (tailOff + 28) ∧
        s10.reg 2#5 = e.cpu.reg 2#5 - 64#64 ∧
        s10.reg 5#5 = (if isPartiallyWithdrawableBool m a then 1#64 else 0#64) ∧
        s10.mem = sT.mem ∧
        (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        dataBytes e false evsBltu = [] ∧
        dataBytes e true evsBltu = [] ∧
        calls e evsBltu = [] := by
    have hPres8 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr h2
      obtain ⟨hn0, _, _, _, hn7, _, _, _, _⟩ := lp64d_preserved_ne r hr h2
      rw [hs8_def, cpuPut_reg_ne _ hn0 hn7, cpuAdvance_reg, hPres7 r hr h2]
      exact hPresT r hr h2
    by_cases hBal : maxEffVal m a < u64At m a.balance
    · have hPc9 : s9.pc = e.base + BitVec.ofNat 64 (tailOff + 28) := by
        rw [hs9_def]; dsimp only; have hlt : (s8.reg 6#5).toNat < (s8.reg 7#5).toNat := hBalIff.mpr hBal
        simp [hlt, hPc8, show (6#13 : BitVec 13).signExtend 64 = 6#64 from by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine ⟨m9, s9, [], fun _ _ _ _ h => h, hB9, hA9', by simp [hBal], by simp, hPc9,
        by rw [hs9_def, cpu_with_pc_reg]; exact hSp8,
        by rw [hs9_def, cpu_with_pc_reg, hT0_8, IsPartiallyWithdrawableValidator.isPartiallyWithdrawableBool_eq]; simp [hBal],
        by rw [hs9_def, cpu_with_pc_mem]; exact hMem8_eq,
        fun r hr h2 => by rw [hs9_def, cpu_with_pc_reg]; exact hPres8 r hr h2,
        rfl, rfl, rfl⟩
    · have hPc9 : s9.pc = e.base + BitVec.ofNat 64 (tailOff + 26) := by
        rw [hs9_def]; dsimp only; have hge : ¬((s8.reg 6#5).toNat < (s8.reg 7#5).toNat) := mt hBalIff.mp hBal
        simp [hge, cpuAdvance_pc, hPc8, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hSp9 : s9.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs9_def, cpu_with_pc_reg]; exact hSp8
      have hMem9_eq : s9.mem = sT.mem := by rw [hs9_def, cpu_with_pc_mem]; exact hMem8_eq
      -- Step +26: c.li t0, 0 (inst_li_t0_0 = 0x4281)
      have hw16_9 : readValue s9.mem s9.pc 2 = 0x4281#16 := by
        rw [hPc9, read16_tail s9 e.base 76 tailOff 26 (by omega) (by decide) (fun i hi => hMem9_eq ▸ hMemTail i hi)]
        simp [tailByte, linkedByte0]; try decide
      have hexec9 : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 5#5, .ADDI)))).run
          (setNextPC m9 (cpuAdvance s9 2).pc) =
          .ok (.Retire_Success ()) (writeGpr (setNextPC m9 (cpuAdvance s9 2).pc) 5#5 0#64) := by
        have h := exec_ITYPE (setNextPC m9 (cpuAdvance s9 2).pc) s9 (hA9'.regs.next _) 0#12 0#5 5#5 .ADDI
        dsimp only at h; simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, show CPU.reg s9 0#5 = 0#64 from by simp [CPU.reg]] using h
      obtain ⟨m10, hs9, hB10, hA10⟩ :=
        step_c_gpr_expanded m9 s9 e.base 76 (tailOff + 26) (by omega) (by omega) 0x4281#16 inst_li_t0_0
          (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 5#5, .ADDI)))
          5#5 0#64 (dec_li_t0_0 m9 hB9) hw16_9 (by decide) rfl hexec9 rfl
          hB9 hA9' hPlaced76 hBase2 (by rw [hPc9]; exact hSpan2_tail 26 (by decide))
          (by rw [hPc9]; exact hWin4_tail 26 (by decide)) (by rw [hPc9]; exact hSpan4_tail 26 (by decide)) hPc9
      obtain ⟨s10, h_our9⟩ : ∃ s10, s10 = cpuStep s9 inst_li_t0_0 := ⟨_, rfl⟩
      have hA10' : StateAgrees e.canRead m10 s10 := by rwa [← h_our9] at hA10
      have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 5#5 0#64 := by rw [h_our9]; rfl
      have hPc10 : s10.pc = e.base + BitVec.ofNat 64 (tailOff + 28) := by
        rw [hs10_def, cpuPut_pc, cpuAdvance_pc, hPc9, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hSp10 : s10.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp9
      have hT0_10 : s10.reg 5#5 = if isPartiallyWithdrawableBool m a then 1#64 else 0#64 := by
        rw [hs10_def, cpuPut_reg, IsPartiallyWithdrawableValidator.isPartiallyWithdrawableBool_eq]; simp [hBal]
      have hMem10_eq : s10.mem = sT.mem := by rw [hs10_def, cpuPut_mem, cpuAdvance_mem, hMem9_eq]
      have hPres10 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr h2; obtain ⟨hn0, _, hn5, _, _, _, _, _, _⟩ := lp64d_preserved_ne r hr h2
        rw [hs10_def, cpuPut_reg_ne _ hn0 hn5, cpuAdvance_reg, hs9_def, cpu_with_pc_reg]
        exact hPres8 r hr h2
      refine ⟨m10, s10, [mkEvent s9 inst_li_t0_0],
        fun d mEnd sEnd evsRest hW => SailDWalk.step (by decide) (by decide) hs9 h_our9 hA10' hW,
        hB10, hA10', by simp [hBal],
        by intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev; subst hev; simpa [mkEvent, hSp9] using hSp64_sub128,
        hPc10, hSp10, hT0_10, hMem10_eq, hPres10, rfl, rfl, rfl⟩
  -- Step 8 (at tail +28): c.ldsp a2, 16(sp) (inst_ldsp_16_a2 = 0x6642)
  have hw16_10 : readValue s10.mem s10.pc 2 = 0x6642#16 := by
    rw [hPc10, read16_tail s10 e.base 76 tailOff 28 (by omega) (by decide) (fun i hi => hMem10_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hcpu10 : cpuStep s10 inst_ldsp_16_a2 = cpuPut (cpuAdvance s10 2) 12#5 (read64Mem s10.mem (s10.reg 2#5 + (16#12 : BitVec 12).signExtend 64)) := by
    simp [cpuStep, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl]
  obtain ⟨m11, hs10, hB11, hA11⟩ :=
    step_c_ldsp_gen m10 s10 e.base 76 (tailOff + 28) (by omega) (by omega) 0x6642#16 inst_ldsp_16_a2 12#5 16#12
      (dec_ldsp_16_a2 m10 hB10) hw16_10 (by decide) rfl hcpu10
      hB10 hA10' hPlaced76 hBase2 (by rw [hPc10]; exact hSpan2_tail 28 (by decide))
      (by rw [hPc10]; exact hWin4_tail 28 (by decide)) (by rw [hPc10]; exact hSpan4_tail 28 (by decide))
      hPc10 (by rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hSp10]; exact hSpSlotWin 16 (by omega) (by decide))
      (by rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hSp10]; exact hSpSlotAlign 16 (by omega) (by decide))
      (by rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hSp10]; exact hSpSlotSpan 16 (by omega))
  obtain ⟨s11, h_our10⟩ : ∃ s11, s11 = cpuStep s10 inst_ldsp_16_a2 := ⟨_, rfl⟩
  have hA11' : StateAgrees e.canRead m11 s11 := by rwa [← h_our10] at hA11
  have hs11_def : s11 = cpuPut (cpuAdvance s10 2) 12#5 (read64Mem s10.mem (s10.reg 2#5 + 16#64)) := by rw [h_our10]; rfl
  have hPc11 : s11.pc = e.base + BitVec.ofNat 64 (tailOff + 30) := by
    rw [hs11_def, cpuPut_pc, cpuAdvance_pc, hPc10, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSp11 : s11.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp10
  have hT0_11 : s11.reg 5#5 = if isPartiallyWithdrawableBool m a then 1#64 else 0#64 := by
    rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hT0_10
  have hA2_11 : s11.reg 12#5 = addr a.out := by
    rw [hs11_def, cpuPut_reg]; simp only [show (12#5 = 0) = False from by decide, ↓reduceIte, hSp10, hMem10_eq]
    exact read64Mem_of_bytes (fun j hj => hMemT_out j hj)
  have hMem11_eq : s11.mem = sT.mem := by rw [hs11_def, cpuPut_mem, cpuAdvance_mem, hMem10_eq]
  -- Step 9 (at tail +30): sd t0, 0(a2) (inst_sd_t0_a2 = 0x00563023)
  have hw32_11 : readValue s11.mem s11.pc 4 = 0x00563023#32 := by
    rw [hPc11, read32_tail s11 e.base 76 tailOff 30 (by omega) (by decide) (fun i hi => hMem11_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hnrvc_11 : isRVC (readValue s11.mem s11.pc 2) = false := by
    rw [hPc11, read16_tail s11 e.base 76 tailOff 30 (by omega) (by decide) (fun i hi => hMem11_eq ▸ hMemTail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hOutFit : Fits a.out 8 := hEnt.2.2.2.2.2.2.1
  have hOutWin11 : RAMWindow (s11.reg 12#5) 8 := by
    rw [hA2_11]
    exact ramWindow_of_canRead8 e.canRead hCR hOutFit (fun j hj =>
      (hadmBase.writePerm _ (SailData.Mem.addr_within_sub hOutFit (off := 0) (by omega) hj)).1)
  have hOutAlign11 : (s11.reg 12#5).toNat % 8 = 0 := by
    rw [hA2_11]; dsimp only [addr]; rw [BitVec.toNat_ofNat,
      show a.out % 2 ^ 64 = a.out from Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)]
    exact hEnt.2.2.2.2.2.1
  obtain ⟨m12, hs11, hB12, hA12⟩ :=
    step_store64_gen m11 s11 e.base 76 (tailOff + 30) (by omega) (by omega) 0x00563023#32 inst_sd_t0_a2 5#5 12#5
      (dec_sd_t0_a2 m11 hB11) hw32_11 hnrvc_11 rfl rfl
      hB11 hA11' hPlaced76 hBase2 hImgRead76 hPc11 hOutWin11 hOutAlign11
  obtain ⟨s12, h_our11⟩ : ∃ s12, s12 = cpuStep s11 inst_sd_t0_a2 := ⟨_, rfl⟩
  have hA12' : StateAgrees e.canRead m12 s12 := by rwa [← h_our11] at hA12
  have hs12_def : s12 = { cpuAdvance s11 4 with mem := store64Mem s11.mem (s11.reg 12#5) (s11.reg 5#5) } := by
    rw [h_our11]; rfl
  have hPc12 : s12.pc = e.base + BitVec.ofNat 64 (tailOff + 34) := by
    rw [hs12_def, cpuAdvance_pc, hPc11, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSp12 : s12.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs12_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp11
  have hOut12 : HoldsU64 s12.mem a.out (if isPartiallyWithdrawableBool m a then 1 else 0) := by
    refine ⟨by split <;> decide, ?_⟩
    rw [hs12_def]; dsimp only; rw [hA2_11, hT0_11]
    by_cases hp : isPartiallyWithdrawableBool m a = true
    · simp only [hp, ↓reduceIte]; simpa using SailData.Mem.u64At_store64Mem s11.mem a.out 1#64 hOutFit
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]; simpa using SailData.Mem.u64At_store64Mem s11.mem a.out 0#64 hOutFit
  have hMem12_outside : ∀ p, ¬Within a.out 8 p → s12.mem p = sT.mem p := fun p hnw => by
    rw [hs12_def]; dsimp only; rw [hA2_11, store64Mem_outside _ _ _ hOutFit p hnw, hMem11_eq]
  have hMem12_tail : ∀ i < 42, s12.mem (e.base + BitVec.ofNat 64 (tailOff + i)) = tailByte i := fun i hi => by
    rw [hMem12_outside _ (hTailNoOut i hi)]; exact hMemTail i hi
  -- Step 10 (at tail +34): c.li a0, 0 (inst_li_a0_0 = 0x4501)
  have hw16_12 : readValue s12.mem s12.pc 2 = 0x4501#16 := by
    rw [hPc12, read16_tail s12 e.base 76 tailOff 34 (by omega) (by decide) hMem12_tail]
    simp [tailByte, linkedByte0]; try decide
  have hexec12 : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))).run
      (setNextPC m12 (cpuAdvance s12 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m12 (cpuAdvance s12 2).pc) 10#5 0#64) := by
    have h := exec_ITYPE (setNextPC m12 (cpuAdvance s12 2).pc) s12 (hA12'.regs.next _) 0#12 0#5 10#5 .ADDI
    dsimp only at h; simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, show CPU.reg s12 0#5 = 0#64 from by simp [CPU.reg]] using h
  obtain ⟨m13, hs12, hB13, hA13⟩ :=
    step_c_gpr_expanded m12 s12 e.base 76 (tailOff + 34) (by omega) (by omega) 0x4501#16 inst_li_a0_0
      (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
      10#5 0#64 (dec_li_a0_0 m12 hB12) hw16_12 (by decide) rfl hexec12 rfl
      hB12 hA12' hPlaced76 hBase2 (by rw [hPc12]; exact hSpan2_tail 34 (by decide))
      (by rw [hPc12]; exact hWin4_tail 34 (by decide)) (by rw [hPc12]; exact hSpan4_tail 34 (by decide)) hPc12
  obtain ⟨s13, h_our12⟩ : ∃ s13, s13 = cpuStep s12 inst_li_a0_0 := ⟨_, rfl⟩
  have hA13' : StateAgrees e.canRead m13 s13 := by rwa [← h_our12] at hA13
  have hs13_def : s13 = cpuPut (cpuAdvance s12 2) 10#5 0#64 := by rw [h_our12]; exact cpuStep_li_a0_0 s12
  have hPc13 : s13.pc = e.base + BitVec.ofNat 64 (tailOff + 36) := by
    rw [hs13_def, cpuPut_pc, cpuAdvance_pc, hPc12, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSp13 : s13.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs13_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp12
  have hA0_13 : s13.reg 10#5 = 0#64 := by rw [hs13_def, cpuPut_reg]; rfl
  have hMem13_eq : s13.mem = s12.mem := by rw [hs13_def, cpuPut_mem, cpuAdvance_mem]
  -- Step 11 (at tail +36): c.ldsp ra, 48(sp) (inst_ldsp_48_ra = 0x70c2)
  have hw16_13 : readValue s13.mem s13.pc 2 = 0x70c2#16 := by
    rw [hPc13, read16_tail s13 e.base 76 tailOff 36 (by omega) (by decide) (fun i hi => hMem13_eq ▸ hMem12_tail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hcpu13 : cpuStep s13 inst_ldsp_48_ra = cpuPut (cpuAdvance s13 2) 1#5 (read64Mem s13.mem (s13.reg 2#5 + (48#12 : BitVec 12).signExtend 64)) := by
    simp [cpuStep, show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl]
  obtain ⟨m14, hs13, hB14, hA14⟩ :=
    step_c_ldsp_gen m13 s13 e.base 76 (tailOff + 36) (by omega) (by omega) 0x70c2#16 inst_ldsp_48_ra 1#5 48#12
      (dec_ldsp_48_ra m13 hB13) hw16_13 (by decide) rfl hcpu13
      hB13 hA13' hPlaced76 hBase2 (by rw [hPc13]; exact hSpan2_tail 36 (by decide))
      (by rw [hPc13]; exact hWin4_tail 36 (by decide)) (by rw [hPc13]; exact hSpan4_tail 36 (by decide))
      hPc13 (by rw [show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl, hSp13]; exact hSpSlotWin 48 (by omega) (by decide))
      (by rw [show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl, hSp13]; exact hSpSlotAlign 48 (by omega) (by decide))
      (by rw [show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl, hSp13]; exact hSpSlotSpan 48 (by omega))
  obtain ⟨s14, h_our13⟩ : ∃ s14, s14 = cpuStep s13 inst_ldsp_48_ra := ⟨_, rfl⟩
  have hA14' : StateAgrees e.canRead m14 s14 := by rwa [← h_our13] at hA14
  have hs14_def : s14 = cpuPut (cpuAdvance s13 2) 1#5 (read64Mem s13.mem (s13.reg 2#5 + 48#64)) := by rw [h_our13]; rfl
  have hPc14 : s14.pc = e.base + BitVec.ofNat 64 (tailOff + 38) := by
    rw [hs14_def, cpuPut_pc, cpuAdvance_pc, hPc13, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSp14 : s14.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs14_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp13
  have hA0_14 : s14.reg 10#5 = 0#64 := by rw [hs14_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_13
  have hRa14 : s14.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs14_def, cpuPut_reg]; simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, hSp13, hMem13_eq]
    exact read64Mem_of_bytes (fun j hj => by
      rw [hMem12_outside _ (fun hw => (hadmBase.stackApart _ (hSpFrameSub (off := 48) (len := 8) (by omega) _ (by
        unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat 48 (by omega), hSp64_nat, BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((e.cpu.reg 2#5).toNat - 64 + 48 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + 48 + j from Nat.mod_eq_of_lt (by omega)]; omega))).2.2 hw)]
      exact hMemT_ra j hj)
  have hMem14_eq : s14.mem = s12.mem := by rw [hs14_def, cpuPut_mem, cpuAdvance_mem, hMem13_eq]
  -- Step 12 (at tail +38): c.addi16sp +64 (inst_addi16sp_add = 0x6121)
  have hw16_14 : readValue s14.mem s14.pc 2 = 0x6121#16 := by
    rw [hPc14, read16_tail s14 e.base 76 tailOff 38 (by omega) (by decide) (fun i hi => hMem14_eq ▸ hMem12_tail i hi)]
    simp [tailByte, linkedByte0]; try decide
  have hexec14 : (executeSupported (.Make_instruction_I (.ITYPE ((4#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI)))).run
      (setNextPC m14 (cpuAdvance s14 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m14 (cpuAdvance s14 2).pc) 2#5 (s14.reg 2#5 + 64#64)) := by
    have h := exec_ITYPE (setNextPC m14 (cpuAdvance s14 2).pc) s14 (hA14'.regs.next _)
      ((4#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
    dsimp only at h; simpa [show (((4#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64 : BitVec 64) = 64#64 from rfl] using h
  obtain ⟨m15, hs14, hB15, hA15⟩ :=
    step_c_gpr_expanded m14 s14 e.base 76 (tailOff + 38) (by omega) (by omega) 0x6121#16 inst_addi16sp_add
      (.Make_instruction_I (.ITYPE ((4#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI)))
      2#5 (s14.reg 2#5 + 64#64) (dec_addi16sp_add m14 hB14) hw16_14 (by decide) rfl hexec14 rfl
      hB14 hA14' hPlaced76 hBase2 (by rw [hPc14]; exact hSpan2_tail 38 (by decide))
      (by rw [hPc14]; exact hWin4_tail 38 (by decide)) (by rw [hPc14]; exact hSpan4_tail 38 (by decide)) hPc14
  obtain ⟨s15, h_our14⟩ : ∃ s15, s15 = cpuStep s14 inst_addi16sp_add := ⟨_, rfl⟩
  have hA15' : StateAgrees e.canRead m15 s15 := by rwa [← h_our14] at hA15
  have hs15_def : s15 = cpuPut (cpuAdvance s14 2) 2#5 (s14.reg 2#5 + 64#64) := by rw [h_our14]; rfl
  have hPc15 : s15.pc = e.base + BitVec.ofNat 64 (tailOff + 40) := by
    rw [hs15_def, cpuPut_pc, cpuAdvance_pc, hPc14, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSp15 : s15.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs15_def, cpuPut_reg]; simp only [show (2#5 = 0) = False from by decide, ↓reduceIte, hSp14]; exact hSp64_add64
  have hRa15 : s15.reg 1#5 = e.cpu.reg 1#5 := by rw [hs15_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hRa14
  have hA0_15 : s15.reg 10#5 = 0#64 := by rw [hs15_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_14
  have hMem15_eq : s15.mem = s12.mem := by rw [hs15_def, cpuPut_mem, cpuAdvance_mem, hMem14_eq]
  -- Step 13 (at tail +40): c.jr ra (inst_jr_ra = 0x8082)
  have hw16_15 : readValue s15.mem s15.pc 2 = 0x8082#16 := by
    rw [hPc15, read16_tail s15 e.base 76 tailOff 40 (by omega) (by decide) (fun i hi => hMem15_eq ▸ hMem12_tail i hi)]
    simp [tailByte, linkedByte0]; try decide
  obtain ⟨m16, hs15, _hB16, hA16⟩ :=
    step_c_jr_ra_gen m15 s15 e.base 76 (tailOff + 40) (by omega) (by omega) hw16_15
      hB15 hA15' hPlaced76 hBase2 (by rw [hPc15]; exact hSpan2_tail 40 (by decide))
      (by rw [hPc15]; exact hWin4_tail 40 (by decide)) (by rw [hPc15]; exact hSpan4_tail 40 (by decide))
      hPc15 (by rw [hRa15]; exact hRaMod)
  obtain ⟨s16, h_our15⟩ : ∃ s16, s16 = cpuStep s15 inst_jr_ra := ⟨_, rfl⟩
  have hA16' : StateAgrees e.canRead m16 s16 := by rwa [← h_our15] at hA16
  have hs16_def : s16 = { s15 with pc := s15.reg 1#5 } := by rw [h_our15]; rfl
  have hPc16 : s16.pc = e.cpu.reg 1#5 := by rw [hs16_def]; exact hRa15
  have hA0_16 : s16.reg 10#5 = 0#64 := by rw [hs16_def]; exact hA0_15
  have hMem16_eq : s16.mem = s12.mem := by rw [hs16_def, cpu_with_pc_mem, hMem15_eq]
  have hOut16 : HoldsU64 s16.mem a.out (if isPartiallyWithdrawableBool m a then 1 else 0) := by
    rw [hMem16_eq]; exact hOut12
  have hUnch16 : ∀ p, ¬Within a.out 8 p → ¬stack e p → s16.mem p = m p := fun p h1 h2 => by
    rw [hMem16_eq, hMem12_outside p h1]; exact hNonStkT p h2
  have hPres16 : ∀ r ∈ lp64dPreservedRegs, s16.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; by_cases h2 : r = 2
    · subst h2; rw [hs16_def]; exact hSp15
    · obtain ⟨hn0, hn1, _, _, _, hn10, _, hn12, _⟩ := lp64d_preserved_ne r hr h2
      have hn2 := lp64d_preserved_ne2 r hr h2
      rw [hs16_def, cpu_with_pc_reg,
        hs15_def, cpuPut_reg_ne _ hn0 hn2, cpuAdvance_reg,
        hs14_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg,
        hs13_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg,
        hs12_def, cpu_with_mem_reg, cpuAdvance_reg,
        hs11_def, cpuPut_reg_ne _ hn0 hn12, cpuAdvance_reg]
      exact hPres10 r hr h2
  let evsA : List Event :=
    [mkEvent sT inst_ldsp_0_a0, mkEvent s1 inst_ldsp_8_a1, mkEvent s2 inst_ldsp_32_t0,
     mkEvent s3 inst_ldsp_24_t1, mkEvent s4 inst_ld_80_t2, mkEvent s5 inst_beq]
  let evsB : List Event := [mkEvent s7 inst_ld_0_t2, mkEvent s8 inst_bltu]
  let evsC : List Event :=
    [mkEvent s10 inst_ldsp_16_a2, mkEvent s11 inst_sd_t0_a2, mkEvent s12 inst_li_a0_0,
     mkEvent s13 inst_ldsp_48_ra, mkEvent s14 inst_addi16sp_add, mkEvent s15 inst_jr_ra]
  let evs := evsA ++ evsBeq ++ evsB ++ evsBltu ++ evsC
  have hWalk : SailDWalk e.canRead 0 mT sT m16 s16 evs := by
    have hc : SailDWalk e.canRead 0 m10 s10 m16 s16 evsC :=
      SailDWalk.step (by decide) (by decide) hs10 h_our10 hA11'
        (SailDWalk.step (by decide) (by decide) hs11 h_our11 hA12'
          (SailDWalk.step (by decide) (by decide) hs12 h_our12 hA13'
            (SailDWalk.step (by decide) (by decide) hs13 h_our13 hA14'
              (SailDWalk.step (by decide) (by decide) hs14 h_our14 hA15'
                (SailDWalk.done rfl hs15 h_our15 hA16')))))
    have hb : SailDWalk e.canRead 0 m7 s7 m16 s16 (evsB ++ (evsBltu ++ evsC)) :=
      SailDWalk.step (by decide) (by decide) hs7 h_our7 hA8'
        (SailDWalk.step (by decide) (by decide) hs8 h_our8 hA9' (hWalkBltu 0 m16 s16 evsC hc))
    have ha : SailDWalk e.canRead 0 mT sT m16 s16 (evsA ++ (evsBeq ++ (evsB ++ (evsBltu ++ evsC)))) :=
      SailDWalk.step (by decide) (by decide) hs0 h_our0 hA1'
        (SailDWalk.step (by decide) (by decide) hs1 h_our1 hA2'
          (SailDWalk.step (by decide) (by decide) hs2 h_our2 hA3'
            (SailDWalk.step (by decide) (by decide) hs3 h_our3 hA4'
              (SailDWalk.step (by decide) (by decide) hs4 h_our4 hA5'
                (SailDWalk.step (by decide) (by decide) hs5 h_our5 hA6' (hWalkBeq 0 m16 s16 _ hb))))))
    simpa only [evs, List.append_assoc] using ha
  have hLen : evs.length = 14 + tailExtraSteps m a := by
    simp only [evs, evsA, evsB, evsC, List.length_append, List.length_cons, List.length_nil,
      hLenBeq, hLenBltu, tailExtraSteps]; omega
  have hStk : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
    intro ev hev; simp only [evs, List.mem_append] at hev
    rcases hev with (((ha | hbeq) | hb) | hbltu) | hc
    · simp only [evsA, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [mkEvent, hSpT] using hSp64_sub128
      · simpa [mkEvent, hSp1] using hSp64_sub128
      · simpa [mkEvent, hSp2] using hSp64_sub128
      · simpa [mkEvent, hSp3] using hSp64_sub128
      · simpa [mkEvent, hSp4] using hSp64_sub128
      · simpa [mkEvent, hSp5] using hSp64_sub128
    · exact hStkBeq ev hbeq
    · simp only [evsB, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · simpa [mkEvent, hSp7] using hSp64_sub128
      · simpa [mkEvent, hSp8] using hSp64_sub128
    · exact hStkBltu ev hbltu
    · simp only [evsC, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [mkEvent, hSp10] using hSp64_sub128
      · simpa [mkEvent, hSp11] using hSp64_sub128
      · simpa [mkEvent, hSp12] using hSp64_sub128
      · simpa [mkEvent, hSp13] using hSp64_sub128
      · simpa [mkEvent, hSp14] using hSp64_sub128
      · simp [mkEvent, hSp15]
  have hdaA0 : dataAccessesAt sT inst_ldsp_0_a0 = [⟨false, sT.reg 2#5, 8⟩] := rfl
  have hdaA1 : dataAccessesAt s1 inst_ldsp_8_a1 = [⟨false, s1.reg 2#5 + 8#64, 8⟩] := rfl
  have hdaA2 : dataAccessesAt s2 inst_ldsp_32_t0 = [⟨false, s2.reg 2#5 + 32#64, 8⟩] := rfl
  have hdaA3 : dataAccessesAt s3 inst_ldsp_24_t1 = [⟨false, s3.reg 2#5 + 24#64, 8⟩] := rfl
  have hdaA4 : dataAccessesAt s4 inst_ld_80_t2 = [⟨false, s4.reg 10#5 + 80#64, 8⟩] := rfl
  have hdaA5 : dataAccessesAt s5 inst_beq = [] := rfl
  have hdaB0 : dataAccessesAt s7 inst_ld_0_t2 = [⟨false, s7.reg 11#5 + (0#12 : BitVec 12).signExtend 64, 8⟩] := rfl
  have hdaB1 : dataAccessesAt s8 inst_bltu = [] := rfl
  have hdaC0 : dataAccessesAt s10 inst_ldsp_16_a2 = [⟨false, s10.reg 2#5 + 16#64, 8⟩] := rfl
  have hdaC1 : dataAccessesAt s11 inst_sd_t0_a2 = [⟨true, s11.reg 12#5, 8⟩] := rfl
  have hdaC2 : dataAccessesAt s12 inst_li_a0_0 = [] := rfl
  have hdaC3 : dataAccessesAt s13 inst_ldsp_48_ra = [⟨false, s13.reg 2#5 + 48#64, 8⟩] := rfl
  have hdaC4 : dataAccessesAt s14 inst_addi16sp_add = [] := rfl
  have hdaC5 : dataAccessesAt s15 inst_jr_ra = [] := rfl
  have hFA0 := by simpa only [BitVec.add_zero] using hSpSlotFilt (sT.reg 2#5) 0 (by omega) hSpT
  have hFA1 := hSpSlotFilt (s1.reg 2#5) 8 (by omega) hSp1
  have hFA2 := hSpSlotFilt (s2.reg 2#5) 32 (by omega) hSp2
  have hFA3 := hSpSlotFilt (s3.reg 2#5) 24 (by omega) hSp3
  have hFC0 := hSpSlotFilt (s10.reg 2#5) 16 (by omega) hSp10
  have hFC3 := hSpSlotFilt (s13.reg 2#5) 48 (by omega) hSp13
  have hVal80_eq : s4.reg 10#5 + 80#64 = addr (a.validator + 80) := by
    rw [hA0_4, show (80#64 : BitVec 64) = (80#12 : BitVec 12).signExtend 64 from rfl, ha80eq]
  have hVal80_filt : ((List.range 8).map (fun k => addr (a.validator + 80) + BitVec.ofNat 64 k)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) =
      ((List.range 8).map (fun k => addr (a.validator + 80) + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) := by
    apply List.filter_congr; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩
    have hns : ¬stack e (addr (a.validator + 80) + BitVec.ofNat 64 k) := by
      have hsum : addr (a.validator + 80) + BitVec.ofNat 64 k = addr (a.validator + 80 + k) := by
        apply BitVec.eq_of_toNat_eq; simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by unfold Fits at hVal80_fit; omega),
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold Fits at hVal80_fit; omega),
          Nat.mod_eq_of_lt (by unfold Fits at hVal80_fit; omega)]
      rw [hsum]; exact hVal80_nonStk k hk
    simp [hns]
  have hBal_filt : ((List.range 8).map (fun k => addr a.balance + BitVec.ofNat 64 k)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) =
      ((List.range 8).map (fun k => addr a.balance + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) := by
    apply List.filter_congr; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩
    have hns : ¬stack e (addr a.balance + BitVec.ofNat 64 k) := by
      have hsum : addr a.balance + BitVec.ofNat 64 k = addr (a.balance + k) := by
        apply BitVec.eq_of_toNat_eq; simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by unfold Fits at hBal_fit; omega),
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold Fits at hBal_fit; omega),
          Nat.mod_eq_of_lt (by unfold Fits at hBal_fit; omega)]
      rw [hsum]; exact hBal_nonStk k hk
    simp [hns]
  have hOut_filt : ((List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) =
      (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) := by
    rw [List.filter_eq_self]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨k, hk, rfl⟩
    have hw : spec.writable m a (addr a.out + BitVec.ofNat 64 k) := SailData.Mem.addr_within_sub hOutFit (off := 0) (by omega) hk
    have hns : ¬stack e (addr a.out + BitVec.ofNat 64 k) := fun h => (hadmBase.stackApart _ h).2.2 hw
    have hni : ¬image e (addr a.out + BitVec.ofNat 64 k) := hadmBase.dataApart _ hw
    simp [hns, hni]
  have hReadsA : dataBytes e false evsA =
      ((List.range 8).map (fun k => addr (a.validator + 80) + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) := by
    dsimp only [evsA, dataBytes, mkEvent]
    rw [hdaA0, hdaA1, hdaA2, hdaA3, hdaA4, hdaA5, hVal80_eq]
    simp [DataAccess.addresses, hFA0, hFA1, hFA2, hFA3, hVal80_filt]
  have hWritesA : dataBytes e true evsA = [] := by
    dsimp only [evsA, dataBytes, mkEvent]; rw [hdaA0, hdaA1, hdaA2, hdaA3, hdaA4, hdaA5]; simp
  have hReadsB : dataBytes e false evsB =
      ((List.range 8).map (fun k => addr a.balance + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) := by
    dsimp only [evsB, dataBytes, mkEvent]; rw [hdaB0, hdaB1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hA1_7]
    simp [DataAccess.addresses, hBal_filt]
  have hWritesB : dataBytes e true evsB = [] := by
    dsimp only [evsB, dataBytes, mkEvent]; rw [hdaB0, hdaB1]; simp
  have hReadsC : dataBytes e false evsC = [] := by
    dsimp only [evsC, dataBytes, mkEvent]; rw [hdaC0, hdaC1, hdaC2, hdaC3, hdaC4, hdaC5]
    simp [DataAccess.addresses, hFC0, hFC3]
  have hWritesC : dataBytes e true evsC = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) := by
    dsimp only [evsC, dataBytes, mkEvent]; rw [hdaC0, hdaC1, hdaC2, hdaC3, hdaC4, hdaC5, hA2_11]
    simp [DataAccess.addresses, hOut_filt]
  have hReadsAll : dataBytes e false evs =
      ((List.range 8).map (fun k => addr (a.validator + 80) + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) ++
      ((List.range 8).map (fun k => addr a.balance + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) := by
    simp only [evs, dataBytes_append, hReadsA, hReadsBeq, hReadsB, hReadsBltu, hReadsC, List.append_nil]
  have hWritesAll : dataBytes e true evs = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) := by
    simp only [evs, dataBytes_append, hWritesA, hWritesBeq, hWritesB, hWritesBltu, hWritesC, List.nil_append]
  have hCallsAll : calls e evs = [] := by
    have hcA : calls e evsA = [] := by
      dsimp only [evsA, calls, mkEvent, targetAt, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]; rfl
    have hcB : calls e evsB = [] := by
      dsimp only [evsB, calls, mkEvent, targetAt, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]; rfl
    have hcC : calls e evsC = [] := by
      dsimp only [evsC, calls, mkEvent, targetAt, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]; rfl
    simp only [evs, calls_append, hcA, hCallsBeq, hcB, hCallsBltu, hcC, List.append_nil]
  exact ⟨m16, s16, evs, hWalk, hLen, hStk, hPc16, hA0_16, hPres16, hOut16, hUnch16, hReadsAll, hWritesAll, hCallsAll⟩

set_option maxHeartbeats 2000000 in
private theorem eval_prologue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (_hEnt : spec.entry m a)
    (hCR : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hBoard : ScalarBoard e.sail) (hView : StateAgrees e.canRead e.sail e.cpu)
    (hPlaced76 : RAMWindow e.base 76) (hBase4 : e.base.toNat % 4 = 0)
    (hImgRead76 : ∀ p, Within e.base.toNat 76 p → e.canRead p 1 = true)
    (_hTextLen : 10 ≤ e.textBytes)
    (hPc0 : e.cpu.pc = e.base)
    (hProlMem : ∀ i < 10, e.cpu.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) :
    ∃ (m5 : SailMachine) (s5 : CPU) (evsP : List Event),
      (∀ d mEnd sEnd evsRest,
        SailDWalk e.canRead d m5 s5 mEnd sEnd evsRest →
        SailDWalk e.canRead d e.sail e.cpu mEnd sEnd (evsP ++ evsRest)) ∧
      ScalarBoard m5 ∧ StateAgrees e.canRead m5 s5 ∧
      evsP.length = 5 ∧
      (∀ ev ∈ evsP, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
      s5.pc = e.base + 10#64 ∧
      s5.reg 2#5 = e.cpu.reg 2#5 - 64#64 ∧
      s5.reg 10#5 = addr a.validator ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ j < 8, s5.mem (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8) ∧
      (∀ j < 8, s5.mem (e.cpu.reg 2#5 - 64#64 + 8#64 + BitVec.ofNat 64 j) = (addr a.balance).extractLsb' (8 * j) 8) ∧
      (∀ j < 8, s5.mem (e.cpu.reg 2#5 - 64#64 + 16#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8) ∧
      (∀ j < 8, s5.mem (e.cpu.reg 2#5 - 64#64 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8) ∧
      (∀ p, ¬Within (e.cpu.reg 2#5 - 64#64).toNat 64 p → s5.mem p = m p) ∧
      (∀ p, ¬stack e p → s5.mem p = m p) ∧
      dataBytes e false evsP = [] ∧
      dataBytes e true evsP = [] ∧
      calls e evsP = [] := by
  have _ := hCR
  have hBase2 : e.base.toNat % 2 = 0 := by omega
  have hStackBound : e.bound = 128 := by simpa [spec] using hadmBase.stackBound
  have hSpRAM := hadmBase.stackRAM
  have hSpAlign := hadmBase.spAligned
  have hr2_eq : (e.cpu.reg 2 : Addr) = e.cpu.reg 2#5 := rfl
  rw [show spec.stackBound .riscv64 m a = 128 from rfl, hr2_eq] at hSpRAM
  rw [hr2_eq] at hSpAlign
  have h64le : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hSp64_nat : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
    rw [BitVec.toNat_sub_of_le h64le]; rfl
  have hSpOff_nat : ∀ k ≤ 56, (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 64 + k := by
    intro k hk; rw [BitVec.toNat_add, hSp64_nat, BitVec.toNat_ofNat,
      show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega),
      show ((e.cpu.reg 2#5).toNat - 64 + k) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + k from Nat.mod_eq_of_lt (by omega)]
  have hSp64_sub128 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 64#64)).toNat ≤ 128 := by
    have hle : e.cpu.reg 2#5 - 64#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [hSp64_nat]; omega)
    rw [BitVec.toNat_sub_of_le hle, hSp64_nat]; omega
  have hSpFrameSub : ∀ {off len : Nat}, off + len ≤ 64 →
      ∀ p, Within ((e.cpu.reg 2#5 - 64#64).toNat + off) len p → stack e p := by
    intro off len hlen p hp; unfold stack; unfold Within at hp
    rw [hr2_eq, hStackBound]; rw [hSp64_nat] at hp; omega
  have hProlNoStk : ∀ i < 10, ¬stack e (e.base + BitVec.ofNat 64 i) := fun i hi hst => by
    apply (hadmBase.stackApart _ hst).1
    unfold image Within; have hnw := hPlaced76.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hProlWin4 : ∀ off, off + 2 ≤ 10 → is_aligned_vaddr (.Virtaddr (e.base + BitVec.ofNat 64 off)) 4 = true →
      RAMWindow (e.base + BitVec.ofNat 64 off) 4 := fun off hoff _ =>
    hPlaced76.offset (k := off) (size := 4) (by omega)
  have hProlSpan2 : ∀ off, off + 2 ≤ 10 → canReadSpan e.canRead (e.base + BitVec.ofNat 64 off) 2 = true := fun off hoff => by
    apply canReadSpan_of; intro j hj; apply hImgRead76
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hPlaced76.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : e.base.toNat + (off + j) < 2 ^ 64)]; omega
  have hProlSpan4 : ∀ off, off + 2 ≤ 10 → is_aligned_vaddr (.Virtaddr (e.base + BitVec.ofNat 64 off)) 4 = true →
      canReadSpan e.canRead (e.base + BitVec.ofNat 64 off) 4 = true := fun off hoff _ => by
    apply canReadSpan_of; intro j hj; apply hImgRead76
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hPlaced76.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : e.base.toNat + (off + j) < 2 ^ 64)]; omega
  have hSpSlotWin : ∀ k ≤ 48, RAMWindow ((e.cpu.reg 2#5 - 64#64) + BitVec.ofNat 64 k) 8 := fun k hk => by
    unfold RAMWindow; rw [hSpOff_nat k (by omega)]; omega
  have hSpSlotAlign : ∀ k ≤ 48, k % 8 = 0 → ((e.cpu.reg 2#5 - 64#64) + BitVec.ofNat 64 k).toNat % 8 = 0 := fun k hk h8 => by
    rw [hSpOff_nat k (by omega)]; omega
  have hSpSlotFit : ∀ k ≤ 48, Fits ((e.cpu.reg 2#5 - 64#64) + BitVec.ofNat 64 k).toNat 8 := fun k hk => by
    unfold Fits; rw [hSpOff_nat k (by omega)]; omega
  have hSpSlotAddr : ∀ k ≤ 48, (e.cpu.reg 2#5 - 64#64) + BitVec.ofNat 64 k =
      addr ((e.cpu.reg 2#5 - 64#64) + BitVec.ofNat 64 k).toNat := fun k _ =>
    (BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])).symm
  have hSpSlotByte : ∀ (mem : Lantern.Reference.Memory) (k : Nat) (hk : k ≤ 48) (v : BitVec 64) (j : Nat) (hj : j < 8),
      store64Mem mem ((e.cpu.reg 2#5 - 64#64) + BitVec.ofNat 64 k) v ((e.cpu.reg 2#5 - 64#64) + BitVec.ofNat 64 k + BitVec.ofNat 64 j) =
      v.extractLsb' (8 * j) 8 := fun mem k hk v j hj => by
    rw [hSpSlotAddr k hk, SailData.Mem.addr_add_nat _ j (by
      have hf := hSpSlotFit k hk; unfold Fits at hf; omega)]
    exact SailData.Mem.store64Mem_byte mem _ v (hSpSlotFit k hk) j hj
  have hSpSlotFilt : ∀ (spReg : Addr) (k : Nat), k ≤ 48 → spReg = e.cpu.reg 2#5 - 64#64 →
      ((List.range 8).map (fun j => spReg + BitVec.ofNat 64 k + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := fun spReg k hk hsp => by
    rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩
    have hstk : stack e (spReg + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := hSpFrameSub (off := k) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hsp, hSpOff_nat k (by omega), hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + k + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + k + j from Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hstk]
  have hArgsLen : (argsList a).length = 3 := rfl
  have ha0 : e.cpu.reg 10#5 = addr a.validator := by simpa [argsList] using hadmBase.argRegs 0 (by rw [hArgsLen]; omega)
  have ha1 : e.cpu.reg 11#5 = addr a.balance := by simpa [argsList] using hadmBase.argRegs 1 (by rw [hArgsLen]; omega)
  have ha2 : e.cpu.reg 12#5 = addr a.out := by simpa [argsList] using hadmBase.argRegs 2 (by rw [hArgsLen]; omega)
  have hProlRead16 : ∀ (s : CPU) (off : Nat), off + 1 < 10 →
      (∀ i < 10, s.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec) →
      readValue s.mem (e.base + BitVec.ofNat 64 off) 2 =
        ((bytes0[off + 1]!.toBitVec).append (bytes0[off]!.toBitVec)) := by
    intro s off hoff hm
    rw [readValue_two]; dsimp only [read16Mem]
    rw [show (e.base + BitVec.ofNat 64 off) + 1#64 = e.base + BitVec.ofNat 64 (off + 1) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add], hm off (by omega), hm (off + 1) hoff]
  -- Step 0: +0 c.addi16sp -64 (0x7139)
  have hw16_0 : readValue e.cpu.mem e.cpu.pc 2 = 0x7139#16 := by
    rw [hPc0, show e.base = e.base + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm,
      hProlRead16 e.cpu 0 (by decide) hProlMem]; decide
  have hexec0 : (executeSupported (.Make_instruction_I (.ITYPE ((60#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI)))).run
      (setNextPC e.sail (cpuAdvance e.cpu 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC e.sail (cpuAdvance e.cpu 2).pc) 2#5
        (e.cpu.reg 2#5 + (((60#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))) := by
    exact exec_ITYPE (setNextPC e.sail (cpuAdvance e.cpu 2).pc) e.cpu (hView.regs.next _)
      ((60#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  obtain ⟨m1, hs0, hB1, hA1⟩ :=
    step_c_gpr_expanded e.sail e.cpu e.base 76 0 (by decide) (by decide) 0x7139#16 inst_addi16sp_sub
      (.Make_instruction_I (.ITYPE ((60#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI)))
      2#5 (e.cpu.reg 2#5 + (((60#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))
      (dec_addi16sp_sub e.sail hBoard) hw16_0 (by decide) rfl hexec0 rfl
      hBoard hView hPlaced76 hBase2 (by rw [hPc0]; simpa using hProlSpan2 0 (by decide))
      (by rw [hPc0]; simpa using hProlWin4 0 (by decide))
      (by rw [hPc0]; simpa using hProlSpan4 0 (by decide))
      (by rw [hPc0, BitVec.add_zero])
  obtain ⟨s1, h_our0⟩ : ∃ s1, s1 = cpuStep e.cpu inst_addi16sp_sub := ⟨_, rfl⟩
  have hA1' : StateAgrees e.canRead m1 s1 := by rwa [← h_our0] at hA1
  have hs1_def : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (((60#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) := by
    rw [h_our0]; rfl
  have hPc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPc0]
  have hSp1 : s1.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hs1_def, cpuPut_reg]; simp only [show (2#5 = 0) = False from by decide, ↓reduceIte]
    rw [show (((60#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64 : BitVec 64) = -64#64 from by decide, ← BitVec.sub_eq_add_neg]
  have hRa1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hA0_1 : s1.reg 10#5 = addr a.validator := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha0
  have hA1_1 : s1.reg 11#5 = addr a.balance := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha1
  have hA2_1 : s1.reg 12#5 = addr a.out := by rw [hs1_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact ha2
  have hMem1_eq : s1.mem = m := funext fun p => by rw [hs1_def, cpuPut_mem, cpuAdvance_mem, hadmBase.memory]
  have hMem1_prol : ∀ i < 10, s1.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := fun i hi => by
    rw [hMem1_eq, ← hadmBase.memory _]; exact hProlMem i hi
  -- Step 1: +2 c.sdsp ra, 48(sp) (0xf806)
  have hw16_1 : readValue s1.mem s1.pc 2 = 0xf806#16 := by
    rw [hPc1, hProlRead16 s1 2 (by decide) hMem1_prol]; decide
  have hcpu1 : cpuStep s1 inst_sdsp_48_ra =
      { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + (48#12 : BitVec 12).signExtend 64) (s1.reg 1#5) } := by
    simp [cpuStep, show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl]
  obtain ⟨m2, hs1, hB2, hA2⟩ :=
    step_c_sdsp_gen m1 s1 e.base 76 2 (by decide) (by decide) 0xf806#16 inst_sdsp_48_ra 1#5 48#12
      (dec_sdsp_48_ra m1 hB1) hw16_1 (by decide) rfl hcpu1
      hB1 hA1' hPlaced76 hBase2 (by rw [hPc1]; exact hProlSpan2 2 (by decide))
      (by rw [hPc1]; exact hProlWin4 2 (by decide)) (by rw [hPc1]; exact hProlSpan4 2 (by decide))
      hPc1 (by rw [show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl, hSp1]; exact hSpSlotWin 48 (by omega))
      (by rw [show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl, hSp1]; exact hSpSlotAlign 48 (by omega) (by decide))
  obtain ⟨s2, h_our1⟩ : ∃ s2, s2 = cpuStep s1 inst_sdsp_48_ra := ⟨_, rfl⟩
  have hA2' : StateAgrees e.canRead m2 s2 := by rwa [← h_our1] at hA2
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + 48#64) (s1.reg 1#5) } := by
    rw [h_our1]; rfl
  have hPc2 : s2.pc = e.base + BitVec.ofNat 64 4 := by rw [hs2_def, cpuAdvance_pc, hPc1, BitVec.add_assoc]; rfl
  have hSp2 : s2.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp1
  have hA0_2 : s2.reg 10#5 = addr a.validator := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_1
  have hA1_2 : s2.reg 11#5 = addr a.balance := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA1_1
  have hA2_2 : s2.reg 12#5 = addr a.out := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA2_1
  have hMem2_ra : ∀ j < 8, s2.mem (e.cpu.reg 2#5 - 64#64 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hs2_def]; dsimp only; rw [hSp1, hRa1]; exact hSpSlotByte s1.mem 48 (by omega) (e.cpu.reg 1#5) j hj
  have hMem2_outside : ∀ p, ¬Within ((e.cpu.reg 2#5 - 64#64).toNat + 48) 8 p → s2.mem p = m p := fun p hp => by
    rw [hs2_def]; dsimp only [store64Mem]; rw [hSp1, hSpSlotAddr 48 (by omega),
      SailData.Mem.store64Mem_outside _ _ _ (hSpSlotFit 48 (by omega)) p (by
        rw [hSpOff_nat 48 (by omega), ← hSp64_nat]; exact hp), hMem1_eq]
  have hMem2_prol : ∀ i < 10, s2.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := fun i hi => by
    rw [hMem2_outside _ (fun hw => hProlNoStk i hi (hSpFrameSub (off := 48) (len := 8) (by omega) _ hw)), ← hMem1_eq]
    exact hMem1_prol i hi
  -- Step 2: +4 c.sdsp a0, 0(sp) (0xe02a)
  have hw16_2 : readValue s2.mem s2.pc 2 = 0xe02a#16 := by
    rw [hPc2, hProlRead16 s2 4 (by decide) hMem2_prol]; decide
  have hcpu2 : cpuStep s2 inst_sdsp_0_a0 =
      { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64) (s2.reg 10#5) } := by
    simp [cpuStep, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m3, hs2, hB3, hA3⟩ :=
    step_c_sdsp_gen m2 s2 e.base 76 4 (by decide) (by decide) 0xe02a#16 inst_sdsp_0_a0 10#5 0#12
      (dec_sdsp_0_a0 m2 hB2) hw16_2 (by decide) rfl hcpu2
      hB2 hA2' hPlaced76 hBase2 (by rw [hPc2]; exact hProlSpan2 4 (by decide))
      (by rw [hPc2]; exact hProlWin4 4 (by decide)) (by rw [hPc2]; exact hProlSpan4 4 (by decide))
      hPc2 (by rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp2]; simpa only [BitVec.add_zero] using hSpSlotWin 0 (by omega))
      (by rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp2]; simpa only [BitVec.add_zero] using hSpSlotAlign 0 (by omega) (by decide))
  obtain ⟨s3, h_our2⟩ : ∃ s3, s3 = cpuStep s2 inst_sdsp_0_a0 := ⟨_, rfl⟩
  have hA3' : StateAgrees e.canRead m3 s3 := by rwa [← h_our2] at hA3
  have hs3_def : s3 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5) (s2.reg 10#5) } := by
    rw [h_our2]; rfl
  have hPc3 : s3.pc = e.base + BitVec.ofNat 64 6 := by rw [hs3_def, cpuAdvance_pc, hPc2, BitVec.add_assoc]; rfl
  have hSp3 : s3.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp2
  have hA0_3 : s3.reg 10#5 = addr a.validator := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_2
  have hA1_3 : s3.reg 11#5 = addr a.balance := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA1_2
  have hA2_3 : s3.reg 12#5 = addr a.out := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA2_2
  have hMem3_val : ∀ j < 8, s3.mem (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hs3_def]; dsimp only; rw [hSp2, hA0_2]
    simpa only [BitVec.add_zero] using hSpSlotByte s2.mem 0 (by omega) (addr a.validator) j hj
  have hMem3_outside0 : ∀ p, ¬Within (e.cpu.reg 2#5 - 64#64).toNat 8 p → s3.mem p = s2.mem p := fun p hp => by
    rw [hs3_def]; dsimp only [store64Mem]; rw [hSp2, show e.cpu.reg 2#5 - 64#64 = addr (e.cpu.reg 2#5 - 64#64).toNat from
      by simpa only [BitVec.add_zero] using hSpSlotAddr 0 (by omega),
      SailData.Mem.store64Mem_outside _ _ _ (by simpa only [BitVec.add_zero] using hSpSlotFit 0 (by omega)) p hp]
  have hMem3_ra : ∀ j < 8, s3.mem (e.cpu.reg 2#5 - 64#64 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hMem3_outside0 _ (fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat 48 (by omega), hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + 48 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + 48 + j from Nat.mod_eq_of_lt (by omega)] at hw
      omega)]
    exact hMem2_ra j hj
  have hMem3_prol : ∀ i < 10, s3.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := fun i hi => by
    rw [hMem3_outside0 _ (fun hw => hProlNoStk i hi (hSpFrameSub (off := 0) (len := 8) (by omega) _ hw))]
    exact hMem2_prol i hi
  -- Step 3: +6 c.sdsp a1, 8(sp) (0xe42e)
  have hw16_3 : readValue s3.mem s3.pc 2 = 0xe42e#16 := by
    rw [hPc3, hProlRead16 s3 6 (by decide) hMem3_prol]; decide
  have hcpu3 : cpuStep s3 inst_sdsp_8_a1 =
      { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 2#5 + (8#12 : BitVec 12).signExtend 64) (s3.reg 11#5) } := by
    simp [cpuStep, show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl]
  obtain ⟨m4, hs3, hB4, hA4⟩ :=
    step_c_sdsp_gen m3 s3 e.base 76 6 (by decide) (by decide) 0xe42e#16 inst_sdsp_8_a1 11#5 8#12
      (dec_sdsp_8_a1 m3 hB3) hw16_3 (by decide) rfl hcpu3
      hB3 hA3' hPlaced76 hBase2 (by rw [hPc3]; exact hProlSpan2 6 (by decide))
      (by rw [hPc3]; exact hProlWin4 6 (by decide)) (by rw [hPc3]; exact hProlSpan4 6 (by decide))
      hPc3 (by rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSp3]; exact hSpSlotWin 8 (by omega))
      (by rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hSp3]; exact hSpSlotAlign 8 (by omega) (by decide))
  obtain ⟨s4, h_our3⟩ : ∃ s4, s4 = cpuStep s3 inst_sdsp_8_a1 := ⟨_, rfl⟩
  have hA4' : StateAgrees e.canRead m4 s4 := by rwa [← h_our3] at hA4
  have hs4_def : s4 = { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 11#5) } := by
    rw [h_our3]; rfl
  have hPc4 : s4.pc = e.base + BitVec.ofNat 64 8 := by rw [hs4_def, cpuAdvance_pc, hPc3, BitVec.add_assoc]; rfl
  have hSp4 : s4.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs4_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp3
  have hA0_4 : s4.reg 10#5 = addr a.validator := by rw [hs4_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_3
  have hA2_4 : s4.reg 12#5 = addr a.out := by rw [hs4_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA2_3
  have hMem4_bal : ∀ j < 8, s4.mem (e.cpu.reg 2#5 - 64#64 + 8#64 + BitVec.ofNat 64 j) = (addr a.balance).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hs4_def]; dsimp only; rw [hSp3, hA1_3]; exact hSpSlotByte s3.mem 8 (by omega) (addr a.balance) j hj
  have hMem4_outside8 : ∀ p, ¬Within ((e.cpu.reg 2#5 - 64#64).toNat + 8) 8 p → s4.mem p = s3.mem p := fun p hp => by
    rw [hs4_def]; dsimp only [store64Mem]; rw [hSp3, hSpSlotAddr 8 (by omega),
      SailData.Mem.store64Mem_outside _ _ _ (hSpSlotFit 8 (by omega)) p (by
        rw [hSpOff_nat 8 (by omega), ← hSp64_nat]; exact hp)]
  have hMem4_val : ∀ j < 8, s4.mem (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hMem4_outside8 _ (fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + j from Nat.mod_eq_of_lt (by omega)] at hw
      omega)]
    exact hMem3_val j hj
  have hMem4_ra : ∀ j < 8, s4.mem (e.cpu.reg 2#5 - 64#64 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hMem4_outside8 _ (fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat 48 (by omega), hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + 48 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + 48 + j from Nat.mod_eq_of_lt (by omega)] at hw
      omega)]
    exact hMem3_ra j hj
  have hMem4_prol : ∀ i < 10, s4.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := fun i hi => by
    rw [hMem4_outside8 _ (fun hw => hProlNoStk i hi (hSpFrameSub (off := 8) (len := 8) (by omega) _ hw))]
    exact hMem3_prol i hi
  -- Step 4: +8 c.sdsp a2, 16(sp) (0xe832)
  have hw16_4 : readValue s4.mem s4.pc 2 = 0xe832#16 := by
    rw [hPc4, hProlRead16 s4 8 (by decide) hMem4_prol]; decide
  have hcpu4 : cpuStep s4 inst_sdsp_16_a2 =
      { cpuAdvance s4 2 with mem := store64Mem s4.mem (s4.reg 2#5 + (16#12 : BitVec 12).signExtend 64) (s4.reg 12#5) } := by
    simp [cpuStep, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl]
  obtain ⟨m5, hs4, hB5, hA5⟩ :=
    step_c_sdsp_gen m4 s4 e.base 76 8 (by decide) (by decide) 0xe832#16 inst_sdsp_16_a2 12#5 16#12
      (dec_sdsp_16_a2 m4 hB4) hw16_4 (by decide) rfl hcpu4
      hB4 hA4' hPlaced76 hBase2 (by rw [hPc4]; exact hProlSpan2 8 (by decide))
      (by rw [hPc4]; exact hProlWin4 8 (by decide)) (by rw [hPc4]; exact hProlSpan4 8 (by decide))
      hPc4 (by rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hSp4]; exact hSpSlotWin 16 (by omega))
      (by rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hSp4]; exact hSpSlotAlign 16 (by omega) (by decide))
  obtain ⟨s5, h_our4⟩ : ∃ s5, s5 = cpuStep s4 inst_sdsp_16_a2 := ⟨_, rfl⟩
  have hA5' : StateAgrees e.canRead m5 s5 := by rwa [← h_our4] at hA5
  have hs5_def : s5 = { cpuAdvance s4 2 with mem := store64Mem s4.mem (s4.reg 2#5 + 16#64) (s4.reg 12#5) } := by
    rw [h_our4]; rfl
  have hPc5 : s5.pc = e.base + 10#64 := by rw [hs5_def, cpuAdvance_pc, hPc4, BitVec.add_assoc]; rfl
  have hSp5 : s5.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs5_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp4
  have hA0_5 : s5.reg 10#5 = addr a.validator := by rw [hs5_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hA0_4
  have hPres5 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr h2
    obtain ⟨hn0, _, _, _, _, _, _, _, _⟩ := lp64d_preserved_ne r hr h2
    have hn2 := lp64d_preserved_ne2 r hr h2
    rw [hs5_def, cpu_with_mem_reg, cpuAdvance_reg,
      hs4_def, cpu_with_mem_reg, cpuAdvance_reg,
      hs3_def, cpu_with_mem_reg, cpuAdvance_reg,
      hs2_def, cpu_with_mem_reg, cpuAdvance_reg,
      hs1_def, cpuPut_reg_ne _ hn0 hn2, cpuAdvance_reg]
  have hMem5_outside16 : ∀ p, ¬Within ((e.cpu.reg 2#5 - 64#64).toNat + 16) 8 p → s5.mem p = s4.mem p := fun p hp => by
    rw [hs5_def]; dsimp only [store64Mem]; rw [hSp4, hSpSlotAddr 16 (by omega),
      SailData.Mem.store64Mem_outside _ _ _ (hSpSlotFit 16 (by omega)) p (by
        rw [hSpOff_nat 16 (by omega), ← hSp64_nat]; exact hp)]
  have hMem5_out : ∀ j < 8, s5.mem (e.cpu.reg 2#5 - 64#64 + 16#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hs5_def]; dsimp only; rw [hSp4, hA2_4]; exact hSpSlotByte s4.mem 16 (by omega) (addr a.out) j hj
  have hMem5_val : ∀ j < 8, s5.mem (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hMem5_outside16 _ (fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + j from Nat.mod_eq_of_lt (by omega)] at hw
      omega)]
    exact hMem4_val j hj
  have hMem5_bal : ∀ j < 8, s5.mem (e.cpu.reg 2#5 - 64#64 + 8#64 + BitVec.ofNat 64 j) = (addr a.balance).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hMem5_outside16 _ (fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat 8 (by omega), hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + 8 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + 8 + j from Nat.mod_eq_of_lt (by omega)] at hw
      omega)]
    exact hMem4_bal j hj
  have hMem5_ra : ∀ j < 8, s5.mem (e.cpu.reg 2#5 - 64#64 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hMem5_outside16 _ (fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat 48 (by omega), hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + 48 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + 48 + j from Nat.mod_eq_of_lt (by omega)] at hw
      omega)]
    exact hMem4_ra j hj
  have hMem5_outside : ∀ p, ¬Within (e.cpu.reg 2#5 - 64#64).toNat 64 p → s5.mem p = m p := fun p hp => by
    rw [hMem5_outside16 _ (fun hw => hp (by unfold Within at hw ⊢; omega)),
      hMem4_outside8 _ (fun hw => hp (by unfold Within at hw ⊢; omega)),
      hMem3_outside0 _ (fun hw => hp (by unfold Within at hw ⊢; omega)),
      hMem2_outside _ (fun hw => hp (by unfold Within at hw ⊢; omega))]
  have hMem5_nonStk : ∀ p, ¬stack e p → s5.mem p = m p := fun p hp =>
    hMem5_outside p (fun hw => hp (hSpFrameSub (off := 0) (len := 64) (by omega) p (by simpa using hw)))
  let evsP : List Event :=
    [mkEvent e.cpu inst_addi16sp_sub, mkEvent s1 inst_sdsp_48_ra, mkEvent s2 inst_sdsp_0_a0,
     mkEvent s3 inst_sdsp_8_a1, mkEvent s4 inst_sdsp_16_a2]
  have hWalk : ∀ d mEnd sEnd evsRest,
      SailDWalk e.canRead d m5 s5 mEnd sEnd evsRest →
      SailDWalk e.canRead d e.sail e.cpu mEnd sEnd (evsP ++ evsRest) := fun d mEnd sEnd evsRest hW =>
    SailDWalk.step (by decide) (by decide) hs0 h_our0 hA1'
      (SailDWalk.step (by decide) (by decide) hs1 h_our1 hA2'
        (SailDWalk.step (by decide) (by decide) hs2 h_our2 hA3'
          (SailDWalk.step (by decide) (by decide) hs3 h_our3 hA4'
            (SailDWalk.step (by decide) (by decide) hs4 h_our4 hA5' hW))))
  have hStk : ∀ ev ∈ evsP, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
    intro ev hev; simp only [evsP, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · simp [mkEvent, BitVec.sub_self]
    · simpa [mkEvent, hSp1] using hSp64_sub128
    · simpa [mkEvent, hSp2] using hSp64_sub128
    · simpa [mkEvent, hSp3] using hSp64_sub128
    · simpa [mkEvent, hSp4] using hSp64_sub128
  have hda0 : dataAccessesAt e.cpu inst_addi16sp_sub = [] := rfl
  have hda1 : dataAccessesAt s1 inst_sdsp_48_ra = [⟨true, s1.reg 2#5 + 48#64, 8⟩] := rfl
  have hda2 : dataAccessesAt s2 inst_sdsp_0_a0 = [⟨true, s2.reg 2#5, 8⟩] := rfl
  have hda3 : dataAccessesAt s3 inst_sdsp_8_a1 = [⟨true, s3.reg 2#5 + 8#64, 8⟩] := rfl
  have hda4 : dataAccessesAt s4 inst_sdsp_16_a2 = [⟨true, s4.reg 2#5 + 16#64, 8⟩] := rfl
  have hF1 := hSpSlotFilt (s1.reg 2#5) 48 (by omega) hSp1
  have hF2 := by simpa only [BitVec.add_zero] using hSpSlotFilt (s2.reg 2#5) 0 (by omega) hSp2
  have hF3 := hSpSlotFilt (s3.reg 2#5) 8 (by omega) hSp3
  have hF4 := hSpSlotFilt (s4.reg 2#5) 16 (by omega) hSp4
  have hReads : dataBytes e false evsP = [] := by
    dsimp only [evsP, dataBytes, mkEvent]; rw [hda0, hda1, hda2, hda3, hda4]; simp
  have hWrites : dataBytes e true evsP = [] := by
    dsimp only [evsP, dataBytes, mkEvent]; rw [hda0, hda1, hda2, hda3, hda4]
    simp [DataAccess.addresses, hF1, hF2, hF3, hF4]
  have hCalls : calls e evsP = [] := by
    dsimp only [evsP, calls, mkEvent, targetAt, Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]; rfl
  exact ⟨m5, s5, evsP, hWalk, hB5, hA5', rfl, hStk, hPc5, hSp5, hA0_5, hPres5,
    hMem5_val, hMem5_bal, hMem5_out, hMem5_ra, hMem5_outside, hMem5_nonStk, hReads, hWrites, hCalls⟩

set_option maxHeartbeats 2000000 in
private theorem eval_branch0 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImg0 : HasImage0 e)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) (hFork : ¬(5 ≤ a.fork.number)) :
    ∃ (fSail : SailMachine) (fCpu : CPU) (evs : List Event),
      SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs ∧
      evs.length = stepBound m a ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      HoldsU64 fCpu.mem a.out (if isPartiallyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → fCpu.mem p = m p) ∧
      dataBytes e false evs =
        (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
        (((List.range 8).map (fun k => addr (a.validator + 80) + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) ++
         ((List.range 8).map (fun k => addr a.balance + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p))) ∧
      dataBytes e true evs = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) ∧
      (∀ c ∈ calls e evs, c ∈ spec.callees) ∧
      calls e evs = ["lantern_has_eth1_withdrawal_credential"] := by
  rcases hImg0 with ⟨hTextBytes, hEntryOff, hBoardEq, hViewEq, hImgReadEq, hCR, _hExec,
    c1Base, hi1, lo1, _hRelocDesc, hC1Name, hReloc1, hPlacedEq, hC1Win, hC1Align, hC1Props, hMemInitC1⟩
  have hBoard : ScalarBoard e.sail := hBoardEq ▸ hadmBase.board
  have hView : StateAgrees e.canRead e.sail e.cpu := hViewEq ▸ hadmBase.view
  have hPlaced0 : RAMWindow e.base 76 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte0 hi1 lo1 i :=
    hPlacedEq ▸ hadmBase.placed
  rcases hPlaced0 with ⟨hPlaced76, hBase4, hMemInit0⟩
  have hBase2 : e.base.toNat % 2 = 0 := by omega
  have hC1Base2 : c1Base.toNat % 2 = 0 := by omega
  have hImgRead76 : ∀ p, Within e.base.toNat 76 p → e.canRead p 1 = true := fun p hp =>
    (hImgReadEq ▸ hadmBase.imageRead) p (by unfold image; rw [hTextBytes]; exact hp)
  have hPc0 : e.cpu.pc = e.base := by simpa [hEntryOff] using hadmBase.pc
  have hStackBound : e.bound = 128 := by simpa [spec] using hadmBase.stackBound
  have hSpRAM := hadmBase.stackRAM
  have hSpAlign := hadmBase.spAligned
  have hr2_eq : (e.cpu.reg 2 : Addr) = e.cpu.reg 2#5 := rfl
  rw [show spec.stackBound .riscv64 m a = 128 from rfl, hr2_eq] at hSpRAM
  rw [hr2_eq] at hSpAlign
  have h64le : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hSp64_nat : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
    rw [BitVec.toNat_sub_of_le h64le]; rfl
  have hSpOff_nat : ∀ k ≤ 56, (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 64 + k := by
    intro k hk; rw [BitVec.toNat_add, hSp64_nat, BitVec.toNat_ofNat,
      show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega),
      show ((e.cpu.reg 2#5).toNat - 64 + k) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + k from Nat.mod_eq_of_lt (by omega)]
  have hSp64_sub128 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 64#64)).toNat ≤ 128 := by
    have hle : e.cpu.reg 2#5 - 64#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [hSp64_nat]; omega)
    rw [BitVec.toNat_sub_of_le hle, hSp64_nat]; omega
  have hSpFrameSub : ∀ {off len : Nat}, off + len ≤ 64 →
      ∀ p, Within ((e.cpu.reg 2#5 - 64#64).toNat + off) len p → stack e p := by
    intro off len hlen p hp; unfold stack; unfold Within at hp
    rw [hr2_eq, hStackBound]; rw [hSp64_nat] at hp; omega
  have hProlMem : ∀ i < 10, e.cpu.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := fun i hi => by
    rw [hMemInit0 i (by have : bytes0.size = 76 := rfl; omega)]
    dsimp only [linkedByte0]
    have h1 : ¬(26 ≤ i ∧ i < 30) := by omega
    have h2 : ¬(30 ≤ i ∧ i < 34) := by omega
    have h3 : ¬(46 ≤ i ∧ i < 50) := by omega
    have h4 : ¬(56 ≤ i ∧ i < 60) := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
  obtain ⟨m5, s5, evsP, hWalkP, hB5, hA5', hLenP, hStkP, hPc5, hSp5, _hA0_5, hPres5,
      hMem5_val, hMem5_bal, hMem5_out, hMem5_ra, _hMem5_outside, hMem5_nonStk, hReadsP, hWritesP, hCallsP⟩ :=
    eval_prologue e m a hadmBase hEnt hCR hBoard hView hPlaced76 hBase4 hImgRead76
      (by rw [hTextBytes]; decide) hPc0 hProlMem
  have hMem0 : ∀ {s : CPU}, (∀ p, ¬stack e p → s.mem p = m p) →
      ∀ i < 76, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte0 hi1 lo1 i := by
    intro s hs i hi
    have hsz0 : bytes0.size = 76 := rfl
    have hno : ¬stack e (e.base + BitVec.ofNat 64 i) := fun hst =>
      (hadmBase.stackApart _ hst).1 (by
        unfold image Within; rw [hTextBytes, hsz0]; have hnw := hPlaced76.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hs _ hno, ← hadmBase.memory _]; exact hMemInit0 i hi
  have hWin4_0 : ∀ off, off + 2 ≤ 76 → is_aligned_vaddr (.Virtaddr (e.base + BitVec.ofNat 64 off)) 4 = true →
      RAMWindow (e.base + BitVec.ofNat 64 off) 4 := fun off hoff h => by
    by_cases h4 : off + 4 ≤ 76
    · exact hPlaced76.offset (k := off) (size := 4) h4
    · have hm4 := mod4_of_aligned4 _ h; have hnw := hPlaced76.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
      omega
  have hSpan2_0 : ∀ off, off + 2 ≤ 76 → canReadSpan e.canRead (e.base + BitVec.ofNat 64 off) 2 = true := fun off hoff => by
    apply canReadSpan_of; intro j hj; apply hImgRead76
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hPlaced76.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_0 : ∀ off, off + 2 ≤ 76 → is_aligned_vaddr (.Virtaddr (e.base + BitVec.ofNat 64 off)) 4 = true →
      canReadSpan e.canRead (e.base + BitVec.ofNat 64 off) 4 = true := fun off hoff h => by
    by_cases h4 : off + 4 ≤ 76
    · apply canReadSpan_of; intro j hj; apply hImgRead76
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hPlaced76.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    · have hm4 := mod4_of_aligned4 _ h; have hnw := hPlaced76.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hm4
      omega
  -- Step 5: +10 lui t0, 0x1dd (0x001dd2b7)
  have hw32_5 : readValue s5.mem s5.pc 4 = 0x001dd2b7#32 := by
    rw [show s5.pc = e.base + BitVec.ofNat 64 10 from hPc5,
      read32_linked0 s5 e.base hi1 lo1 10 (by decide) (hMem0 hMem5_nonStk)]
    simp [linkedByte0]; decide
  have hnrvc_5 : isRVC (readValue s5.mem s5.pc 2) = false := by
    rw [show s5.pc = e.base + BitVec.ofNat 64 10 from hPc5,
      read16_linked0 s5 e.base hi1 lo1 10 (by decide) (hMem0 hMem5_nonStk)]
    simp [linkedByte0]; decide
  obtain ⟨m6, hs5, hB6, hA6⟩ :=
    step_base_gpr m5 s5 e.base 76 10 (by decide) (by decide) 0x001dd2b7#32 inst_lui_t0 5#5
      (((0x1dd#20 : BitVec 20) +++ 0#12).signExtend 64)
      (dec_lui_t0 m5 hB5) hw32_5 hnrvc_5
      (exec_UTYPE_LUI (setNextPC m5 (cpuAdvance s5 4).pc) 0x1dd#20 5#5) rfl
      hB5 hA5' hPlaced76 hBase2 hImgRead76 hPc5
  obtain ⟨s6, h_our5⟩ : ∃ s6, s6 = cpuStep s5 inst_lui_t0 := ⟨_, rfl⟩
  have hA6' : StateAgrees e.canRead m6 s6 := by rwa [← h_our5] at hA6
  have hs6_def : s6 = cpuPut (cpuAdvance s5 4) 5#5 (((0x1dd#20 : BitVec 20) +++ 0#12).signExtend 64) := by
    rw [h_our5]; rfl
  have hPc6 : s6.pc = e.base + BitVec.ofNat 64 14 := by rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hPc5, BitVec.add_assoc]; rfl
  have hSp6 : s6.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp5
  have hT0_6 : s6.reg 5#5 = ((0x1dd#20 : BitVec 20) +++ 0#12).signExtend 64 := by rw [hs6_def, cpuPut_reg]; rfl
  have hMem6_eq : s6.mem = s5.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk6 : ∀ p, ¬stack e p → s6.mem p = m p := fun p hp => hMem6_eq ▸ hMem5_nonStk p hp
  -- Step 6: +14 addi t0, t0, -0x29b (0xd6528293)
  have hw32_6 : readValue s6.mem s6.pc 4 = 0xd6528293#32 := by
    rw [hPc6, read32_linked0 s6 e.base hi1 lo1 14 (by decide) (hMem0 hNonStk6)]
    simp [linkedByte0]; decide
  have hnrvc_6 : isRVC (readValue s6.mem s6.pc 2) = false := by
    rw [hPc6, read16_linked0 s6 e.base hi1 lo1 14 (by decide) (hMem0 hNonStk6)]
    simp [linkedByte0]; decide
  obtain ⟨m7, hs6, hB7, hA7⟩ :=
    step_base_gpr m6 s6 e.base 76 14 (by decide) (by decide) 0xd6528293#32 inst_addi_t0 5#5
      (s6.reg 5#5 + (0xd65#12 : BitVec 12).signExtend 64)
      (dec_addi_t0 m6 hB6) hw32_6 hnrvc_6
      (exec_ITYPE (setNextPC m6 (cpuAdvance s6 4).pc) s6 (hA6'.regs.next _) 0xd65#12 5#5 5#5 .ADDI) rfl
      hB6 hA6' hPlaced76 hBase2 hImgRead76 hPc6
  obtain ⟨s7, h_our6⟩ : ∃ s7, s7 = cpuStep s6 inst_addi_t0 := ⟨_, rfl⟩
  have hA7' : StateAgrees e.canRead m7 s7 := by rwa [← h_our6] at hA7
  have hs7_def : s7 = cpuPut (cpuAdvance s6 4) 5#5 (s6.reg 5#5 + (0xd65#12 : BitVec 12).signExtend 64) := by
    rw [h_our6]; rfl
  have hPc7 : s7.pc = e.base + BitVec.ofNat 64 18 := by rw [hs7_def, cpuPut_pc, cpuAdvance_pc, hPc6, BitVec.add_assoc]; rfl
  have hSp7 : s7.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp6
  have hT0_7 : s7.reg 5#5 = 0x1dcd65#64 := by
    rw [hs7_def, cpuPut_reg]; simp only [show (5#5 = 0) = False from by decide, ↓reduceIte, hT0_6]
    exact signExtend_20_12
  have hMem7_eq : s7.mem = s5.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem, hMem6_eq]
  have hNonStk7 : ∀ p, ¬stack e p → s7.mem p = m p := fun p hp => hMem7_eq ▸ hMem5_nonStk p hp
  -- Step 7: +18 c.slli t0, 14 (0x02ba)
  have hw16_7 : readValue s7.mem s7.pc 2 = 0x02ba#16 := by
    rw [hPc7, read16_linked0 s7 e.base hi1 lo1 18 (by decide) (hMem0 hNonStk7)]
    simp [linkedByte0]; decide
  obtain ⟨m8, hs7, hB8, hA8⟩ :=
    step_c_slli_gen m7 s7 e.base 76 18 (by decide) (by decide) 14#6 0x02ba#16 inst_slli_t0 5#5
      (dec_slli_t0 m7 hB7) hw16_7 (by decide) rfl rfl
      hB7 hA7' hPlaced76 hBase2 (by rw [hPc7]; exact hSpan2_0 18 (by decide))
      (by rw [hPc7]; exact hWin4_0 18 (by decide)) (by rw [hPc7]; exact hSpan4_0 18 (by decide)) hPc7
  obtain ⟨s8, h_our7⟩ : ∃ s8, s8 = cpuStep s7 inst_slli_t0 := ⟨_, rfl⟩
  have hA8' : StateAgrees e.canRead m8 s8 := by rwa [← h_our7] at hA8
  have hs8_def : s8 = cpuPut (cpuAdvance s7 2) 5#5 (s7.reg 5#5 <<< 14) := by rw [h_our7]; rfl
  have hPc8 : s8.pc = e.base + BitVec.ofNat 64 20 := by rw [hs8_def, cpuPut_pc, cpuAdvance_pc, hPc7, BitVec.add_assoc]; rfl
  have hSp8 : s8.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs8_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp7
  have hT0_8 : s8.reg 5#5 = 32000000000#64 := by
    rw [hs8_def, cpuPut_reg]; simp only [show (5#5 = 0) = False from by decide, ↓reduceIte, hT0_7]
    exact val_noncomp_shift
  have hMem8_eq : s8.mem = s5.mem := by rw [hs8_def, cpuPut_mem, cpuAdvance_mem, hMem7_eq]
  have hNonStk8 : ∀ p, ¬stack e p → s8.mem p = m p := fun p hp => hMem8_eq ▸ hMem5_nonStk p hp
  -- Step 8: +20 c.sdsp t0, 24(sp) (0xec16)
  have hWin24 : RAMWindow (s8.reg 2#5 + (24#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl, hSp8]
    unfold RAMWindow; rw [hSpOff_nat 24 (by omega)]; omega
  have hAlign24 : (s8.reg 2#5 + (24#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl, hSp8, hSpOff_nat 24 (by omega)]; omega
  have hw16_8 : readValue s8.mem s8.pc 2 = 0xec16#16 := by
    rw [hPc8, read16_linked0 s8 e.base hi1 lo1 20 (by decide) (hMem0 hNonStk8)]
    simp [linkedByte0]; decide
  have hcpu8 : cpuStep s8 inst_sdsp_24_t0 =
      { cpuAdvance s8 2 with mem := store64Mem s8.mem (s8.reg 2#5 + (24#12 : BitVec 12).signExtend 64) (s8.reg 5#5) } := by
    simp [cpuStep, show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl]
  obtain ⟨m9, hs8, hB9, hA9⟩ :=
    step_c_sdsp_gen m8 s8 e.base 76 20 (by decide) (by decide) 0xec16#16 inst_sdsp_24_t0 5#5 24#12
      (dec_sdsp_24_t0 m8 hB8) hw16_8 (by decide) rfl hcpu8
      hB8 hA8' hPlaced76 hBase2 (by rw [hPc8]; exact hSpan2_0 20 (by decide))
      (by rw [hPc8]; exact hWin4_0 20 (by decide)) (by rw [hPc8]; exact hSpan4_0 20 (by decide))
      hPc8 hWin24 hAlign24
  obtain ⟨s9, h_our8⟩ : ∃ s9, s9 = cpuStep s8 inst_sdsp_24_t0 := ⟨_, rfl⟩
  have hA9' : StateAgrees e.canRead m9 s9 := by rwa [← h_our8] at hA9
  have hs9_def : s9 = { cpuAdvance s8 2 with mem := store64Mem s8.mem (s8.reg 2#5 + 24#64) (s8.reg 5#5) } := by
    rw [h_our8]; rfl
  have hPc9 : s9.pc = e.base + BitVec.ofNat 64 22 := by rw [hs9_def, cpuAdvance_pc, hPc8, BitVec.add_assoc]; rfl
  have hSp9 : s9.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs9_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hSp8
  have hFit24 : Fits (e.cpu.reg 2#5 - 64#64 + 24#64).toNat 8 := by unfold Fits; rw [hSpOff_nat 24 (by omega)]; omega
  have hAddr24 : e.cpu.reg 2#5 - 64#64 + 24#64 = addr (e.cpu.reg 2#5 - 64#64 + 24#64).toNat :=
    (BitVec.eq_of_toNat_eq (by dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])).symm
  have hMem9_max : HoldsU64 s9.mem (e.cpu.reg 2#5 - 64#64 + 24#64).toNat (maxEffVal m a) := by
    have hmax : maxEffVal m a = 32000000000 := by simp [maxEffVal, hFork]
    rw [hmax, hs9_def]; dsimp only; rw [hSp8, hT0_8, hAddr24]
    refine ⟨by decide, ?_⟩
    simpa using SailData.Mem.u64At_store64Mem s8.mem (e.cpu.reg 2#5 - 64#64 + 24#64).toNat 32000000000#64 hFit24
  have hMem9_outside24 : ∀ p, ¬Within (e.cpu.reg 2#5 - 64#64 + 24#64).toNat 8 p → s9.mem p = s5.mem p := fun p hp => by
    rw [hs9_def]; dsimp only [store64Mem]; rw [hSp8, hAddr24, SailData.Mem.store64Mem_outside _ _ _ hFit24 p hp, hMem8_eq]
  have hMem9_nonStk : ∀ p, ¬stack e p → s9.mem p = m p := fun p hp => by
    rw [hMem9_outside24 _ (fun hw => hp (hSpFrameSub (off := 24) (len := 8) (by omega) _ (by
      unfold Within at hw ⊢; rw [hSpOff_nat 24 (by omega)] at hw; rw [hSp64_nat]; omega)))]
    exact hMem5_nonStk p hp
  -- Step 9: +22 c.ldsp a0, 0(sp) (0x6502)
  have hWinSp0 : RAMWindow (s9.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp9]
    unfold RAMWindow; rw [hSp64_nat]; omega
  have hAlignSp0 : (s9.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp9, hSp64_nat]; omega
  have hSpanSp0 : canReadSpan e.canRead (s9.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSp9]
    apply canReadSpan_of; intro j hj
    exact (hadmBase.stackPerm _ (hSpFrameSub (off := 0) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + j from Nat.mod_eq_of_lt (by omega)]; omega))).1
  have hw16_9 : readValue s9.mem s9.pc 2 = 0x6502#16 := by
    rw [hPc9, read16_linked0 s9 e.base hi1 lo1 22 (by decide) (hMem0 hMem9_nonStk)]
    simp [linkedByte0]; decide
  have hcpu9 : cpuStep s9 inst_ldsp_0_a0 = cpuPut (cpuAdvance s9 2) 10#5 (read64Mem s9.mem (s9.reg 2#5 + (0#12 : BitVec 12).signExtend 64)) := by
    simp [cpuStep, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m10, hs9, hB10, hA10⟩ :=
    step_c_ldsp_gen m9 s9 e.base 76 22 (by decide) (by decide) 0x6502#16 inst_ldsp_0_a0 10#5 0#12
      (dec_ldsp_0_a0 m9 hB9) hw16_9 (by decide) rfl hcpu9
      hB9 hA9' hPlaced76 hBase2 (by rw [hPc9]; exact hSpan2_0 22 (by decide))
      (by rw [hPc9]; exact hWin4_0 22 (by decide)) (by rw [hPc9]; exact hSpan4_0 22 (by decide))
      hPc9 hWinSp0 hAlignSp0 hSpanSp0
  obtain ⟨s10, h_our9⟩ : ∃ s10, s10 = cpuStep s9 inst_ldsp_0_a0 := ⟨_, rfl⟩
  have hA10' : StateAgrees e.canRead m10 s10 := by rwa [← h_our9] at hA10
  have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 10#5 (read64Mem s9.mem (s9.reg 2#5)) := by rw [h_our9]; rfl
  have hPc10 : s10.pc = e.base + BitVec.ofNat 64 24 := by rw [hs10_def, cpuPut_pc, cpuAdvance_pc, hPc9, BitVec.add_assoc]; rfl
  have hSp10 : s10.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp9
  have hA0_10 : s10.reg 10#5 = addr a.validator := by
    rw [hs10_def, cpuPut_reg]; simp only [show (10#5 = 0) = False from by decide, ↓reduceIte, hSp9]
    exact read64Mem_of_bytes (fun j hj => by
      rw [hMem9_outside24 _ (fun hw => by
        unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSp64_nat, hSpOff_nat 24 (by omega), BitVec.toNat_ofNat,
          show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
          show ((e.cpu.reg 2#5).toNat - 64 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + j from Nat.mod_eq_of_lt (by omega)] at hw
        omega)]
      exact hMem5_val j hj)
  have hMem10_eq : s10.mem = s9.mem := by rw [hs10_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk10 : ∀ p, ¬stack e p → s10.mem p = m p := fun p hp => hMem10_eq ▸ hMem9_nonStk p hp
  -- Step 10: +24 c.addi4spn a1, sp, 32 (0x100c)
  let tmpCred : Nat := (e.cpu.reg 2#5).toNat - 32
  have htmpCred_fit : Fits tmpCred 8 := by unfold Fits; dsimp only [tmpCred]; omega
  have htmpCred_align : tmpCred % 8 = 0 := by dsimp only [tmpCred]; omega
  have htmpCred_addr : addr tmpCred = e.cpu.reg 2#5 - 64#64 + 32#64 := by
    apply BitVec.eq_of_toNat_eq; dsimp only [addr]
    rw [BitVec.toNat_ofNat, hSpOff_nat 32 (by omega), Nat.mod_eq_of_lt (by dsimp only [tmpCred]; omega)]
    dsimp only [tmpCred]; omega
  have htmpCred_sub : ∀ p, Within tmpCred 8 p → stack e p := fun p hp =>
    hSpFrameSub (off := 32) (len := 8) (by omega) p (by
      unfold Within at hp ⊢; rw [hSp64_nat]; dsimp only [tmpCred] at hp; omega)
  have htmpCred_apartVal : Apart tmpCred 8 a.validator 128 := by
    by_cases h1 : tmpCred + 8 ≤ a.validator
    · exact Or.inl h1
    · by_cases h2 : a.validator + 128 ≤ tmpCred
      · exact Or.inr h2
      · exfalso
        let overlap := max tmpCred a.validator
        have hov_t : Within tmpCred 8 (addr overlap) := by
          unfold Within; dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htmpCred_fit; omega)]
          dsimp only [overlap]; omega
        have hov_v : Within a.validator 128 (addr overlap) := by
          unfold Within; have hvf := hEnt.2.2.1; unfold Fits at hvf
          dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [overlap]; omega)]
          dsimp only [overlap]; omega
        exact (hadmBase.stackApart _ (htmpCred_sub _ hov_t)).2.1 (Or.inl hov_v)
  have hw16_10 : readValue s10.mem s10.pc 2 = 0x100c#16 := by
    rw [hPc10, read16_linked0 s10 e.base hi1 lo1 24 (by decide) (hMem0 hNonStk10)]
    simp [linkedByte0]; decide
  have hexec10 : (executeSupported (.Make_instruction_I (.ITYPE (32#12, .Regidx 2#5, .Regidx 11#5, .ADDI)))).run
      (setNextPC m10 (cpuAdvance s10 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m10 (cpuAdvance s10 2).pc) 11#5 (s10.reg 2#5 + 32#64)) := by
    have h := exec_ITYPE (setNextPC m10 (cpuAdvance s10 2).pc) s10 (hA10'.regs.next _) 32#12 2#5 11#5 .ADDI
    dsimp only at h; simpa [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl] using h
  obtain ⟨m11, hs10, hB11, hA11⟩ :=
    step_c_gpr_expanded m10 s10 e.base 76 24 (by decide) (by decide) 0x100c#16 inst_addi4spn_32
      (.Make_instruction_I (.ITYPE (32#12, .Regidx 2#5, .Regidx 11#5, .ADDI)))
      11#5 (s10.reg 2#5 + 32#64) (dec_addi4spn_32 m10 hB10) hw16_10 (by decide) rfl hexec10 rfl
      hB10 hA10' hPlaced76 hBase2 (by rw [hPc10]; exact hSpan2_0 24 (by decide))
      (by rw [hPc10]; exact hWin4_0 24 (by decide)) (by rw [hPc10]; exact hSpan4_0 24 (by decide)) hPc10
  obtain ⟨s11, h_our10⟩ : ∃ s11, s11 = cpuStep s10 inst_addi4spn_32 := ⟨_, rfl⟩
  have hA11' : StateAgrees e.canRead m11 s11 := by rwa [← h_our10] at hA11
  have hs11_def : s11 = cpuPut (cpuAdvance s10 2) 11#5 (s10.reg 2#5 + 32#64) := by rw [h_our10]; rfl
  have hPc11 : s11.pc = e.base + BitVec.ofNat 64 26 := by rw [hs11_def, cpuPut_pc, cpuAdvance_pc, hPc10, BitVec.add_assoc]; rfl
  have hSp11 : s11.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp10
  have hA0_11 : s11.reg 10#5 = addr a.validator := by rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_10
  have hA1_11 : s11.reg 11#5 = addr tmpCred := by
    rw [hs11_def, cpuPut_reg]; simp only [show (11#5 = 0) = False from by decide, ↓reduceIte, hSp10, htmpCred_addr]
  have hMem11_eq : s11.mem = s9.mem := by rw [hs11_def, cpuPut_mem, cpuAdvance_mem, hMem10_eq]
  have hNonStk11 : ∀ p, ¬stack e p → s11.mem p = m p := fun p hp => hMem11_eq ▸ hMem9_nonStk p hp
  -- Step 11: +26 auipc ra, hi1
  have hw32_11 : readValue s11.mem s11.pc 4 = auipcWord hi1 := by
    rw [hPc11, read32_linked0 s11 e.base hi1 lo1 26 (by decide) (hMem0 hNonStk11)]
    simp [linkedByte0]; exact word32_bytes_roundtrip (auipcWord hi1)
  have hnrvc_11 : isRVC (readValue s11.mem s11.pc 2) = false := by
    rw [hPc11, read16_linked0 s11 e.base hi1 lo1 26 (by decide) (hMem0 hNonStk11)]
    simp [linkedByte0]; exact isRVC_of_low3 _ _ (auipc_low_mod4 hi1)
  obtain ⟨m12, hs11, hB12, hA12⟩ :=
    step_auipc_gen m11 s11 e.base 76 26 (by decide) (by decide) hi1 hw32_11 hnrvc_11
      hB11 hA11' hPlaced76 hBase2 hImgRead76 hPc11
  obtain ⟨s12, h_our11⟩ : ∃ s12, s12 = cpuStep s11 (inst_auipc hi1) := ⟨_, rfl⟩
  have hA12' : StateAgrees e.canRead m12 s12 := by rwa [← h_our11] at hA12
  have hs12_def : s12 = cpuPut (cpuAdvance s11 4) 1#5 (s11.pc + (hi1 +++ 0#12).signExtend 64) := by
    rw [h_our11]; exact cpuStep_auipc s11 hi1
  have hPc12 : s12.pc = e.base + BitVec.ofNat 64 30 := by rw [hs12_def, cpuPut_pc, cpuAdvance_pc, hPc11, BitVec.add_assoc]; rfl
  have hSp12 : s12.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp11
  have hA0_12 : s12.reg 10#5 = addr a.validator := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_11
  have hA1_12 : s12.reg 11#5 = addr tmpCred := by rw [hs12_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_11
  have hRa12_add : s12.reg 1#5 + lo1.signExtend 64 = c1Base := by
    rw [hs12_def, cpuPut_reg]; simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, hPc11]
    rw [signExtend_auipc_shift hi1]; exact hReloc1
  have hTarget12Mod : (s12.reg 1#5 + lo1.signExtend 64).toNat % 2 = 0 := by rw [hRa12_add]; exact hC1Base2
  have hMem12_eq : s12.mem = s9.mem := by rw [hs12_def, cpuPut_mem, cpuAdvance_mem, hMem11_eq]
  have hNonStk12 : ∀ p, ¬stack e p → s12.mem p = m p := fun p hp => hMem12_eq ▸ hMem9_nonStk p hp
  -- Step 12: +30 jalr ra, lo1(ra) -> c1Base
  have hw32_12 : readValue s12.mem s12.pc 4 = jalrWord lo1 := by
    rw [hPc12, read32_linked0 s12 e.base hi1 lo1 30 (by decide) (hMem0 hNonStk12)]
    simp [linkedByte0]; exact word32_bytes_roundtrip (jalrWord lo1)
  have hnrvc_12 : isRVC (readValue s12.mem s12.pc 2) = false := by
    rw [hPc12, read16_linked0 s12 e.base hi1 lo1 30 (by decide) (hMem0 hNonStk12)]
    simp [linkedByte0]; exact isRVC_of_low3 _ _ (jalr_low_mod4 lo1)
  obtain ⟨m13, hs12, hB13, hA13⟩ :=
    step_jalr_gen m12 s12 e.base 76 30 (by decide) (by decide) lo1 hw32_12 hnrvc_12
      hB12 hA12' hPlaced76 hBase2 hImgRead76 hPc12 hTarget12Mod
  obtain ⟨s13, h_our12⟩ : ∃ s13, s13 = cpuStep s12 (inst_jalr lo1) := ⟨_, rfl⟩
  have hA13' : StateAgrees e.canRead m13 s13 := by rwa [← h_our12] at hA13
  have hs13_def : s13 = { cpuPut s12 1#5 (cpuAdvance s12 4).pc with pc := Sail.BitVec.update (s12.reg 1#5 + lo1.signExtend 64) 0 0#1 } := by
    rw [h_our12]; exact cpuStep_jalr s12 lo1
  have hPc13 : s13.pc = c1Base := by rw [hs13_def]; dsimp only; rw [sail_update_even _ hTarget12Mod, hRa12_add]
  have hRa13 : s13.reg 1#5 = e.base + BitVec.ofNat 64 34 := by
    rw [hs13_def, cpu_with_pc_reg, cpuPut_reg, cpuAdvance_pc, hPc12]
    simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, BitVec.add_assoc]; rfl
  have hRa13Mod : (s13.reg 1#5).toNat % 2 = 0 := by
    have hBaseMax : e.base.toNat + 76 ≤ 0x100000000 := hPlaced76.2
    rw [hRa13, BitVec.toNat_add, BitVec.toNat_ofNat, show (34 : Nat) % 2 ^ 64 = 34 from by decide,
      Nat.mod_eq_of_lt (by omega : e.base.toNat + 34 < 2 ^ 64)]; omega
  have hSp13 : s13.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs13_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hSp12
  have hA0_13 : s13.reg 10#5 = addr a.validator := by rw [hs13_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA0_12
  have hA1_13 : s13.reg 11#5 = addr tmpCred := by rw [hs13_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA1_12
  have hMem13_eq : s13.mem = s9.mem := by rw [hs13_def, cpu_with_pc_mem, cpuPut_mem, hMem12_eq]
  have hNonStk13 : ∀ p, ¬stack e p → s13.mem p = m p := fun p hp => hMem13_eq ▸ hMem9_nonStk p hp
  have hPres13 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr h2
    obtain ⟨hn0, hn1, hn5, _, _, hn10, hn11, _, _⟩ := lp64d_preserved_ne r hr h2
    rw [hs13_def, cpu_with_pc_reg, cpuPut_reg_ne _ hn0 hn1,
      hs12_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg,
      hs11_def, cpuPut_reg_ne _ hn0 hn11, cpuAdvance_reg,
      hs10_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg,
      hs9_def, cpu_with_mem_reg, cpuAdvance_reg,
      hs8_def, cpuPut_reg_ne _ hn0 hn5, cpuAdvance_reg,
      hs7_def, cpuPut_reg_ne _ hn0 hn5, cpuAdvance_reg,
      hs6_def, cpuPut_reg_ne _ hn0 hn5, cpuAdvance_reg]
    exact hPres5 r hr h2
  -- Phase C1
  obtain ⟨fC1Sail, fC1Cpu, evsC1, hWalkC1, _hWalkC1_ex, hBC1, hAC1, hLenC1, hStkC1,
      hPcC1, hSpC1, _hA0C1, hPresC1, hOutC1, hUnchC1, hNonStkC1, hReadsC1, hWritesC1, hCallsC1⟩ :=
    eval_c1_phase e m a hadmBase hEnt c1Base (e.base + BitVec.ofNat 64 34) tmpCred
      hCR hC1Name hC1Win hC1Align hC1Props hMemInitC1 htmpCred_sub htmpCred_align htmpCred_fit htmpCred_apartVal hStackBound
      m13 s13 hB13 hA13' hPc13 hRa13 (by rw [← hRa13]; exact hRa13Mod)
      (by rw [hSp13]; exact hSp64_sub128)
      (by rw [hSp13, hSp64_nat]; omega)
      (by rw [hSp13, hSp64_nat]; omega)
      hA0_13 hA1_13 hNonStk13
  have hMemC1_val : ∀ j < 8, fC1Cpu.mem (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8 := fun j hj => by
    have hnot : ¬Within tmpCred 8 (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j) := fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + j from Nat.mod_eq_of_lt (by omega)] at hw
      dsimp only [tmpCred] at hw; omega
    rw [hUnchC1 _ hnot, hMem13_eq, hMem9_outside24 _ (fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSp64_nat, hSpOff_nat 24 (by omega), BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + j from Nat.mod_eq_of_lt (by omega)] at hw
      omega)]
    exact hMem5_val j hj
  have hMemC1_bal : ∀ j < 8, fC1Cpu.mem (e.cpu.reg 2#5 - 64#64 + 8#64 + BitVec.ofNat 64 j) = (addr a.balance).extractLsb' (8 * j) 8 := fun j hj => by
    have hnot : ¬Within tmpCred 8 (e.cpu.reg 2#5 - 64#64 + 8#64 + BitVec.ofNat 64 j) := fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat 8 (by omega), BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + 8 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + 8 + j from Nat.mod_eq_of_lt (by omega)] at hw
      dsimp only [tmpCred] at hw; omega
    rw [hUnchC1 _ hnot, hMem13_eq, hMem9_outside24 _ (fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat 8 (by omega), hSpOff_nat 24 (by omega), BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + 8 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + 8 + j from Nat.mod_eq_of_lt (by omega)] at hw
      omega)]
    exact hMem5_bal j hj
  have hMemC1_out : ∀ j < 8, fC1Cpu.mem (e.cpu.reg 2#5 - 64#64 + 16#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8 := fun j hj => by
    have hnot : ¬Within tmpCred 8 (e.cpu.reg 2#5 - 64#64 + 16#64 + BitVec.ofNat 64 j) := fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat 16 (by omega), BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + 16 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + 16 + j from Nat.mod_eq_of_lt (by omega)] at hw
      dsimp only [tmpCred] at hw; omega
    rw [hUnchC1 _ hnot, hMem13_eq, hMem9_outside24 _ (fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat 16 (by omega), hSpOff_nat 24 (by omega), BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + 16 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + 16 + j from Nat.mod_eq_of_lt (by omega)] at hw
      omega)]
    exact hMem5_out j hj
  have hMemC1_max : HoldsU64 fC1Cpu.mem (e.cpu.reg 2#5 - 64#64 + 24#64).toNat (maxEffVal m a) := by
    refine ⟨hMem9_max.1, ?_⟩
    have hagree : ∀ j < 8, fC1Cpu.mem (addr ((e.cpu.reg 2#5 - 64#64 + 24#64).toNat + j)) =
        s9.mem (addr ((e.cpu.reg 2#5 - 64#64 + 24#64).toNat + j)) := fun j hj => by
      have hnot : ¬Within tmpCred 8 (addr ((e.cpu.reg 2#5 - 64#64 + 24#64).toNat + j)) := fun hw => by
        unfold Within at hw; dsimp only [addr] at hw; rw [BitVec.toNat_ofNat, hSpOff_nat 24 (by omega),
          Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 64 + 24 + j < 2 ^ 64)] at hw
        dsimp only [tmpCred] at hw; omega
      rw [hUnchC1 _ hnot, hMem13_eq]
    rw [u64At_eq_of_mem_agree hagree]; exact hMem9_max.2
  have hMemC1_cred : HoldsU64 fC1Cpu.mem (e.cpu.reg 2#5 - 64#64 + 32#64).toNat (if credFlag m a then 1 else 0) := by
    have hcf : credFlag m a = HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ := by
      simp [credFlag, hFork]
    rw [hcf, show (e.cpu.reg 2#5 - 64#64 + 32#64).toNat = tmpCred by rw [hSpOff_nat 32 (by omega)]; dsimp only [tmpCred]; omega]
    exact hOutC1
  have hMemC1_ra : ∀ j < 8, fC1Cpu.mem (e.cpu.reg 2#5 - 64#64 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := fun j hj => by
    have hnot : ¬Within tmpCred 8 (e.cpu.reg 2#5 - 64#64 + 48#64 + BitVec.ofNat 64 j) := fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat 48 (by omega), BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + 48 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + 48 + j from Nat.mod_eq_of_lt (by omega)] at hw
      dsimp only [tmpCred] at hw; omega
    rw [hUnchC1 _ hnot, hMem13_eq, hMem9_outside24 _ (fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat 48 (by omega), hSpOff_nat 24 (by omega), BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + 48 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + 48 + j from Nat.mod_eq_of_lt (by omega)] at hw
      omega)]
    exact hMem5_ra j hj
  have hTailNoOut0 : ∀ i < 42, ¬Within a.out 8 (e.base + BitVec.ofNat 64 (34 + i)) := fun i hi hwo => by
    have hsz0 : bytes0.size = 76 := rfl
    apply hadmBase.dataApart _ hwo
    unfold image Within; rw [hTextBytes, hsz0]; have hnw := hPlaced76.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 34 + i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hMemC1_tail : ∀ i < 42, fC1Cpu.mem (e.base + BitVec.ofNat 64 (34 + i)) = tailByte i := fun i hi => by
    rw [hMem0 hNonStkC1 (34 + i) (by omega), linkedByte0_tail hi1 lo1 i hi]
  -- Tail Phase (tailOff = 34)
  obtain ⟨fSail, fCpu, evsT, hWalkT, hLenT, hStkT, hPcT, hA0T, hPresT, hOutT, hUnchT, hReadsT, hWritesT, hCallsT⟩ :=
    eval_tail e m a hadmBase hEnt 34 (by decide) (by decide) hCR hPlaced76 hBase4 hImgRead76 hTailNoOut0
      fC1Sail fC1Cpu hBC1 hAC1 hPcC1 (by rw [hSpC1]; exact hSp13)
      (fun r hr h2 => by rw [hPresC1 r hr]; exact hPres13 r hr h2)
      hMemC1_val hMemC1_bal hMemC1_out hMemC1_max hMemC1_cred hMemC1_ra hNonStkC1 hMemC1_tail
  let evsMid : List Event :=
    [mkEvent s5 inst_lui_t0, mkEvent s6 inst_addi_t0, mkEvent s7 inst_slli_t0, mkEvent s8 inst_sdsp_24_t0,
     mkEvent s9 inst_ldsp_0_a0, mkEvent s10 inst_addi4spn_32, mkEvent s11 (inst_auipc hi1), mkEvent s12 (inst_jalr lo1)]
  let evs := evsP ++ evsMid ++ evsC1 ++ evsT
  have hWalkC1T : SailDWalk e.canRead 1 m13 s13 fSail fCpu (evsC1 ++ evsT) := hWalkC1 0 fSail fCpu evsT hWalkT
  have hWalkMid : SailDWalk e.canRead 0 m5 s5 fSail fCpu (evsMid ++ (evsC1 ++ evsT)) :=
    SailDWalk.step (by decide) (by decide) hs5 h_our5 hA6'
      (SailDWalk.step (by decide) (by decide) hs6 h_our6 hA7'
        (SailDWalk.step (by decide) (by decide) hs7 h_our7 hA8'
          (SailDWalk.step (by decide) (by decide) hs8 h_our8 hA9'
            (SailDWalk.step (by decide) (by decide) hs9 h_our9 hA10'
              (SailDWalk.step (by decide) (by decide) hs10 h_our10 hA11'
                (SailDWalk.step rfl rfl hs11 h_our11 hA12'
                  (SailDWalk.call rfl hs12 h_our12 hA13' hWalkC1T)))))))
  have hWalk : SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs := by
    simpa only [evs, List.append_assoc] using hWalkP 0 fSail fCpu (evsMid ++ (evsC1 ++ evsT)) hWalkMid
  have hLen : evs.length = stepBound m a := by
    simp only [evs, evsMid, List.length_append, hLenP, List.length_cons, List.length_nil, hLenC1, hLenT,
      stepBound, hFork, ↓reduceIte]; omega
  have hStk : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
    intro ev hev; simp only [evs, List.mem_append] at hev
    rcases hev with ((hp | hmid) | hc1) | ht
    · exact hStkP ev hp
    · simp only [evsMid, List.mem_cons, List.not_mem_nil, or_false] at hmid
      rcases hmid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [mkEvent, hSp5] using hSp64_sub128
      · simpa [mkEvent, hSp6] using hSp64_sub128
      · simpa [mkEvent, hSp7] using hSp64_sub128
      · simpa [mkEvent, hSp8] using hSp64_sub128
      · simpa [mkEvent, hSp9] using hSp64_sub128
      · simpa [mkEvent, hSp10] using hSp64_sub128
      · simpa [mkEvent, hSp11] using hSp64_sub128
      · simpa [mkEvent, hSp12] using hSp64_sub128
    · exact hStkC1 ev hc1
    · exact hStkT ev ht
  have hdaM0 : dataAccessesAt s5 inst_lui_t0 = [] := rfl
  have hdaM1 : dataAccessesAt s6 inst_addi_t0 = [] := rfl
  have hdaM2 : dataAccessesAt s7 inst_slli_t0 = [] := rfl
  have hdaM3 : dataAccessesAt s8 inst_sdsp_24_t0 = [⟨true, s8.reg 2#5 + 24#64, 8⟩] := rfl
  have hdaM4 : dataAccessesAt s9 inst_ldsp_0_a0 = [⟨false, s9.reg 2#5, 8⟩] := rfl
  have hdaM5 : dataAccessesAt s10 inst_addi4spn_32 = [] := rfl
  have hdaM6 : dataAccessesAt s11 (inst_auipc hi1) = [] := rfl
  have hdaM7 : dataAccessesAt s12 (inst_jalr lo1) = [] := rfl
  have hFM3 : ((List.range 8).map (fun j => s8.reg 2#5 + 24#64 + BitVec.ofNat 64 j)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩
    have hstk : stack e (s8.reg 2#5 + 24#64 + BitVec.ofNat 64 j) := hSpFrameSub (off := 24) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSp8, hSpOff_nat 24 (by omega), hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + 24 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + 24 + j from Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hstk]
  have hFM4 : ((List.range 8).map (fun j => s9.reg 2#5 + BitVec.ofNat 64 j)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩
    have hstk : stack e (s9.reg 2#5 + BitVec.ofNat 64 j) := hSpFrameSub (off := 0) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSp9, hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + j from Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hstk]
  have hReadsMid : dataBytes e false evsMid = [] := by
    dsimp only [evsMid, dataBytes, mkEvent]; rw [hdaM0, hdaM1, hdaM2, hdaM3, hdaM4, hdaM5, hdaM6, hdaM7]
    simp [DataAccess.addresses, hFM4]
  have hWritesMid : dataBytes e true evsMid = [] := by
    dsimp only [evsMid, dataBytes, mkEvent]; rw [hdaM0, hdaM1, hdaM2, hdaM3, hdaM4, hdaM5, hdaM6, hdaM7]
    simp [DataAccess.addresses, hFM3]
  have hTarget12 : targetAt s12 (inst_jalr lo1) = some c1Base := by
    change some (Sail.BitVec.update (s12.reg 1#5 + lo1.signExtend 64) 0 0#1) = some c1Base
    rw [sail_update_even _ hTarget12Mod, hRa12_add]
  have hCallsMid : calls e evsMid = ["lantern_has_eth1_withdrawal_credential"] := by
    dsimp only [evsMid, calls, mkEvent]
    have ht0 : targetAt s5 inst_lui_t0 = none := rfl
    have ht1 : targetAt s6 inst_addi_t0 = none := rfl
    have ht2 : targetAt s7 inst_slli_t0 = none := rfl
    have ht3 : targetAt s8 inst_sdsp_24_t0 = none := rfl
    have ht4 : targetAt s9 inst_ldsp_0_a0 = none := rfl
    have ht5 : targetAt s10 inst_addi4spn_32 = none := rfl
    have ht6 : targetAt s11 (inst_auipc hi1) = none := rfl
    simp [ht0, ht1, ht2, ht3, ht4, ht5, ht6, hTarget12, hC1Name]
  have hReads : dataBytes e false evs =
      (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
      (((List.range 8).map (fun k => addr (a.validator + 80) + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) ++
       ((List.range 8).map (fun k => addr a.balance + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p))) := by
    simp only [evs, dataBytes_append, hReadsP, hReadsMid, hReadsC1, hReadsT, List.nil_append]
  have hWrites : dataBytes e true evs = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) := by
    simp only [evs, dataBytes_append, hWritesP, hWritesMid, hWritesC1, hWritesT, List.nil_append]
  have hCalls : calls e evs = ["lantern_has_eth1_withdrawal_credential"] := by
    simp only [evs, calls_append, hCallsP, hCallsMid, hCallsC1, hCallsT, List.nil_append, List.append_nil]
  refine ⟨fSail, fCpu, evs, hWalk, hLen, hStk, hPcT, hA0T, hPresT, hOutT, hUnchT, hReads, hWrites, ?_, hCalls⟩
  intro c hc; rw [hCalls] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; simp [spec]

set_option maxHeartbeats 3000000 in
private theorem eval_branch1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImg1 : HasImage1 e)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) (hFork : 5 ≤ a.fork.number) :
    ∃ (fSail : SailMachine) (fCpu : CPU) (evs : List Event),
      SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs ∧
      evs.length = stepBound m a ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      HoldsU64 fCpu.mem a.out (if isPartiallyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → fCpu.mem p = m p) ∧
      dataBytes e false evs =
        (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
        ((if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
            (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])
          else
            (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
            (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])) ++
         (((List.range 8).map (fun k => addr (a.validator + 80) + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) ++
          ((List.range 8).map (fun k => addr a.balance + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)))) ∧
      dataBytes e true evs = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) ∧
      (∀ c ∈ calls e evs, c ∈ spec.callees) ∧
      calls e evs =
        ["lantern_get_max_effective_balance",
         "lantern_has_compounding_withdrawal_credential",
         "lantern_is_compounding_withdrawal_credential",
         "lantern_has_execution_withdrawal_credential"] ++
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          ["lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential",
           "lantern_has_compounding_withdrawal_credential",
           "lantern_is_compounding_withdrawal_credential"]) := by
  rcases hImg1 with ⟨hTextBytes, hEntryOff, hBoardEq, hViewEq, hImgReadEq, hCR, _hExec,
    gmbBase, execBase, c1Base, c2Base, c3Base, hiG, hiE, hiG2, hiE1, hiE2, hiC3,
    loG, loE, loG2, loE1, loE2, loC3, _hRelocDesc,
    hGmbName, hExecName, hC1Name, hC2Name, hC3Name,
    hRelocG, hRelocE, hRelocG2, hRelocE1, hRelocE2, hRelocC3,
    hPlacedEq, hPad74, hPad75,
    hGmbWin, hGmbAlign, hGmbProps, hMemInitGmb,
    hExecWin, hExecAlign, hExecProps, hMemInitExec,
    hC1Win, hC1Align, hC1Props, hMemInitC1,
    hC2Win, hC2Align, hC2Pad22, hC2Pad23, hC2Props, hMemInitC2,
    hC3Win, hC3Align, hC3Props, hMemInitC3,
    hGmbDisj, hExecDisj, hC2Disj, hC1Disj⟩
  have hBoard : ScalarBoard e.sail := hBoardEq ▸ hadmBase.board
  have hView : StateAgrees e.canRead e.sail e.cpu := hViewEq ▸ hadmBase.view
  have hPlaced1 : RAMWindow e.base 76 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes1.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte1 hiG loG hiE loE i :=
    hPlacedEq ▸ hadmBase.placed
  rcases hPlaced1 with ⟨hPlaced76, hBase4, hMemInit1⟩

  have hBase2 : e.base.toNat % 2 = 0 := by omega
  have hGmbBase2 : gmbBase.toNat % 2 = 0 := by omega
  have hExecBase2 : execBase.toNat % 2 = 0 := by omega
  have hImgRead74 : ∀ p, Within e.base.toNat 74 p → e.canRead p 1 = true := fun p hp =>
    (hImgReadEq ▸ hadmBase.imageRead) p (by unfold image; rw [hTextBytes]; exact hp)
  have hImgRead76 : ∀ p, Within e.base.toNat 76 p → e.canRead p 1 = true := fun p hp => by
    unfold Within at hp
    by_cases h74 : p.toNat < e.base.toNat + 74
    · exact hImgRead74 p ⟨hp.1, h74⟩
    · by_cases h74e : p.toNat = e.base.toNat + 74
      · have hpEq : p = e.base + 74#64 := by
          apply BitVec.eq_of_toNat_eq; have hnw := hPlaced76.noWrap
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (74 : Nat) % 2 ^ 64 = 74 from by decide,
            Nat.mod_eq_of_lt (by omega), h74e]
        rw [hpEq]; exact hPad74
      · have hpEq : p = e.base + 75#64 := by
          apply BitVec.eq_of_toNat_eq; have hnw := hPlaced76.noWrap
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (75 : Nat) % 2 ^ 64 = 75 from by decide,
            Nat.mod_eq_of_lt (by omega)]; omega
        rw [hpEq]; exact hPad75
  have hPc0 : e.cpu.pc = e.base := by simpa [hEntryOff] using hadmBase.pc
  have hStackBound : e.bound = 128 := by simpa [spec] using hadmBase.stackBound
  have hSpRAM := hadmBase.stackRAM
  have hSpAlign := hadmBase.spAligned
  have hr2_eq : (e.cpu.reg 2 : Addr) = e.cpu.reg 2#5 := rfl
  rw [show spec.stackBound .riscv64 m a = 128 from rfl, hr2_eq] at hSpRAM
  rw [hr2_eq] at hSpAlign
  have h64le : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hSp64_nat : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
    rw [BitVec.toNat_sub_of_le h64le]; rfl
  have hSpOff_nat : ∀ k ≤ 56, (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 64 + k := by
    intro k hk; rw [BitVec.toNat_add, hSp64_nat, BitVec.toNat_ofNat,
      show k % 2 ^ 64 = k from Nat.mod_eq_of_lt (by omega),
      show ((e.cpu.reg 2#5).toNat - 64 + k) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + k from Nat.mod_eq_of_lt (by omega)]
  have hSp64_sub128 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 64#64)).toNat ≤ 128 := by
    have hle : e.cpu.reg 2#5 - 64#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [hSp64_nat]; omega)
    rw [BitVec.toNat_sub_of_le hle, hSp64_nat]; omega
  have hSpFrameSub : ∀ {off len : Nat}, off + len ≤ 64 →
      ∀ p, Within ((e.cpu.reg 2#5 - 64#64).toNat + off) len p → stack e p := by
    intro off len hlen p hp; unfold stack; unfold Within at hp
    rw [hr2_eq, hStackBound]; rw [hSp64_nat] at hp; omega
  have hProlMem : ∀ i < 10, e.cpu.mem (e.base + BitVec.ofNat 64 i) = bytes0[i]!.toBitVec := fun i hi => by
    rw [hMemInit1 i (by have : bytes1.size = 74 := rfl; omega)]
    dsimp only [linkedByte1]
    have h1 : ¬(12 ≤ i ∧ i < 16) := by omega
    have h2 : ¬(16 ≤ i ∧ i < 20) := by omega
    have h3 : ¬(24 ≤ i ∧ i < 28) := by omega
    have h4 : ¬(28 ≤ i ∧ i < 32) := by omega
    have h5 : ¬(44 ≤ i ∧ i < 48) := by omega
    have h6 : ¬(54 ≤ i ∧ i < 58) := by omega
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨m5, s5, evsP, hWalkP, hB5, hA5', hLenP, hStkP, hPc5, hSp5, hA0_5, hPres5,
      hMem5_val, hMem5_bal, hMem5_out, hMem5_ra, _hMem5_outside, hMem5_nonStk, hReadsP, hWritesP, hCallsP⟩ :=
    eval_prologue e m a hadmBase hEnt hCR hBoard hView hPlaced76 hBase4 hImgRead76
      (by rw [hTextBytes]; decide) hPc0 hProlMem
  have hMem1 : ∀ {s : CPU}, (∀ p, ¬stack e p → s.mem p = m p) →
      ∀ i < 74, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte1 hiG loG hiE loE i := by
    intro s hs i hi
    have hsz1 : bytes1.size = 74 := rfl
    have hno : ¬stack e (e.base + BitVec.ofNat 64 i) := fun hst =>
      (hadmBase.stackApart _ hst).1 (by
        unfold image Within; rw [hTextBytes, hsz1]; have hnw := hPlaced76.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hs _ hno, ← hadmBase.memory _]; exact hMemInit1 i hi
  have hWin4_1 : ∀ off, off + 4 ≤ 76 → is_aligned_vaddr (.Virtaddr (e.base + BitVec.ofNat 64 off)) 4 = true →
      RAMWindow (e.base + BitVec.ofNat 64 off) 4 := fun off hoff _ =>
    hPlaced76.offset (k := off) (size := 4) hoff
  have hSpan2_1 : ∀ off, off + 2 ≤ 74 → canReadSpan e.canRead (e.base + BitVec.ofNat 64 off) 2 = true := fun off hoff => by
    apply canReadSpan_of; intro j hj; apply hImgRead76
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hPlaced76.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hSpan4_1 : ∀ off, off + 4 ≤ 76 → is_aligned_vaddr (.Virtaddr (e.base + BitVec.ofNat 64 off)) 4 = true →
      canReadSpan e.canRead (e.base + BitVec.ofNat 64 off) 4 = true := fun off hoff _ => by
    apply canReadSpan_of; intro j hj; apply hImgRead76
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within; have hnw := hPlaced76.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  -- Step 5: +10 c.addi4spn a1, sp, 24 (0x082c)
  let tmpGmb : Nat := (e.cpu.reg 2#5).toNat - 40
  have htmpGmb_fit : Fits tmpGmb 8 := by unfold Fits; dsimp only [tmpGmb]; omega
  have htmpGmb_align : tmpGmb % 8 = 0 := by dsimp only [tmpGmb]; omega
  have htmpGmb_addr : addr tmpGmb = e.cpu.reg 2#5 - 64#64 + 24#64 := by
    apply BitVec.eq_of_toNat_eq; dsimp only [addr]
    rw [BitVec.toNat_ofNat, hSpOff_nat 24 (by omega), Nat.mod_eq_of_lt (by dsimp only [tmpGmb]; omega)]
    dsimp only [tmpGmb]; omega
  have htmpGmb_sub : ∀ p, Within tmpGmb 8 p → stack e p := fun p hp =>
    hSpFrameSub (off := 24) (len := 8) (by omega) p (by
      unfold Within at hp ⊢; rw [hSp64_nat]; dsimp only [tmpGmb] at hp; omega)
  have htmpGmb_apartVal : Apart tmpGmb 8 a.validator 128 := by
    by_cases h1 : tmpGmb + 8 ≤ a.validator
    · exact Or.inl h1
    · by_cases h2 : a.validator + 128 ≤ tmpGmb
      · exact Or.inr h2
      · exfalso
        let overlap := max tmpGmb a.validator
        have hov_t : Within tmpGmb 8 (addr overlap) := by
          unfold Within; dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htmpGmb_fit; omega)]
          dsimp only [overlap]; omega
        have hov_v : Within a.validator 128 (addr overlap) := by
          unfold Within; have hvf := hEnt.2.2.1; unfold Fits at hvf
          dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [overlap]; omega)]
          dsimp only [overlap]; omega
        exact (hadmBase.stackApart _ (htmpGmb_sub _ hov_t)).2.1 (Or.inl hov_v)
  have hw16_5 : readValue s5.mem s5.pc 2 = 0x082c#16 := by
    rw [show s5.pc = e.base + BitVec.ofNat 64 10 from hPc5,
      read16_linked1 s5 e.base hiG loG hiE loE 10 (by decide) (hMem1 hMem5_nonStk)]
    simp [linkedByte1]; decide
  have hexec5 : (executeSupported (.Make_instruction_I (.ITYPE (24#12, .Regidx 2#5, .Regidx 11#5, .ADDI)))).run
      (setNextPC m5 (cpuAdvance s5 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m5 (cpuAdvance s5 2).pc) 11#5 (s5.reg 2#5 + 24#64)) := by
    have h := exec_ITYPE (setNextPC m5 (cpuAdvance s5 2).pc) s5 (hA5'.regs.next _) 24#12 2#5 11#5 .ADDI
    dsimp only at h; simpa [show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl] using h
  obtain ⟨m6, hs5, hB6, hA6⟩ :=
    step_c_gpr_expanded m5 s5 e.base 76 10 (by decide) (by decide) 0x082c#16 inst_addi4spn_24
      (.Make_instruction_I (.ITYPE (24#12, .Regidx 2#5, .Regidx 11#5, .ADDI)))
      11#5 (s5.reg 2#5 + 24#64) (dec_addi4spn_24 m5 hB5) hw16_5 (by decide) rfl hexec5 rfl
      hB5 hA5' hPlaced76 hBase2 (by rw [hPc5]; exact hSpan2_1 10 (by decide))
      (by rw [hPc5]; exact hWin4_1 10 (by decide)) (by rw [hPc5]; exact hSpan4_1 10 (by decide)) hPc5
  obtain ⟨s6, h_our5⟩ : ∃ s6, s6 = cpuStep s5 inst_addi4spn_24 := ⟨_, rfl⟩
  have hA6' : StateAgrees e.canRead m6 s6 := by rwa [← h_our5] at hA6
  have hs6_def : s6 = cpuPut (cpuAdvance s5 2) 11#5 (s5.reg 2#5 + 24#64) := by rw [h_our5]; rfl
  have hPc6 : s6.pc = e.base + BitVec.ofNat 64 12 := by rw [hs6_def, cpuPut_pc, cpuAdvance_pc, hPc5, BitVec.add_assoc]; rfl
  have hSp6 : s6.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp5
  have hA0_6 : s6.reg 10#5 = addr a.validator := by rw [hs6_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_5
  have hA1_6 : s6.reg 11#5 = addr tmpGmb := by
    rw [hs6_def, cpuPut_reg]; simp only [show (11#5 = 0) = False from by decide, ↓reduceIte, hSp5, htmpGmb_addr]
  have hMem6_eq : s6.mem = s5.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk6 : ∀ p, ¬stack e p → s6.mem p = m p := fun p hp => hMem6_eq ▸ hMem5_nonStk p hp
  -- Step 6: +12 auipc ra, hiG
  have hw32_6 : readValue s6.mem s6.pc 4 = auipcWord hiG := by
    rw [hPc6, read32_linked1 s6 e.base hiG loG hiE loE 12 (by decide) (hMem1 hNonStk6)]
    simp [linkedByte1]; exact word32_bytes_roundtrip (auipcWord hiG)
  have hnrvc_6 : isRVC (readValue s6.mem s6.pc 2) = false := by
    rw [hPc6, read16_linked1 s6 e.base hiG loG hiE loE 12 (by decide) (hMem1 hNonStk6)]
    simp [linkedByte1]; exact isRVC_of_low3 _ _ (auipc_low_mod4 hiG)
  obtain ⟨m7, hs6, hB7, hA7⟩ :=
    step_auipc_gen m6 s6 e.base 76 12 (by decide) (by decide) hiG hw32_6 hnrvc_6
      hB6 hA6' hPlaced76 hBase2 hImgRead76 hPc6
  obtain ⟨s7, h_our6⟩ : ∃ s7, s7 = cpuStep s6 (inst_auipc hiG) := ⟨_, rfl⟩
  have hA7' : StateAgrees e.canRead m7 s7 := by rwa [← h_our6] at hA7
  have hs7_def : s7 = cpuPut (cpuAdvance s6 4) 1#5 (s6.pc + (hiG +++ 0#12).signExtend 64) := by
    rw [h_our6]; exact cpuStep_auipc s6 hiG
  have hPc7 : s7.pc = e.base + BitVec.ofNat 64 16 := by rw [hs7_def, cpuPut_pc, cpuAdvance_pc, hPc6, BitVec.add_assoc]; rfl
  have hSp7 : s7.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp6
  have hA0_7 : s7.reg 10#5 = addr a.validator := by rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_6
  have hA1_7 : s7.reg 11#5 = addr tmpGmb := by rw [hs7_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_6
  have hRa7_add : s7.reg 1#5 + loG.signExtend 64 = gmbBase := by
    rw [hs7_def, cpuPut_reg]; simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, hPc6]
    rw [signExtend_auipc_shift hiG]; exact hRelocG
  have hTarget7Mod : (s7.reg 1#5 + loG.signExtend 64).toNat % 2 = 0 := by rw [hRa7_add]; exact hGmbBase2
  have hMem7_eq : s7.mem = s5.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem, hMem6_eq]
  have hNonStk7 : ∀ p, ¬stack e p → s7.mem p = m p := fun p hp => hMem7_eq ▸ hMem5_nonStk p hp
  -- Step 7: +16 jalr ra, loG(ra) -> gmbBase
  have hw32_7 : readValue s7.mem s7.pc 4 = jalrWord loG := by
    rw [hPc7, read32_linked1 s7 e.base hiG loG hiE loE 16 (by decide) (hMem1 hNonStk7)]
    simp [linkedByte1]; exact word32_bytes_roundtrip (jalrWord loG)
  have hnrvc_7 : isRVC (readValue s7.mem s7.pc 2) = false := by
    rw [hPc7, read16_linked1 s7 e.base hiG loG hiE loE 16 (by decide) (hMem1 hNonStk7)]
    simp [linkedByte1]; exact isRVC_of_low3 _ _ (jalr_low_mod4 loG)
  obtain ⟨m8, hs7, hB8, hA8⟩ :=
    step_jalr_gen m7 s7 e.base 76 16 (by decide) (by decide) loG hw32_7 hnrvc_7
      hB7 hA7' hPlaced76 hBase2 hImgRead76 hPc7 hTarget7Mod
  obtain ⟨s8, h_our7⟩ : ∃ s8, s8 = cpuStep s7 (inst_jalr loG) := ⟨_, rfl⟩
  have hA8' : StateAgrees e.canRead m8 s8 := by rwa [← h_our7] at hA8
  have hs8_def : s8 = { cpuPut s7 1#5 (cpuAdvance s7 4).pc with pc := Sail.BitVec.update (s7.reg 1#5 + loG.signExtend 64) 0 0#1 } := by
    rw [h_our7]; exact cpuStep_jalr s7 loG
  have hPc8 : s8.pc = gmbBase := by rw [hs8_def]; dsimp only; rw [sail_update_even _ hTarget7Mod, hRa7_add]
  have hRa8 : s8.reg 1#5 = e.base + BitVec.ofNat 64 20 := by
    rw [hs8_def, cpu_with_pc_reg, cpuPut_reg, cpuAdvance_pc, hPc7]
    simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, BitVec.add_assoc]; rfl
  have hRa8Mod : (s8.reg 1#5).toNat % 2 = 0 := by
    have hBaseMax : e.base.toNat + 76 ≤ 0x100000000 := hPlaced76.2
    rw [hRa8, BitVec.toNat_add, BitVec.toNat_ofNat, show (20 : Nat) % 2 ^ 64 = 20 from by decide,
      Nat.mod_eq_of_lt (by omega : e.base.toNat + 20 < 2 ^ 64)]; omega
  have hSp8 : s8.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs8_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hSp7
  have hA0_8 : s8.reg 10#5 = addr a.validator := by rw [hs8_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA0_7
  have hA1_8 : s8.reg 11#5 = addr tmpGmb := by rw [hs8_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA1_7
  have hMem8_eq : s8.mem = s5.mem := by rw [hs8_def, cpu_with_pc_mem, cpuPut_mem, hMem7_eq]
  have hNonStk8 : ∀ p, ¬stack e p → s8.mem p = m p := fun p hp => hMem8_eq ▸ hMem5_nonStk p hp
  have hPres8 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr h2
    obtain ⟨hn0, hn1, _, _, _, _, hn11, _, _⟩ := lp64d_preserved_ne r hr h2
    rw [hs8_def, cpu_with_pc_reg, cpuPut_reg_ne _ hn0 hn1,
      hs7_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg,
      hs6_def, cpuPut_reg_ne _ hn0 hn11, cpuAdvance_reg]
    exact hPres5 r hr h2
  have h48le64 : (48#64 : BitVec 64) ≤ e.cpu.reg 2#5 - 64#64 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, hSp64_nat]; omega)
  have hSpGmb48_nat : (s8.reg 2#5 - 48#64).toNat = (e.cpu.reg 2#5).toNat - 112 := by
    rw [hSp8, BitVec.toNat_sub_of_le h48le64, hSp64_nat, BitVec.toNat_ofNat]; omega
  have hGmbFrame : ∀ p, Within (s8.reg 2#5 - 48#64).toNat 48 p → stack e p := fun p hp => by
    unfold stack; unfold Within at hp; rw [hr2_eq, hStackBound]; rw [hSpGmb48_nat] at hp; omega
  have hTmpGmbNotInGmb : ∀ p, Within tmpGmb 8 p → ¬Within (s8.reg 2#5 - 48#64).toNat 48 p := fun p hp hw => by
    unfold Within at hp hw; rw [hSpGmb48_nat] at hw; dsimp only [tmpGmb] at hp; omega
  -- Phase GMB
  obtain ⟨fGmbSail, fGmbCpu, evsGmb, hWalkGmb, hBGmb, hAGmb, hLenGmb, hStkGmb,
      hPcGmb, hSpGmb, _hA0Gmb, hPresGmb, hOutGmb, hUnchGmb, hNonStkGmb, hReadsGmb, hWritesGmb, hCallsGmb⟩ :=
    eval_gmb_phase e m a hadmBase hEnt gmbBase c2Base c3Base (e.base + BitVec.ofNat 64 20) hiG2 hiC3 loG2 loC3 tmpGmb
      hCR hGmbName hC2Name hC3Name hRelocG2 hRelocC3
      hGmbWin hGmbAlign (fun p hp => hGmbProps p hp) hMemInitGmb
      hC2Win hC2Align hC2Pad22 hC2Pad23 (fun p hp => hC2Props p hp) (fun p hp => (hC2Disj p hp).2) hMemInitC2
      hC3Win hC3Align (fun p hp => hC3Props p hp) hMemInitC3
      htmpGmb_sub htmpGmb_align htmpGmb_fit htmpGmb_apartVal hStackBound
      m8 s8 hB8 hA8' hPc8 hRa8 (by rw [← hRa8]; exact hRa8Mod)
      (by rw [hSp8, hSp64_nat]; omega) (by rw [hSp8, hSp64_nat]; omega)
      hGmbFrame hTmpGmbNotInGmb (by rw [hSp8, hSp64_nat]; omega) (by rw [hSp8, hSp64_nat]; omega)
      hA0_8 hA1_8 hNonStk8
  have hMemGmb_slot_keep : ∀ k ≤ 48, (k < 24 ∧ k + 8 ≤ 24 ∨ 32 ≤ k) →
      ∀ j < 8, fGmbCpu.mem (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k + BitVec.ofNat 64 j) =
        s5.mem (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    intro k hk hdisj j hj
    have hnot1 : ¬Within tmpGmb 8 (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat k (by omega), BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + k + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + k + j from Nat.mod_eq_of_lt (by omega)] at hw
      dsimp only [tmpGmb] at hw; omega
    have hnot2 : ¬Within (s8.reg 2#5 - 48#64).toNat 48 (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat k (by omega), hSpGmb48_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + k + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + k + j from Nat.mod_eq_of_lt (by omega)] at hw
      omega
    rw [hUnchGmb _ hnot1 hnot2, hMem8_eq]
  have hMemGmb_val : ∀ j < 8, fGmbCpu.mem (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8 := fun j hj => by
    simpa only [BitVec.add_zero] using (hMemGmb_slot_keep 0 (by omega) (Or.inl ⟨by omega, by omega⟩) j hj).trans (by
      simpa only [BitVec.add_zero] using hMem5_val j hj)
  have hMemGmb_bal : ∀ j < 8, fGmbCpu.mem (e.cpu.reg 2#5 - 64#64 + 8#64 + BitVec.ofNat 64 j) = (addr a.balance).extractLsb' (8 * j) 8 := fun j hj =>
    (hMemGmb_slot_keep 8 (by omega) (Or.inl ⟨by omega, by omega⟩) j hj).trans (hMem5_bal j hj)
  have hMemGmb_out : ∀ j < 8, fGmbCpu.mem (e.cpu.reg 2#5 - 64#64 + 16#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8 := fun j hj =>
    (hMemGmb_slot_keep 16 (by omega) (Or.inl ⟨by omega, by omega⟩) j hj).trans (hMem5_out j hj)
  have hMemGmb_ra : ∀ j < 8, fGmbCpu.mem (e.cpu.reg 2#5 - 64#64 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := fun j hj =>
    (hMemGmb_slot_keep 48 (by omega) (Or.inr (by omega)) j hj).trans (hMem5_ra j hj)
  have hMemGmb_max : HoldsU64 fGmbCpu.mem (e.cpu.reg 2#5 - 64#64 + 24#64).toNat (maxEffVal m a) := by
    have hme : maxEffVal m a = GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator := by
      simp [maxEffVal, hFork]
    rw [hme, show (e.cpu.reg 2#5 - 64#64 + 24#64).toNat = tmpGmb by rw [hSpOff_nat 24 (by omega)]; dsimp only [tmpGmb]; omega]
    exact hOutGmb
  have hSpGmb' : fGmbCpu.reg 2#5 = e.cpu.reg 2#5 - 64#64 := hSpGmb.trans hSp8
  -- Step 8: +20 c.ldsp a0, 0(sp) (0x6502)
  have hWinSp0 : RAMWindow (fGmbCpu.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSpGmb']
    unfold RAMWindow; rw [hSp64_nat]; omega
  have hAlignSp0 : (fGmbCpu.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSpGmb', hSp64_nat]; omega
  have hSpanSp0 : canReadSpan e.canRead (fGmbCpu.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hSpGmb']
    apply canReadSpan_of; intro j hj
    exact (hadmBase.stackPerm _ (hSpFrameSub (off := 0) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + j from Nat.mod_eq_of_lt (by omega)]; omega))).1
  have hw16_8 : readValue fGmbCpu.mem fGmbCpu.pc 2 = 0x6502#16 := by
    rw [hPcGmb, read16_linked1 fGmbCpu e.base hiG loG hiE loE 20 (by decide) (hMem1 hNonStkGmb)]
    simp [linkedByte1]; decide
  have hcpu8 : cpuStep fGmbCpu inst_ldsp_0_a0 = cpuPut (cpuAdvance fGmbCpu 2) 10#5 (read64Mem fGmbCpu.mem (fGmbCpu.reg 2#5 + (0#12 : BitVec 12).signExtend 64)) := by
    simp [cpuStep, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m9, hs8, hB9, hA9⟩ :=
    step_c_ldsp_gen fGmbSail fGmbCpu e.base 76 20 (by decide) (by decide) 0x6502#16 inst_ldsp_0_a0 10#5 0#12
      (dec_ldsp_0_a0 fGmbSail hBGmb) hw16_8 (by decide) rfl hcpu8
      hBGmb hAGmb hPlaced76 hBase2 (by rw [hPcGmb]; exact hSpan2_1 20 (by decide))
      (by rw [hPcGmb]; exact hWin4_1 20 (by decide)) (by rw [hPcGmb]; exact hSpan4_1 20 (by decide))
      hPcGmb hWinSp0 hAlignSp0 hSpanSp0
  obtain ⟨s9, h_our8⟩ : ∃ s9, s9 = cpuStep fGmbCpu inst_ldsp_0_a0 := ⟨_, rfl⟩
  have hA9' : StateAgrees e.canRead m9 s9 := by rwa [← h_our8] at hA9
  have hs9_def : s9 = cpuPut (cpuAdvance fGmbCpu 2) 10#5 (read64Mem fGmbCpu.mem (fGmbCpu.reg 2#5)) := by rw [h_our8]; rfl
  have hPc9 : s9.pc = e.base + BitVec.ofNat 64 22 := by rw [hs9_def, cpuPut_pc, cpuAdvance_pc, hPcGmb, BitVec.add_assoc]; rfl
  have hSp9 : s9.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs9_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSpGmb'
  have hA0_9 : s9.reg 10#5 = addr a.validator := by
    rw [hs9_def, cpuPut_reg]; simp only [show (10#5 = 0) = False from by decide, ↓reduceIte, hSpGmb']
    exact read64Mem_of_bytes hMemGmb_val
  have hMem9_eq : s9.mem = fGmbCpu.mem := by rw [hs9_def, cpuPut_mem, cpuAdvance_mem]
  have hNonStk9 : ∀ p, ¬stack e p → s9.mem p = m p := fun p hp => hMem9_eq ▸ hNonStkGmb p hp
  -- Step 9: +22 c.addi4spn a1, sp, 32 (0x100c)
  let tmpExec : Nat := (e.cpu.reg 2#5).toNat - 32
  have htmpExec_fit : Fits tmpExec 8 := by unfold Fits; dsimp only [tmpExec]; omega
  have htmpExec_align : tmpExec % 8 = 0 := by dsimp only [tmpExec]; omega
  have htmpExec_addr : addr tmpExec = e.cpu.reg 2#5 - 64#64 + 32#64 := by
    apply BitVec.eq_of_toNat_eq; dsimp only [addr]
    rw [BitVec.toNat_ofNat, hSpOff_nat 32 (by omega), Nat.mod_eq_of_lt (by dsimp only [tmpExec]; omega)]
    dsimp only [tmpExec]; omega
  have htmpExec_sub : ∀ p, Within tmpExec 8 p → stack e p := fun p hp =>
    hSpFrameSub (off := 32) (len := 8) (by omega) p (by
      unfold Within at hp ⊢; rw [hSp64_nat]; dsimp only [tmpExec] at hp; omega)
  have htmpExec_apartVal : Apart tmpExec 8 a.validator 128 := by
    by_cases h1 : tmpExec + 8 ≤ a.validator
    · exact Or.inl h1
    · by_cases h2 : a.validator + 128 ≤ tmpExec
      · exact Or.inr h2
      · exfalso
        let overlap := max tmpExec a.validator
        have hov_t : Within tmpExec 8 (addr overlap) := by
          unfold Within; dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htmpExec_fit; omega)]
          dsimp only [overlap]; omega
        have hov_v : Within a.validator 128 (addr overlap) := by
          unfold Within; have hvf := hEnt.2.2.1; unfold Fits at hvf
          dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [overlap]; omega)]
          dsimp only [overlap]; omega
        exact (hadmBase.stackApart _ (htmpExec_sub _ hov_t)).2.1 (Or.inl hov_v)
  have hw16_9 : readValue s9.mem s9.pc 2 = 0x100c#16 := by
    rw [hPc9, read16_linked1 s9 e.base hiG loG hiE loE 22 (by decide) (hMem1 hNonStk9)]
    simp [linkedByte1]; decide
  have hexec9 : (executeSupported (.Make_instruction_I (.ITYPE (32#12, .Regidx 2#5, .Regidx 11#5, .ADDI)))).run
      (setNextPC m9 (cpuAdvance s9 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m9 (cpuAdvance s9 2).pc) 11#5 (s9.reg 2#5 + 32#64)) := by
    have h := exec_ITYPE (setNextPC m9 (cpuAdvance s9 2).pc) s9 (hA9'.regs.next _) 32#12 2#5 11#5 .ADDI
    dsimp only at h; simpa [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl] using h
  obtain ⟨m10, hs9, hB10, hA10⟩ :=
    step_c_gpr_expanded m9 s9 e.base 76 22 (by decide) (by decide) 0x100c#16 inst_addi4spn_32
      (.Make_instruction_I (.ITYPE (32#12, .Regidx 2#5, .Regidx 11#5, .ADDI)))
      11#5 (s9.reg 2#5 + 32#64) (dec_addi4spn_32 m9 hB9) hw16_9 (by decide) rfl hexec9 rfl
      hB9 hA9' hPlaced76 hBase2 (by rw [hPc9]; exact hSpan2_1 22 (by decide))
      (by rw [hPc9]; exact hWin4_1 22 (by decide)) (by rw [hPc9]; exact hSpan4_1 22 (by decide)) hPc9
  obtain ⟨s10, h_our9⟩ : ∃ s10, s10 = cpuStep s9 inst_addi4spn_32 := ⟨_, rfl⟩
  have hA10' : StateAgrees e.canRead m10 s10 := by rwa [← h_our9] at hA10
  have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 11#5 (s9.reg 2#5 + 32#64) := by rw [h_our9]; rfl
  have hPc10 : s10.pc = e.base + BitVec.ofNat 64 24 := by rw [hs10_def, cpuPut_pc, cpuAdvance_pc, hPc9, BitVec.add_assoc]; rfl
  have hSp10 : s10.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp9
  have hA0_10 : s10.reg 10#5 = addr a.validator := by rw [hs10_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_9
  have hA1_10 : s10.reg 11#5 = addr tmpExec := by
    rw [hs10_def, cpuPut_reg]; simp only [show (11#5 = 0) = False from by decide, ↓reduceIte, hSp9, htmpExec_addr]
  have hMem10_eq : s10.mem = fGmbCpu.mem := by rw [hs10_def, cpuPut_mem, cpuAdvance_mem, hMem9_eq]
  have hNonStk10 : ∀ p, ¬stack e p → s10.mem p = m p := fun p hp => hMem10_eq ▸ hNonStkGmb p hp
  -- Step 10: +24 auipc ra, hiE
  have hw32_10 : readValue s10.mem s10.pc 4 = auipcWord hiE := by
    rw [hPc10, read32_linked1 s10 e.base hiG loG hiE loE 24 (by decide) (hMem1 hNonStk10)]
    simp [linkedByte1]; exact word32_bytes_roundtrip (auipcWord hiE)
  have hnrvc_10 : isRVC (readValue s10.mem s10.pc 2) = false := by
    rw [hPc10, read16_linked1 s10 e.base hiG loG hiE loE 24 (by decide) (hMem1 hNonStk10)]
    simp [linkedByte1]; exact isRVC_of_low3 _ _ (auipc_low_mod4 hiE)
  obtain ⟨m11, hs10, hB11, hA11⟩ :=
    step_auipc_gen m10 s10 e.base 76 24 (by decide) (by decide) hiE hw32_10 hnrvc_10
      hB10 hA10' hPlaced76 hBase2 hImgRead76 hPc10
  obtain ⟨s11, h_our10⟩ : ∃ s11, s11 = cpuStep s10 (inst_auipc hiE) := ⟨_, rfl⟩
  have hA11' : StateAgrees e.canRead m11 s11 := by rwa [← h_our10] at hA11
  have hs11_def : s11 = cpuPut (cpuAdvance s10 4) 1#5 (s10.pc + (hiE +++ 0#12).signExtend 64) := by
    rw [h_our10]; exact cpuStep_auipc s10 hiE
  have hPc11 : s11.pc = e.base + BitVec.ofNat 64 28 := by rw [hs11_def, cpuPut_pc, cpuAdvance_pc, hPc10, BitVec.add_assoc]; rfl
  have hSp11 : s11.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hSp10
  have hA0_11 : s11.reg 10#5 = addr a.validator := by rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA0_10
  have hA1_11 : s11.reg 11#5 = addr tmpExec := by rw [hs11_def, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]; exact hA1_10
  have hRa11_add : s11.reg 1#5 + loE.signExtend 64 = execBase := by
    rw [hs11_def, cpuPut_reg]; simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, hPc10]
    rw [signExtend_auipc_shift hiE]; exact hRelocE
  have hTarget11Mod : (s11.reg 1#5 + loE.signExtend 64).toNat % 2 = 0 := by rw [hRa11_add]; exact hExecBase2
  have hMem11_eq : s11.mem = fGmbCpu.mem := by rw [hs11_def, cpuPut_mem, cpuAdvance_mem, hMem10_eq]
  have hNonStk11 : ∀ p, ¬stack e p → s11.mem p = m p := fun p hp => hMem11_eq ▸ hNonStkGmb p hp
  -- Step 11: +28 jalr ra, loE(ra) -> execBase
  have hw32_11 : readValue s11.mem s11.pc 4 = jalrWord loE := by
    rw [hPc11, read32_linked1 s11 e.base hiG loG hiE loE 28 (by decide) (hMem1 hNonStk11)]
    simp [linkedByte1]; exact word32_bytes_roundtrip (jalrWord loE)
  have hnrvc_11 : isRVC (readValue s11.mem s11.pc 2) = false := by
    rw [hPc11, read16_linked1 s11 e.base hiG loG hiE loE 28 (by decide) (hMem1 hNonStk11)]
    simp [linkedByte1]; exact isRVC_of_low3 _ _ (jalr_low_mod4 loE)
  obtain ⟨m12, hs11, hB12, hA12⟩ :=
    step_jalr_gen m11 s11 e.base 76 28 (by decide) (by decide) loE hw32_11 hnrvc_11
      hB11 hA11' hPlaced76 hBase2 hImgRead76 hPc11 hTarget11Mod
  obtain ⟨s12, h_our11⟩ : ∃ s12, s12 = cpuStep s11 (inst_jalr loE) := ⟨_, rfl⟩
  have hA12' : StateAgrees e.canRead m12 s12 := by rwa [← h_our11] at hA12
  have hs12_def : s12 = { cpuPut s11 1#5 (cpuAdvance s11 4).pc with pc := Sail.BitVec.update (s11.reg 1#5 + loE.signExtend 64) 0 0#1 } := by
    rw [h_our11]; exact cpuStep_jalr s11 loE
  have hPc12 : s12.pc = execBase := by rw [hs12_def]; dsimp only; rw [sail_update_even _ hTarget11Mod, hRa11_add]
  have hRa12 : s12.reg 1#5 = e.base + BitVec.ofNat 64 32 := by
    rw [hs12_def, cpu_with_pc_reg, cpuPut_reg, cpuAdvance_pc, hPc11]
    simp only [show (1#5 = 0) = False from by decide, ↓reduceIte, BitVec.add_assoc]; rfl
  have hRa12Mod : (s12.reg 1#5).toNat % 2 = 0 := by
    have hBaseMax : e.base.toNat + 76 ≤ 0x100000000 := hPlaced76.2
    rw [hRa12, BitVec.toNat_add, BitVec.toNat_ofNat, show (32 : Nat) % 2 ^ 64 = 32 from by decide,
      Nat.mod_eq_of_lt (by omega : e.base.toNat + 32 < 2 ^ 64)]; omega
  have hSp12 : s12.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs12_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hSp11
  have hA0_12 : s12.reg 10#5 = addr a.validator := by rw [hs12_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA0_11
  have hA1_12 : s12.reg 11#5 = addr tmpExec := by rw [hs12_def, cpu_with_pc_reg, cpuPut_reg_ne _ (by decide) (by decide)]; exact hA1_11
  have hMem12_eq : s12.mem = fGmbCpu.mem := by rw [hs12_def, cpu_with_pc_mem, cpuPut_mem, hMem11_eq]
  have hNonStk12 : ∀ p, ¬stack e p → s12.mem p = m p := fun p hp => hMem12_eq ▸ hNonStkGmb p hp
  have hPres12 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr h2
    obtain ⟨hn0, hn1, _, _, _, hn10, hn11, _, _⟩ := lp64d_preserved_ne r hr h2
    rw [hs12_def, cpu_with_pc_reg, cpuPut_reg_ne _ hn0 hn1,
      hs11_def, cpuPut_reg_ne _ hn0 hn1, cpuAdvance_reg,
      hs10_def, cpuPut_reg_ne _ hn0 hn11, cpuAdvance_reg,
      hs9_def, cpuPut_reg_ne _ hn0 hn10, cpuAdvance_reg,
      hPresGmb r hr, hPres8 r hr h2]
  have h64le64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 - 64#64 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, hSp64_nat]; omega)
  have hSpEx64_nat : (s12.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 128 := by
    rw [hSp12, BitVec.toNat_sub_of_le h64le64, hSp64_nat, BitVec.toNat_ofNat]; omega
  have hExecFrame : ∀ p, Within (s12.reg 2#5 - 64#64).toNat 64 p → stack e p := fun p hp => by
    unfold stack; unfold Within at hp; rw [hr2_eq, hStackBound]; rw [hSpEx64_nat] at hp; omega
  have hTmpExecNotInExec : ∀ p, Within tmpExec 8 p → ¬Within (s12.reg 2#5 - 64#64).toNat 64 p := fun p hp hw => by
    unfold Within at hp hw; rw [hSpEx64_nat] at hw; dsimp only [tmpExec] at hp; omega
  -- Phase EXEC
  obtain ⟨fExSail, fExCpu, evsEx, hWalkEx, hBEx, hAEx, hLenEx, hStkEx,
      hPcEx, hSpEx, _hA0Ex, hPresEx, hOutEx, hUnchEx, hNonStkEx, hReadsEx, hWritesEx, hCallsEx⟩ :=
    eval_exec_phase e m a hadmBase hEnt execBase c1Base c2Base c3Base (e.base + BitVec.ofNat 64 32)
      hiE1 hiE2 hiC3 loE1 loE2 loC3 tmpExec
      hCR hExecName hC1Name hC2Name hC3Name hRelocE1 hRelocE2 hRelocC3
      hExecWin hExecAlign (fun p hp => hExecProps p hp) hMemInitExec
      hC1Win hC1Align (fun p hp => hC1Props p hp) hMemInitC1
      hC2Win hC2Align hC2Pad22 hC2Pad23 (fun p hp => hC2Props p hp) (fun p hp => (hC2Disj p hp).2) hMemInitC2
      hC3Win hC3Align (fun p hp => hC3Props p hp) hMemInitC3
      htmpExec_sub htmpExec_align htmpExec_fit htmpExec_apartVal hStackBound
      m12 s12 hB12 hA12' hPc12 hRa12 (by rw [← hRa12]; exact hRa12Mod)
      (by rw [hSp12, hSp64_nat]; omega) (by rw [hSp12, hSp64_nat]; omega)
      hExecFrame hTmpExecNotInExec (by rw [hSp12, hSp64_nat]; omega) (by rw [hSp12, hSp64_nat]; omega)
      hA0_12 hA1_12 hNonStk12
  have hMemEx_slot_keep : ∀ k ≤ 48, (k < 32 ∧ k + 8 ≤ 32 ∨ 40 ≤ k) →
      ∀ j < 8, fExCpu.mem (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k + BitVec.ofNat 64 j) =
        fGmbCpu.mem (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    intro k hk hdisj j hj
    have hnot1 : ¬Within tmpExec 8 (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat k (by omega), BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + k + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + k + j from Nat.mod_eq_of_lt (by omega)] at hw
      dsimp only [tmpExec] at hw; omega
    have hnot2 : ¬Within (s12.reg 2#5 - 64#64).toNat 64 (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := fun hw => by
      unfold Within at hw; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat k (by omega), hSpEx64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + k + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + k + j from Nat.mod_eq_of_lt (by omega)] at hw
      omega
    rw [hUnchEx _ hnot1 hnot2, hMem12_eq]
  have hMemEx_val : ∀ j < 8, fExCpu.mem (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8 := fun j hj => by
    simpa only [BitVec.add_zero] using (hMemEx_slot_keep 0 (by omega) (Or.inl ⟨by omega, by omega⟩) j hj).trans (by
      simpa only [BitVec.add_zero] using hMemGmb_val j hj)
  have hMemEx_bal : ∀ j < 8, fExCpu.mem (e.cpu.reg 2#5 - 64#64 + 8#64 + BitVec.ofNat 64 j) = (addr a.balance).extractLsb' (8 * j) 8 := fun j hj =>
    (hMemEx_slot_keep 8 (by omega) (Or.inl ⟨by omega, by omega⟩) j hj).trans (hMemGmb_bal j hj)
  have hMemEx_out : ∀ j < 8, fExCpu.mem (e.cpu.reg 2#5 - 64#64 + 16#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8 := fun j hj =>
    (hMemEx_slot_keep 16 (by omega) (Or.inl ⟨by omega, by omega⟩) j hj).trans (hMemGmb_out j hj)
  have hMemEx_ra : ∀ j < 8, fExCpu.mem (e.cpu.reg 2#5 - 64#64 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := fun j hj =>
    (hMemEx_slot_keep 48 (by omega) (Or.inr (by omega)) j hj).trans (hMemGmb_ra j hj)
  have hMemEx_max : HoldsU64 fExCpu.mem (e.cpu.reg 2#5 - 64#64 + 24#64).toNat (maxEffVal m a) := by
    refine ⟨hMemGmb_max.1, ?_⟩
    have hagree : ∀ j < 8, fExCpu.mem (addr ((e.cpu.reg 2#5 - 64#64 + 24#64).toNat + j)) =
        fGmbCpu.mem (addr ((e.cpu.reg 2#5 - 64#64 + 24#64).toNat + j)) := fun j hj => by
      have hsum : addr ((e.cpu.reg 2#5 - 64#64 + 24#64).toNat + j) = e.cpu.reg 2#5 - 64#64 + 24#64 + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpOff_nat 24 (by omega),
          show (addr ((e.cpu.reg 2#5).toNat - 64 + 24 + j)).toNat = (e.cpu.reg 2#5).toNat - 64 + 24 + j from by
            dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 64 + 24 + j < 2 ^ 64)]
      rw [hsum]
      exact hMemEx_slot_keep 24 (by omega) (Or.inl ⟨by omega, by omega⟩) j hj
    rw [u64At_eq_of_mem_agree hagree]; exact hMemGmb_max.2
  have hMemEx_cred : HoldsU64 fExCpu.mem (e.cpu.reg 2#5 - 64#64 + 32#64).toNat (if credFlag m a then 1 else 0) := by
    have hcf : credFlag m a = HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ := by
      simp [credFlag, hFork]
    rw [hcf, show (e.cpu.reg 2#5 - 64#64 + 32#64).toNat = tmpExec by rw [hSpOff_nat 32 (by omega)]; dsimp only [tmpExec]; omega]
    exact hOutEx
  have hTailNoOut1 : ∀ i < 42, ¬Within a.out 8 (e.base + BitVec.ofNat 64 (32 + i)) := fun i hi hwo => by
    have hsz1 : bytes1.size = 74 := rfl
    apply hadmBase.dataApart _ hwo
    unfold image Within; rw [hTextBytes, hsz1]; have hnw := hPlaced76.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 32 + i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  have hMemEx_tail : ∀ i < 42, fExCpu.mem (e.base + BitVec.ofNat 64 (32 + i)) = tailByte i := fun i hi => by
    rw [hMem1 hNonStkEx (32 + i) (by omega), linkedByte1_tail hiG loG hiE loE i hi]
  -- Tail Phase (tailOff = 32)
  obtain ⟨fSail, fCpu, evsT, hWalkT, hLenT, hStkT, hPcT, hA0T, hPresT, hOutT, hUnchT, hReadsT, hWritesT, hCallsT⟩ :=
    eval_tail e m a hadmBase hEnt 32 (by decide) (by decide) hCR hPlaced76 hBase4 hImgRead76 hTailNoOut1
      fExSail fExCpu hBEx hAEx hPcEx (by rw [hSpEx]; exact hSp12)
      (fun r hr h2 => by rw [hPresEx r hr]; exact hPres12 r hr h2)
      hMemEx_val hMemEx_bal hMemEx_out hMemEx_max hMemEx_cred hMemEx_ra hNonStkEx hMemEx_tail
  let evsMid1 : List Event := [mkEvent s5 inst_addi4spn_24, mkEvent s6 (inst_auipc hiG), mkEvent s7 (inst_jalr loG)]
  let evsMid2 : List Event := [mkEvent fGmbCpu inst_ldsp_0_a0, mkEvent s9 inst_addi4spn_32, mkEvent s10 (inst_auipc hiE), mkEvent s11 (inst_jalr loE)]
  let evs := evsP ++ evsMid1 ++ evsGmb ++ evsMid2 ++ evsEx ++ evsT
  have hWalkExT : SailDWalk e.canRead 1 m12 s12 fSail fCpu (evsEx ++ evsT) := hWalkEx 0 fSail fCpu evsT hWalkT
  have hWalkMid2 : SailDWalk e.canRead 0 fGmbSail fGmbCpu fSail fCpu (evsMid2 ++ (evsEx ++ evsT)) :=
    SailDWalk.step (by decide) (by decide) hs8 h_our8 hA9'
      (SailDWalk.step (by decide) (by decide) hs9 h_our9 hA10'
        (SailDWalk.step rfl rfl hs10 h_our10 hA11'
          (SailDWalk.call rfl hs11 h_our11 hA12' hWalkExT)))
  have hWalkGmbRest : SailDWalk e.canRead 1 m8 s8 fSail fCpu (evsGmb ++ (evsMid2 ++ (evsEx ++ evsT))) :=
    hWalkGmb 0 fSail fCpu _ hWalkMid2
  have hWalkMid1 : SailDWalk e.canRead 0 m5 s5 fSail fCpu (evsMid1 ++ (evsGmb ++ (evsMid2 ++ (evsEx ++ evsT)))) :=
    SailDWalk.step (by decide) (by decide) hs5 h_our5 hA6'
      (SailDWalk.step rfl rfl hs6 h_our6 hA7'
        (SailDWalk.call rfl hs7 h_our7 hA8' hWalkGmbRest))
  have hWalk : SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs := by
    simpa only [evs, List.append_assoc] using hWalkP 0 fSail fCpu _ hWalkMid1
  have hLen : evs.length = stepBound m a := by
    simp only [evs, evsMid1, evsMid2, List.length_append, hLenP, List.length_cons, List.length_nil,
      hLenGmb, hLenEx, hLenT, stepBound, hFork, ↓reduceIte]; omega
  have hStk : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
    intro ev hev; simp only [evs, List.mem_append] at hev
    rcases hev with ((((hp | hm1) | hg) | hm2) | hex) | ht
    · exact hStkP ev hp
    · simp only [evsMid1, List.mem_cons, List.not_mem_nil, or_false] at hm1
      rcases hm1 with rfl | rfl | rfl
      · simpa [mkEvent, hSp5] using hSp64_sub128
      · simpa [mkEvent, hSp6] using hSp64_sub128
      · simpa [mkEvent, hSp7] using hSp64_sub128
    · exact hStkGmb ev hg
    · simp only [evsMid2, List.mem_cons, List.not_mem_nil, or_false] at hm2
      rcases hm2 with rfl | rfl | rfl | rfl
      · simpa [mkEvent, hSpGmb'] using hSp64_sub128
      · simpa [mkEvent, hSp9] using hSp64_sub128
      · simpa [mkEvent, hSp10] using hSp64_sub128
      · simpa [mkEvent, hSp11] using hSp64_sub128
    · exact hStkEx ev hex
    · exact hStkT ev ht
  have hFM2_0 : ((List.range 8).map (fun j => fGmbCpu.reg 2#5 + BitVec.ofNat 64 j)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩
    have hstk : stack e (fGmbCpu.reg 2#5 + BitVec.ofNat 64 j) := hSpFrameSub (off := 0) (len := 8) (by omega) _ (by
      unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hSpGmb', hSp64_nat, BitVec.toNat_ofNat,
        show j % 2 ^ 64 = j from Nat.mod_eq_of_lt (by omega),
        show ((e.cpu.reg 2#5).toNat - 64 + j) % 2 ^ 64 = (e.cpu.reg 2#5).toNat - 64 + j from Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hstk]
  have hReadsMid1 : dataBytes e false evsMid1 = [] := by
    have hda0 : dataAccessesAt s5 inst_addi4spn_24 = [] := rfl
    have hda1 : dataAccessesAt s6 (inst_auipc hiG) = [] := rfl
    have hda2 : dataAccessesAt s7 (inst_jalr loG) = [] := rfl
    dsimp only [evsMid1, dataBytes, mkEvent]; rw [hda0, hda1, hda2]; simp
  have hWritesMid1 : dataBytes e true evsMid1 = [] := by
    have hda0 : dataAccessesAt s5 inst_addi4spn_24 = [] := rfl
    have hda1 : dataAccessesAt s6 (inst_auipc hiG) = [] := rfl
    have hda2 : dataAccessesAt s7 (inst_jalr loG) = [] := rfl
    dsimp only [evsMid1, dataBytes, mkEvent]; rw [hda0, hda1, hda2]; simp
  have hReadsMid2 : dataBytes e false evsMid2 = [] := by
    have hda0 : dataAccessesAt fGmbCpu inst_ldsp_0_a0 = [⟨false, fGmbCpu.reg 2#5, 8⟩] := rfl
    have hda1 : dataAccessesAt s9 inst_addi4spn_32 = [] := rfl
    have hda2 : dataAccessesAt s10 (inst_auipc hiE) = [] := rfl
    have hda3 : dataAccessesAt s11 (inst_jalr loE) = [] := rfl
    dsimp only [evsMid2, dataBytes, mkEvent]; rw [hda0, hda1, hda2, hda3]; simp [DataAccess.addresses, hFM2_0]
  have hWritesMid2 : dataBytes e true evsMid2 = [] := by
    have hda0 : dataAccessesAt fGmbCpu inst_ldsp_0_a0 = [⟨false, fGmbCpu.reg 2#5, 8⟩] := rfl
    have hda1 : dataAccessesAt s9 inst_addi4spn_32 = [] := rfl
    have hda2 : dataAccessesAt s10 (inst_auipc hiE) = [] := rfl
    have hda3 : dataAccessesAt s11 (inst_jalr loE) = [] := rfl
    dsimp only [evsMid2, dataBytes, mkEvent]; rw [hda0, hda1, hda2, hda3]; simp
  have hTarget7 : targetAt s7 (inst_jalr loG) = some gmbBase := by
    change some (Sail.BitVec.update (s7.reg 1#5 + loG.signExtend 64) 0 0#1) = some gmbBase
    rw [sail_update_even _ hTarget7Mod, hRa7_add]
  have hTarget11 : targetAt s11 (inst_jalr loE) = some execBase := by
    change some (Sail.BitVec.update (s11.reg 1#5 + loE.signExtend 64) 0 0#1) = some execBase
    rw [sail_update_even _ hTarget11Mod, hRa11_add]
  have hCallsMid1 : calls e evsMid1 = ["lantern_get_max_effective_balance"] := by
    have ht0 : targetAt s5 inst_addi4spn_24 = none := rfl
    have ht1 : targetAt s6 (inst_auipc hiG) = none := rfl
    dsimp only [evsMid1, calls, mkEvent]; simp [ht0, ht1, hTarget7, hGmbName]
  have hCallsMid2 : calls e evsMid2 = ["lantern_has_execution_withdrawal_credential"] := by
    have ht0 : targetAt fGmbCpu inst_ldsp_0_a0 = none := rfl
    have ht1 : targetAt s9 inst_addi4spn_32 = none := rfl
    have ht2 : targetAt s10 (inst_auipc hiE) = none := rfl
    dsimp only [evsMid2, calls, mkEvent]; simp [ht0, ht1, ht2, hTarget11, hExecName]
  have hReads : dataBytes e false evs =
      (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
      ((if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])
        else
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])) ++
       (((List.range 8).map (fun k => addr (a.validator + 80) + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) ++
        ((List.range 8).map (fun k => addr a.balance + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)))) := by
    simp only [evs, dataBytes_append, hReadsP, hReadsMid1, hReadsGmb, hReadsMid2, hReadsEx, hReadsT, List.nil_append, List.append_assoc]
  have hWrites : dataBytes e true evs = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) := by
    simp only [evs, dataBytes_append, hWritesP, hWritesMid1, hWritesGmb, hWritesMid2, hWritesEx, hWritesT, List.nil_append]
  have hCalls : calls e evs =
      ["lantern_get_max_effective_balance",
       "lantern_has_compounding_withdrawal_credential",
       "lantern_is_compounding_withdrawal_credential",
       "lantern_has_execution_withdrawal_credential"] ++
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
        ["lantern_has_eth1_withdrawal_credential"]
      else
        ["lantern_has_eth1_withdrawal_credential",
         "lantern_has_compounding_withdrawal_credential",
         "lantern_is_compounding_withdrawal_credential"]) := by
    simp only [evs, calls_append, hCallsP, hCallsMid1, hCallsGmb, hCallsMid2, hCallsEx, hCallsT,
      List.nil_append, List.append_nil, hC1Name, hC2Name, hC3Name]
    split <;> rfl
  refine ⟨fSail, fCpu, evs, hWalk, hLen, hStk, hPcT, hA0T, hPresT, hOutT, hUnchT, hReads, hWrites, ?_, hCalls⟩
  intro c hc; rw [hCalls] at hc
  split at hc
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl | rfl) | rfl <;> simp [spec]
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp [spec]

private theorem variant_imageIdx_eq (v : Variant) (hv : v ∈ variants) (f : Fork) (hf : v.fork = some f) :
    v.imageIdx = if 5 ≤ f.number then 1 else 0 := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hf <;> rfl

private theorem readable_of_if48 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (p : Addr)
    (hp : p ∈ (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])) :
    spec.readable m a p := by
  by_cases h : image e (addr (a.validator + 48))
  · simp [h] at hp
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hp]
    exact Or.inl (by simpa only [BitVec.add_zero] using
      SailData.Mem.addr_within_sub hEnt.2.2.1 (off := 48) (by omega) (show 0 < 8 by omega))

private theorem readable_of_tail_reads (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (p : Addr)
    (hp : p ∈ ((List.range 8).map (fun k => addr (a.validator + 80) + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) ++
        ((List.range 8).map (fun k => addr a.balance + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p))) :
    spec.readable m a p := by
  simp only [List.mem_append, List.mem_filter, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨⟨k, hk, rfl⟩, _⟩ | ⟨⟨k, hk, rfl⟩, _⟩
  · exact Or.inl (SailData.Mem.addr_within_sub hEnt.2.2.1 (off := 80) (by omega) hk)
  · exact Or.inr (SailData.Mem.addr_within_sub hEnt.2.2.2.2.1 (off := 0) (by omega) hk)

private theorem execRun_eq_sailDWalk (e : Env) (a : Args) (hVar : VariantMatch e a.preset a.fork) :
    e.execRun = SailDWalk e.canRead 0 := by
  rcases hVar with ⟨_, _, _, _, ⟨_, h0⟩ | ⟨_, h1⟩⟩
  · exact h0.2.2.2.2.2.2.1
  · exact h1.2.2.2.2.2.2.1

set_option maxHeartbeats 1500000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hVar : VariantMatch e a.preset a.fork)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ (fSail : SailMachine) (fCpu : CPU) (evs : List Event),
      SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs ∧
      evs.length = stepBound m a ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      HoldsU64 fCpu.mem a.out (if isPartiallyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → fCpu.mem p = m p) ∧
      (∀ p ∈ dataBytes e false evs, spec.readable m a p) ∧
      dataBytes e false evs =
        (if 5 ≤ a.fork.number then
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
          ((if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
              (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])
            else
              (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
              (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)])) ++
           (((List.range 8).map (fun k => addr (a.validator + 80) + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) ++
            ((List.range 8).map (fun k => addr a.balance + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p))))
        else
          (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ++
          (((List.range 8).map (fun k => addr (a.validator + 80) + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)) ++
           ((List.range 8).map (fun k => addr a.balance + BitVec.ofNat 64 k)).filter (fun p => !decide (image e p)))) ∧
      dataBytes e true evs = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) ∧
      (∀ c ∈ calls e evs, c ∈ spec.callees) ∧
      calls e evs =
        (if 5 ≤ a.fork.number then
          ["lantern_get_max_effective_balance",
           "lantern_has_compounding_withdrawal_credential",
           "lantern_is_compounding_withdrawal_credential",
           "lantern_has_execution_withdrawal_credential"] ++
          (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
            ["lantern_has_eth1_withdrawal_credential"]
          else
            ["lantern_has_eth1_withdrawal_credential",
             "lantern_has_compounding_withdrawal_credential",
             "lantern_is_compounding_withdrawal_credential"])
        else
          ["lantern_has_eth1_withdrawal_credential"]) := by
  rcases hVar with ⟨v, hvMem, _hp, hf, hbranch⟩
  have hIdx := variant_imageIdx_eq v hvMem a.fork hf
  by_cases hfk : 5 ≤ a.fork.number
  · simp only [hfk, ↓reduceIte] at hIdx; rw [hIdx] at hbranch
    have hImg1 : HasImage1 e := by
      rcases hbranch with ⟨h0, _⟩ | ⟨_, h1⟩
      · simp at h0
      · exact h1
    obtain ⟨fSail, fCpu, evs, hW, hL, hS, hP, hA, hPr, hO, hU, hR, hWr, hCaSub, hCa⟩ :=
      eval_branch1 e m a hImg1 hadmBase hEnt hfk
    refine ⟨fSail, fCpu, evs, hW, hL, hS, hP, hA, hPr, hO, hU, ?_, ?_, hWr, hCaSub, ?_⟩
    · intro p hp; rw [hR, List.mem_append, List.mem_append] at hp
      rcases hp with h48 | (h1 | htl)
      · exact readable_of_if48 e m a hEnt p h48
      · by_cases he1 : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true
        · simp only [he1, ↓reduceIte] at h1; exact readable_of_if48 e m a hEnt p h1
        · simp only [he1, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h1
          rcases h1 with h1a | h1b
          · exact readable_of_if48 e m a hEnt p h1a
          · exact readable_of_if48 e m a hEnt p h1b
      · exact readable_of_tail_reads e m a hEnt p htl
    · rw [hR]; simp [hfk]
    · rw [hCa]; simp [hfk]
  · simp only [hfk, ↓reduceIte] at hIdx; rw [hIdx] at hbranch
    have hImg0 : HasImage0 e := by
      rcases hbranch with ⟨_, h0⟩ | ⟨h1, _⟩
      · exact h0
      · simp at h1
    obtain ⟨fSail, fCpu, evs, hW, hL, hS, hP, hA, hPr, hO, hU, hR, hWr, hCaSub, hCa⟩ :=
      eval_branch0 e m a hImg0 hadmBase hEnt hfk
    refine ⟨fSail, fCpu, evs, hW, hL, hS, hP, hA, hPr, hO, hU, ?_, ?_, hWr, hCaSub, ?_⟩
    · intro p hp; rw [hR, List.mem_append] at hp
      rcases hp with h48 | htl
      · exact readable_of_if48 e m a hEnt p h48
      · exact readable_of_tail_reads e m a hEnt p htl
    · rw [hR]; simp [hfk]
    · rw [hCa]; simp [hfk]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt hadm
  change Lantern.Proofs.RISCV64.Contract.Env at e
  rcases hadm with ⟨⟨_, hadmBase⟩, hVar⟩
  have hExecEq := execRun_eq_sailDWalk e a hVar
  obtain ⟨ms, f, evs, hWalk, hLen, hStkLe, hPcRet, hA0Ret, hPresRet, hMemOut, hMemUnch,
      hReadsSub, _hReads, hWrites, hCallsSub, _hCalls⟩ :=
    eval_fn e m a hVar hadmBase hEnt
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
    exact SailData.Mem.addr_within_sub hEnt.2.2.2.2.2.2.1 (off := 0) (by omega) hk
  · intro p hp; exact Or.inl (hReadsSub p hp)
  · intro p hnw _ hns; exact hMemUnch p hnw hns
  · intro _ p hst; cases hst
  · intro _; rfl
  · exact hCallsSub
  · simp only [project, stackUse, spec]
    apply foldl_max_le _ 0 128 (by omega)
    intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨ev, hev, rfl⟩
    exact hStkLe ev hev
  · simp only [project, hLen]; exact Nat.le_refl _
  · simp only [project]; trivial

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub hmemPub hex1 hex2
  change Lantern.Proofs.RISCV64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨⟨_, hadm1_base⟩, hVar1⟩
  rcases hadm2 with ⟨⟨_, hadm2_base⟩, hVar2⟩
  obtain ⟨ms1, f1', evs1, hw1, hlen1, _, _, _, _, _, _, _, hreads1, hwrites1, _, hcalls1⟩ :=
    eval_fn e₁ m₁ a hVar1 hadm1_base he1
  obtain ⟨ms2, f2', evs2, hw2, hlen2, _, _, _, _, _, _, _, hreads2, hwrites2, _, hcalls2⟩ :=
    eval_fn e₂ m₂ a hVar2 hadm2_base he2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  have hExecEq1 := execRun_eq_sailDWalk e₁ a hVar1
  have hExecEq2 := execRun_eq_sailDWalk e₂ a hVar2
  rw [hExecEq1] at hw1'
  rw [hExecEq2] at hw2'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw1' hw1
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw2' hw2
  rcases hpub with ⟨hbase, htext, _, hbound, _, _, hsp, _⟩
  have him : ∀ p, image e₁ p ↔ image e₂ p := fun p => by simp [image, hbase, htext]
  have hm48 : m₁ (addr (a.validator + 48)) = m₂ (addr (a.validator + 48)) := by
    apply hmemPub
    · exact Or.inl (by simpa only [BitVec.add_zero] using
        SailData.Mem.addr_within_sub he1.2.2.1 (off := 48) (by omega) (show 0 < 8 by omega))
    · intro h; cases h
  have hmVal80 : ∀ j < 8, m₁ (addr (a.validator + 80 + j)) = m₂ (addr (a.validator + 80 + j)) := fun j hj => by
    apply hmemPub
    · exact Or.inl (by
        have hvf := he1.2.2.1; unfold Fits at hvf
        simpa only [SailData.Mem.addr_add_nat (a.validator + 80) j (by omega)] using
          SailData.Mem.addr_within_sub he1.2.2.1 (off := 80) (by omega) hj)
    · intro h; cases h
  have hmBal : ∀ j < 8, m₁ (addr (a.balance + j)) = m₂ (addr (a.balance + j)) := fun j hj => by
    apply hmemPub
    · exact Or.inr (by
        have hbf := he1.2.2.2.2.1; unfold Fits at hbf
        simpa only [Nat.add_zero, SailData.Mem.addr_add_nat a.balance j (by omega)] using
          SailData.Mem.addr_within_sub he1.2.2.2.2.1 (off := 0) (by omega) hj)
    · intro h; cases h
  have hEth1Eq : HasEth1WithdrawalCredential.hasEth1Bool m₁ ⟨a.validator, a.out⟩ =
      HasEth1WithdrawalCredential.hasEth1Bool m₂ ⟨a.validator, a.out⟩ := by
    simp only [HasEth1WithdrawalCredential.hasEth1Bool_eq, hm48]
  have hCompEq : HasCompoundingWithdrawalCredential.hasCompoundingBool m₁ ⟨a.validator, a.out⟩ =
      HasCompoundingWithdrawalCredential.hasCompoundingBool m₂ ⟨a.validator, a.out⟩ := by
    simp only [HasCompoundingWithdrawalCredential.hasCompoundingBool_eq, hm48]
  have hMaxEffEq : maxEffVal m₁ a = maxEffVal m₂ a := by
    unfold maxEffVal; split
    · rw [GetMaxEffectiveBalance.maxEffectiveBalance_eq _ _ _ a.out,
        GetMaxEffectiveBalance.maxEffectiveBalance_eq _ _ _ a.out, hCompEq]
    · rfl
  have hU64Val80Eq : u64At m₁ (a.validator + 80) = u64At m₂ (a.validator + 80) := u64At_eq_of_mem_agree hmVal80
  have hU64BalEq : u64At m₁ a.balance = u64At m₂ a.balance := u64At_eq_of_mem_agree hmBal
  have hTailEq : tailExtraSteps m₁ a = tailExtraSteps m₂ a := by
    simp only [tailExtraSteps, hU64Val80Eq, hMaxEffEq, hU64BalEq]
  have hCompEq0 : HasCompoundingWithdrawalCredential.hasCompoundingBool m₁ ⟨a.validator, 0⟩ =
      HasCompoundingWithdrawalCredential.hasCompoundingBool m₂ ⟨a.validator, 0⟩ := by
    simp only [HasCompoundingWithdrawalCredential.hasCompoundingBool_eq, hm48]
  have hEth1Eq0 : HasEth1WithdrawalCredential.hasEth1Bool m₁ ⟨a.validator, 0⟩ =
      HasEth1WithdrawalCredential.hasEth1Bool m₂ ⟨a.validator, 0⟩ := by
    simp only [HasEth1WithdrawalCredential.hasEth1Bool_eq, hm48]
  have hStepGmbEq : Lantern.RISCV64.lantern_get_max_effective_balance.stepBound m₁ ⟨a.preset, a.validator, 0⟩ =
      Lantern.RISCV64.lantern_get_max_effective_balance.stepBound m₂ ⟨a.preset, a.validator, 0⟩ := by
    simp only [Lantern.Proofs.RISCV64.lantern_get_max_effective_balance.stepBound, hCompEq0]
  have hStepExecEq : Lantern.RISCV64.lantern_has_execution_withdrawal_credential.stepBound m₁ ⟨a.validator, 0⟩ =
      Lantern.RISCV64.lantern_has_execution_withdrawal_credential.stepBound m₂ ⟨a.validator, 0⟩ := by
    simp only [Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.stepBound, hEth1Eq0]
  have hStepEq : stepBound m₁ a = stepBound m₂ a := by
    simp only [stepBound, hStepGmbEq, hStepExecEq, hTailEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [project, hreads1, hreads2, hEth1Eq, decide_eq_decide.mpr (him _)]
  · simp only [project, hwrites1, hwrites2]
  · simp only [project, hcalls1, hcalls2, hEth1Eq]
  · rfl
  · simp only [project, hlen1, hlen2, hStepEq]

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
private def nvHi1 : BitVec 20 := 0#20
private def nvLo1 : BitVec 12 := 0x0e6#12
private def nvRa : Addr := 0x80000400#64
private def nvVal : Nat := 0x80001000
private def nvBal : Nat := 0x80001200
private def nvOut : Nat := 0x80001400
private def nvSp : Addr := 0x80002000#64
private def nvArgs : Args := ⟨.mainnet, .capella, nvVal, nvBal, nvOut⟩

private def nvCallerBytes : List (BitVec 8) :=
  (List.range 76).map (linkedByte0 nvHi1 nvLo1)

private theorem nvCallerBytes_length : nvCallerBytes.length = 76 := by
  simp [nvCallerBytes]

private theorem nvCallerBytes_eq (i : Nat) (hi : i < 76) :
    nvCallerBytes[i]' (by rw [nvCallerBytes_length]; exact hi) = linkedByte0 nvHi1 nvLo1 i := by
  simp [nvCallerBytes]

private def nvC1Bytes : List (BitVec 8) :=
  (List.range 16).map (fun i => C1Bytes[i]!.toBitVec)

private theorem nvC1Bytes_length : nvC1Bytes.length = 16 := by simp [nvC1Bytes]

private theorem nvC1Bytes_eq (i : Nat) (hi : i < 16) :
    nvC1Bytes[i]' (by rw [nvC1Bytes_length]; exact hi) = C1Bytes[i]!.toBitVec := by
  simp [nvC1Bytes]

private def nvMem : Lantern.Reference.Memory := fun p =>
  let n := p.toNat
  if 0x80000000 ≤ n ∧ n < 0x80000000 + 76 then nvCallerBytes[n - 0x80000000]!
  else if 0x80000100 ≤ n ∧ n < 0x80000100 + 16 then nvC1Bytes[n - 0x80000100]!
  else 0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillBytes (fillZeros ∅ 0x80000000 0x2000) 0x80000000 nvCallerBytes) 0x80000100 nvC1Bytes

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvVal
      else if r = 11#5 then addr nvBal
      else if r = 12#5 then addr nvOut
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private def canReadPred (a : Addr) (w : Nat) : Bool :=
  decide (0x80000000 ≤ a.toNat ∧ a.toNat + w ≤ 0x80002000)

private def canWritePred (a : Addr) (w : Nat) : Bool :=
  decide (0x80000000 ≤ a.toNat ∧ a.toNat + w ≤ 0x80002000 ∧ ∀ k < w,
    ¬Within nvBase.toNat 76 (a + BitVec.ofNat 64 k) ∧
    ¬Within nvC1Base.toNat 16 (a + BitVec.ofNat 64 k))

private def nvCalleeName (p : Addr) : String :=
  if p = nvC1Base then "lantern_has_eth1_withdrawal_credential" else ""

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees canReadPred nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  have hwin : 0x80000000 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80002000 := of_decide_eq_true hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  by_cases h1 : 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 16
  · have hlen : p.toNat - 0x80000100 < nvC1Bytes.length := by rw [nvC1Bytes_length]; omega
    have hit := fillBytes_get?_hit
      (fillBytes (fillZeros ∅ 0x80000000 0x2000) 0x80000000 nvCallerBytes)
      0x80000100 nvC1Bytes (p.toNat - 0x80000100) hlen
    rw [show 0x80000100 + (p.toNat - 0x80000100) = p.toNat by omega] at hit
    rw [hit]
    dsimp only [nvMem]
    have h0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 76) := by omega
    simp only [h0, h1, and_self, ↓reduceIte]
    exact congrArg some (list_getElem!_eq nvC1Bytes (p.toNat - 0x80000100) hlen).symm
  · rw [fillBytes_get?_miss _ 0x80000100 nvC1Bytes p.toNat (by rw [nvC1Bytes_length]; omega)]
    by_cases h0 : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 76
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
      simp [nvMem, h0, h1]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBytesLen : bytes0.size = 76 := rfl
  have hC1Len : C1Bytes.size = 16 := rfl
  have hnvBase : nvBase.toNat = 0x80000000 := rfl
  have hnvC1 : nvC1Base.toNat = 0x80000100 := rfl
  have hnvSp : nvSp.toNat = 0x80002000 := rfl
  have hnvReg2 : nvCpu.reg 2 = nvSp := rfl
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 128
      calleeName := nvCalleeName
      view := StateAgrees canReadPred nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase 76 ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte0 nvHi1 nvLo1 i
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → canReadPred p 1 = true
      canRead := canReadPred
      canWrite := canWritePred
      execRun := SailDWalk canReadPred 0 }
  have hentry : spec.entry nvMem nvArgs := by
    change entry nvMem nvArgs
    unfold entry isSupportedFork Fits Apart nvArgs nvVal nvBal nvOut
    decide
  refine ⟨e, nvMem, nvArgs, hentry, ⟨trivial, ?_⟩, ⟨⟨none, .mainnet, some .capella, 0⟩, by decide, rfl, rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
  · refine ⟨nvSail_board, nvSail_view,
      ⟨by unfold RAMWindow; rw [hnvBase]; omega, by decide, ?_⟩,
      ?_, fun _ => rfl, by simp [e, nvCpu, nvBase], by decide, ?_, ?_, by decide, rfl, ?_,
      by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hi' : i < 76 := by simpa [hBytesLen] using hi
      change nvMem (nvBase + BitVec.ofNat 64 i) = linkedByte0 nvHi1 nvLo1 i
      have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by simp [nvBase]; omega
      have h0 : 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + 76 := by omega
      dsimp only [nvMem]; rw [hnat]; simp only [h0, and_self, ↓reduceIte]
      rw [show 0x80000000 + i - 0x80000000 = i by omega, list_getElem!_eq nvCallerBytes i (by rw [nvCallerBytes_length]; exact hi')]
      exact nvCallerBytes_eq i hi'
    · intro p hp
      simp only [Within, hBytesLen] at hp; rw [hnvBase] at hp
      exact decide_eq_true (by omega)
    · intro i hi
      simp [argsList] at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
    · intro x hx
      simp [argsList, nvArgs, nvVal, nvBal, nvOut] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    · simp only [spec]; change 0x80000000 + 128 ≤ (nvCpu.reg 2).toNat ∧ (nvCpu.reg 2).toNat ≤ 0x100000000
      rw [hnvReg2, hnvSp]; omega
    · intro p hst
      simp only [e, stack, hnvReg2, nvArgs, nvVal, nvBal, nvOut, spec, readable, writable, Within, image, hBytesLen] at hst ⊢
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
      rw [hpk, hnvBase, hnvC1]; omega
    · intro p hr
      simp only [spec, readable, Within, nvArgs, nvVal, nvBal] at hr
      rcases hr with hr | hr <;> exact decide_eq_true (by omega)
    · intro p hw
      simp only [spec, writable, Within, nvArgs, nvOut] at hw
      refine ⟨decide_eq_true (by omega), ?_⟩
      simp only [e, canWritePred, decide_eq_true_eq]
      refine ⟨by omega, by omega, ?_⟩
      intro k hk
      unfold Within
      have hpk : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hpk, hnvBase, hnvC1]; omega
  · refine ⟨rfl, rfl, rfl, rfl, rfl,
      fun _ ha => by have h := of_decide_eq_true ha; unfold RAMWindow; omega, rfl,
      nvC1Base, nvHi1, nvLo1, rfl, by simp [e, nvCalleeName], by decide, rfl,
      by unfold RAMWindow; rw [hnvC1]; omega, by decide,
      fun p hp => by
        unfold Within at hp; rw [hnvC1] at hp
        refine ⟨decide_eq_true (by omega), ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2]; rw [hnvSp]; omega
        · simp only [e, image, Within, hBytesLen]; rw [hnvBase]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]
          intro ⟨_, _, h⟩
          have h0 := h 0 (by omega); simp only [BitVec.add_zero] at h0
          apply h0.2; unfold Within; rw [hnvC1]; exact hp,
      fun i hi => by
        have hi' : i < 16 := by simpa [hC1Len] using hi
        change nvMem (nvC1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec
        have hnat : (nvC1Base + BitVec.ofNat 64 i).toNat = 0x80000100 + i := by simp [nvC1Base]; omega
        have h0 : ¬(0x80000000 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000000 + 76) := by omega
        have h1 : 0x80000100 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000100 + 16 := by omega
        dsimp only [nvMem]; rw [hnat]; simp only [h0, h1, and_self, ↓reduceIte]
        rw [show 0x80000100 + i - 0x80000100 = i by omega, list_getElem!_eq nvC1Bytes i (by rw [nvC1Bytes_length]; exact hi')]
        exact nvC1Bytes_eq i hi'⟩

end Witness
end Lantern.Proofs.RISCV64.lantern_is_partially_withdrawable_validator

namespace Lantern.RISCV64.lantern_is_partially_withdrawable_validator

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsPartiallyWithdrawableValidator.Args :=
  Lantern.Proofs.RISCV64.lantern_is_partially_withdrawable_validator.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.IsPartiallyWithdrawableValidator.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_is_partially_withdrawable_validator.stepBound

theorem equal :
    Lantern.Reference.IsPartiallyWithdrawableValidator.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_is_partially_withdrawable_validator.equal

theorem publicTrace :
    Lantern.Reference.IsPartiallyWithdrawableValidator.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_is_partially_withdrawable_validator.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.IsPartiallyWithdrawableValidator.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_is_partially_withdrawable_validator.nonVacuity

end Lantern.RISCV64.lantern_is_partially_withdrawable_validator

end
