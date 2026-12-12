import LanternReference.CompressedLen
import LanternReference.MaxMessageSize
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compressed_lenImage
import LanternModels.RISCV64.lantern_max_message_sizeImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_compressed_len.Equal

/-!
# Equality Proof: `lantern_max_message_size` on RISC-V (`RV64GC`, LP64D)

Genuine Sail-based formal verification for `lantern_max_message_size`
(60 bytes, `R_RISCV_CALL_PLT` to `lantern_compressed_len` at `+0xa`,
`R_RISCV_RVC_JUMP` at `+0x12` to `.local+0x34`,
`R_RISCV_BRANCH` at `+0x18` to `.local+0x34`,
`R_RISCV_BRANCH` at `+0x20` to `.local+0x26`),
composing directly with `Lantern.RISCV64.lantern_compressed_len.equal`.
Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard Lean axioms only.
-/

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_max_message_size

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_max_message_size
open Lantern.Reference
open Lantern.Reference.MaxMessageSize
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.MaxMessageSize.spec
abbrev argsList := Lantern.Reference.MaxMessageSize.argsList

private abbrev cLinkedByte := Lantern.Proofs.RISCV64.lantern_compressed_len.linkedByte

/-! ## Linked Code Image (`bytes0`, 60 bytes, 4 relocations) -/

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| 0x00000097#32

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| 0x000080e7#32

def linkedByte (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : BitVec 8 :=
  if 10 ≤ i ∧ i < 14 then (auipcWord hi).extractLsb' (8 * (i - 10)) 8
  else if 14 ≤ i ∧ i < 18 then (jalrWord lo).extractLsb' (8 * (i - 14)) 8
  else if i = 18 then 0x8d#8
  else if i = 19 then 0xe1#8
  else if i = 24 then 0x63#8
  else if i = 25 then 0xee#8
  else if i = 26 then 0xa2#8
  else if i = 27 then 0x00#8
  else if i = 32 then 0x63#8
  else if i = 33 then 0xf3#8
  else if i = 34 then 0x62#8
  else if i = 35 then 0x00#8
  else if h : i < bytes0.size then bytes0[i].toBitVec else 0#8

/-! ## Decoded Instructions & Symbolic CPU Transitions -/

private abbrev iCaddiSpSub   : instruction := .Make_instruction_C (.C_ADDI (0x20#6, .Regidx 2#5))
private abbrev iSdsp2_1      : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 1#5))
private abbrev iSdsp0_11     : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5))
private abbrev iLd336_10     : instruction := .Make_instruction_L (.LOAD (336#12, .Regidx 10#5, .Regidx 10#5, false, 8))
private abbrev iAuipc (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
private abbrev iJalr  (lo : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
private abbrev iCbnez        : instruction := .Make_instruction_C (.C_BNEZ (17#8, .Cregidx 3#3))
private abbrev iAddi5_10     : instruction := .Make_instruction_I (.ITYPE (1024#12, .Regidx 10#5, .Regidx 5#5, .ADDI))
private abbrev iBltu         : instruction := .Make_instruction_B (.BTYPE (28#13, .Regidx 10#5, .Regidx 5#5, .BLTU))
private abbrev iLui6         : instruction := .Make_instruction_U (.UTYPE (0x100#20, .Regidx 6#5, .LUI))
private abbrev iBgeu         : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 6#5, .Regidx 5#5, .BGEU))
private abbrev iCmv5_6       : instruction := .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 6#5))
private abbrev iLdsp0_11     : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5))
private abbrev iSd0_5_11     : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8))
private abbrev iCli10_0      : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iCli10_4      : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))
private abbrev iLdsp2_1      : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 1#5))
private abbrev iAddi16spAdd  : instruction := .Make_instruction_C (.C_ADDI16SP 2#6)
private abbrev iJrRa         : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

-- Callee (`lantern_compressed_len`) instructions
private abbrev c_iCli5_6   : instruction := .Make_instruction_C (.C_LI (6#6, .Regidx 5#5))
private abbrev c_iDivu     : instruction := .Make_instruction_D (.DIV (.Regidx 5#5, .Regidx 10#5, .Regidx 5#5, true))
private abbrev c_iAddi6_32 : instruction := .Make_instruction_I (.ITYPE (32#12, .Regidx 10#5, .Regidx 6#5, .ADDI))
private abbrev c_iCli11_1  : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 11#5))
private abbrev c_iBltu     : instruction := .Make_instruction_B (.BTYPE (12#13, .Regidx 10#5, .Regidx 6#5, .BLTU))
private abbrev c_iAdd10    : instruction := .Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 6#5, .Regidx 10#5, .ADD))
private abbrev c_iSltu11   : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 10#5, .Regidx 11#5, .SLTU))

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 1#5)) => [⟨true, s.reg 2#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5)) => [⟨true, s.reg 2#5, 8⟩]
  | .Make_instruction_L (.LOAD (336#12, .Regidx 10#5, .Regidx 10#5, false, 8)) => [⟨false, s.reg 10#5 + 336#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5)) => [⟨false, s.reg 2#5, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8)) => [⟨true, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 1#5)) => [⟨false, s.reg 2#5 + 16#64, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI (0x20#6, .Regidx 2#5)) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + ((0x20#6 : BitVec 6).signExtend 64))
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 1#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 16#64) (s.reg 1#5) }
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5) (s.reg 11#5) }
  | .Make_instruction_L (.LOAD (336#12, .Regidx 10#5, .Regidx 10#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 10#5 (read64Mem s.mem (s.reg 10#5 + 336#64))
  | .Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)) =>
      { cpuPut s 1#5 (cpuAdvance s 4).pc with
        pc := Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1 }
  | .Make_instruction_C (.C_BNEZ (17#8, .Cregidx 3#3)) =>
      { s with pc := if s.reg 11#5 ≠ 0#64 then s.pc + 34#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_I (.ITYPE (1024#12, .Regidx 10#5, .Regidx 5#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 5#5 (s.reg 10#5 + 1024#64)
  | .Make_instruction_B (.BTYPE (28#13, .Regidx 10#5, .Regidx 5#5, .BLTU)) =>
      { s with pc := if (s.reg 5#5).toNat < (s.reg 10#5).toNat then s.pc + 28#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_U (.UTYPE (0x100#20, .Regidx 6#5, .LUI)) =>
      cpuPut (cpuAdvance s 4) 6#5 0x100000#64
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 6#5, .Regidx 5#5, .BGEU)) =>
      { s with pc := if (s.reg 6#5).toNat ≤ (s.reg 5#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (s.reg 6#5)
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 2#5))
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 5#5) }
  | .Make_instruction_C (.C_LI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64)
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 1#5)) =>
      cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 16#64))
  | .Make_instruction_C (.C_ADDI16SP 2#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (((2#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | .Make_instruction_D (.DIV (.Regidx 5#5, .Regidx 10#5, .Regidx 5#5, true)) =>
      cpuPut (cpuAdvance s 4) 5#5 (BitVec.ofNat 64 ((s.reg 10#5).toNat / (s.reg 5#5).toNat))
  | .Make_instruction_I (.ITYPE (32#12, .Regidx 10#5, .Regidx 6#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 6#5 (s.reg 10#5 + 32#64)
  | .Make_instruction_B (.BTYPE (12#13, .Regidx 10#5, .Regidx 6#5, .BLTU)) =>
      { s with pc := if (s.reg 6#5).toNat < (s.reg 10#5).toNat then s.pc + 12#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 6#5, .Regidx 10#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 10#5 (s.reg 6#5 + s.reg 5#5)
  | .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 10#5, .Regidx 11#5, .SLTU)) =>
      cpuPut (cpuAdvance s 4) 11#5 (if (s.reg 10#5).toNat < (s.reg 6#5).toNat then 1 else 0)
  | _ => s

private theorem cpuStep_caddiSpSub (s : CPU) :
    cpuStep s iCaddiSpSub = cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + ((0x20#6 : BitVec 6).signExtend 64)) := rfl

private theorem cpuStep_addi16spAdd (s : CPU) :
    cpuStep s iAddi16spAdd =
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (((2#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) := rfl

private theorem cpuStep_auipc (s : CPU) (hi : BitVec 20) :
    cpuStep s (iAuipc hi) = cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) := rfl

private theorem cpuStep_jalr (s : CPU) (lo : BitVec 12) :
    cpuStep s (iJalr lo) =
      { cpuPut s 1#5 (cpuAdvance s 4).pc with
        pc := Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 } := rfl

private theorem cpuStep_jalr_reg (s : CPU) (lo : BitVec 12) (r : Reg) :
    (cpuStep s (iJalr lo)).reg r = (cpuPut s 1#5 (cpuAdvance s 4).pc).reg r := rfl

private theorem cpuPut_pc (s : CPU) (r : Reg) (v : Addr) : (cpuPut s r v).pc = s.pc := by dsimp [cpuPut, writeRegCpu]; split <;> rfl
private theorem cpuPut_mem (s : CPU) (r : Reg) (v : Addr) : (cpuPut s r v).mem = s.mem := by dsimp [cpuPut, writeRegCpu]; split <;> rfl
private theorem cpuAdvance_pc (s : CPU) (n : Nat) : (cpuAdvance s n).pc = s.pc + BitVec.ofNat 64 n := rfl
private theorem cpuAdvance_mem (s : CPU) (n : Nat) : (cpuAdvance s n).mem = s.mem := rfl
private theorem with_pc_mem (s : CPU) (pc' : Addr) : ({ s with pc := pc' } : CPU).mem = s.mem := rfl
private theorem with_pc_reg (s : CPU) (pc' : Addr) (r : Reg) : ({ s with pc := pc' } : CPU).reg r = s.reg r := rfl
private theorem with_mem_pc (s : CPU) (m' : Lantern.Reference.Memory) : ({ s with mem := m' } : CPU).pc = s.pc := rfl
private theorem with_mem_reg (s : CPU) (m' : Lantern.Reference.Memory) (r : Reg) : ({ s with mem := m' } : CPU).reg r = s.reg r := rfl
private theorem with_pc_pc (s : CPU) (pc' : Addr) : ({ s with pc := pc' } : CPU).pc = pc' := rfl
private theorem cpuStep_sd0_5_11_mem (s : CPU) : (cpuStep s iSd0_5_11).mem = store64Mem s.mem (s.reg 11#5) (s.reg 5#5) := rfl

private theorem cpuStep_sdsp2_1 (s : CPU) :
    cpuStep s iSdsp2_1 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 16#64) (s.reg 1#5) } := rfl

private theorem cpuStep_sdsp0_11 (s : CPU) :
    cpuStep s iSdsp0_11 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5) (s.reg 11#5) } := rfl

private theorem cpuStep_ld336_10 (s : CPU) :
    cpuStep s iLd336_10 = cpuPut (cpuAdvance s 4) 10#5 (read64Mem s.mem (s.reg 10#5 + 336#64)) := rfl

private theorem cpuStep_cbnez (s : CPU) :
    cpuStep s iCbnez = { s with pc := if s.reg 11#5 ≠ 0#64 then s.pc + 34#64 else (cpuAdvance s 2).pc } := rfl

private theorem cpuStep_addi5_10 (s : CPU) :
    cpuStep s iAddi5_10 = cpuPut (cpuAdvance s 4) 5#5 (s.reg 10#5 + 1024#64) := rfl

private theorem cpuStep_bltu (s : CPU) :
    cpuStep s iBltu = { s with pc := if (s.reg 5#5).toNat < (s.reg 10#5).toNat then s.pc + 28#64 else (cpuAdvance s 4).pc } := rfl

private theorem cpuStep_lui6 (s : CPU) :
    cpuStep s iLui6 = cpuPut (cpuAdvance s 4) 6#5 0x100000#64 := rfl

private theorem cpuStep_bgeu (s : CPU) :
    cpuStep s iBgeu = { s with pc := if (s.reg 6#5).toNat ≤ (s.reg 5#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc } := rfl

private theorem cpuStep_cmv5_6 (s : CPU) :
    cpuStep s iCmv5_6 = cpuPut (cpuAdvance s 2) 5#5 (s.reg 6#5) := rfl

private theorem cpuStep_ldsp0_11 (s : CPU) :
    cpuStep s iLdsp0_11 = cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 2#5)) := rfl

private theorem cpuStep_sd0_5_11 (s : CPU) :
    cpuStep s iSd0_5_11 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 5#5) } := rfl

private theorem cpuStep_cli10_0 (s : CPU) :
    cpuStep s iCli10_0 = cpuPut (cpuAdvance s 2) 10#5 ((0#6 : BitVec 6).signExtend 64) := rfl

private theorem cpuStep_cli10_4 (s : CPU) :
    cpuStep s iCli10_4 = cpuPut (cpuAdvance s 2) 10#5 ((4#6 : BitVec 6).signExtend 64) := rfl

private theorem cpuStep_ldsp2_1 (s : CPU) :
    cpuStep s iLdsp2_1 = cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 16#64)) := rfl

private theorem cpuStep_jrRa (s : CPU) :
    cpuStep s iJrRa = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

def targetAt (s : CPU) : instruction → Option Addr
  | .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)) =>
      some (Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1)
  | _ => none

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

def isRet (i : instruction) : Bool :=
  match i with
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def isCall (i : instruction) : Bool :=
  match i with
  | .Make_instruction_J (.JALR (_, .Regidx 1#5, .Regidx 1#5)) => true
  | _ => false

/-- Sail operational execution trace predicate. -/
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
      obtain ⟨rfl, rfl, rfl⟩ := ih rest₂; exact ⟨rfl, rfl, rfl⟩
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
      obtain ⟨rfl, rfl, rfl⟩ := ih rest₂; exact ⟨rfl, rfl, rfl⟩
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
      obtain ⟨rfl, rfl, rfl⟩ := ih rest₂; exact ⟨rfl, rfl, rfl⟩

/-! ## Environment Fixing, Machine, and Exact Step Bound -/

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = (ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  ∃ cBase : Addr, ∃ hi : BitVec 20, ∃ lo : BitVec 12,
    relocations0 = [
      ⟨0xa, "lantern_compressed_len", "R_RISCV_CALL_PLT"⟩,
      ⟨0x12, ".local+0x34", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x18, ".local+0x34", "R_RISCV_BRANCH"⟩,
      ⟨0x20, ".local+0x26", "R_RISCV_BRANCH"⟩
    ] ∧
    e.calleeName cBase = "lantern_compressed_len" ∧
    (e.base + 10#64 + (hi.signExtend 64 <<< 12)) + lo.signExtend 64 = cBase ∧
    e.placed = (RAMWindow e.base (bytes0.size + 2) ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i) ∧
    e.canRead (e.base + 60#64) 1 = true ∧ e.canRead (e.base + 61#64) 1 = true ∧
    RAMWindow cBase 28 ∧ cBase.toNat % 4 = 0 ∧
    (∀ i < 26, e.cpu.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i) ∧
    (∀ p, Within cBase.toNat 28 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p)

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  6 + (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 6 else 8) +
    (if 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) then 5
     else if 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) then 7
     else if 1048576 ≤ framedNat (maxPayloadSizeAt m a.config) then 11
     else 12)

/-! ## Generic Sail & BitVec Helpers -/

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
    BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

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

private theorem or_add_of_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hmul : a * 2 ^ k = a <<< k := (Nat.shiftLeft_eq a k).symm
  rw [hmul, Nat.shiftLeft_add_eq_or_of_lt hb]

private theorem isRVC_of_low3 (b1 b0 : BitVec 8) (h : b0.toNat % 4 = 3) :
    isRVC (b1.append b0) = false := by
  have hextr : Sail.BitVec.extractLsb (b1.append b0) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.extractLsb' 0 2 (b1 ++ b0)).toNat = 3
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
      BitVec.toNat_append, Nat.shiftLeft_eq]
    have hlt : b0.toNat < 2 ^ 8 := b0.isLt
    rw [or_add_of_lt (a := b1.toNat) (b := b0.toNat) (k := 8) hlt]
    omega
  unfold isRVC
  rw [hextr]
  rfl

private theorem auipcWord_toNat (hi20 : BitVec 20) :
    (auipcWord hi20).toNat = hi20.toNat * 4096 + 0x97 := by
  have h1 : (auipcWord hi20).toNat = (hi20.setWidth 32 <<< 12).toNat ||| 0x97 := rfl
  have h2 : (hi20.setWidth 32 <<< 12).toNat = hi20.toNat * 4096 := by
    have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  exact or_add_of_lt (a := hi20.toNat) (b := 0x97) (k := 12) (by omega)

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
  exact or_add_of_lt (a := lo12.toNat) (b := 0x80e7) (k := 20) (by omega)

private theorem auipc_low_mod4 (hi20 : BitVec 20) :
    ((auipcWord hi20).extractLsb' 0 8).toNat % 4 = 3 := by
  simp [BitVec.extractLsb', BitVec.toNat_ofNat, auipcWord_toNat]
  omega

private theorem jalr_low_mod4 (lo12 : BitVec 12) :
    ((jalrWord lo12).extractLsb' 0 8).toNat % 4 = 3 := by
  simp [BitVec.extractLsb', BitVec.toNat_ofNat, jalrWord_toNat]
  omega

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
    · have hsub : ¬(k - 12 < 20) := by omega
      have hk64 : k - 12 < 64 := by omega
      simp [hk, h12, h32, hsub, hk64, hmsb]

private theorem read64Mem_congr (m₁ m₂ : Lantern.Reference.Memory) (a : Addr)
    (h : ∀ j < 8, m₁ (a + BitVec.ofNat 64 j) = m₂ (a + BitVec.ofNat 64 j)) :
    read64Mem m₁ a = read64Mem m₂ a := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [BitVec.add_zero] at h0
  dsimp only [read64Mem]; rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem read64Mem_store64Mem (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    read64Mem (store64Mem m (addr a) v) (addr a) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ a hfit, u64At_store64Mem m a v hfit]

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
  have hregsNT : RegistersAgree (setNextPC next target) s := hregsNext.next target
  have hregsW : RegistersAgree written (cpuPut s d link) := Helpers.RegistersAgree.writeGpr hregsNT d link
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
      dsimp only [written, next]; simp only [setPC, setNextPC, writeGpr]; split <;> rfl
    simpa [cpuPut_mem] using agree.ram.of_mem_eq hmem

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


private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]; omega

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem run_BTYPE_BLTU (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BLTU)))).run m =
      .ok (.Retire_Success ())
        (if (s.reg x).toNat < (s.reg y).toNat then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    board.bare (access0_of_mod2_local (mod2_add_even hpc2 himm2))
  change (execute_BTYPE imm (.Regidx y) (.Regidx x) .BLTU).run m = _
  unfold execute_BTYPE
  by_cases hlt : (s.reg x).toNat < (s.reg y).toNat
  · have hz : zopz0zI_u (s.reg x) (s.reg y) = true := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_true (Int.ofNat_lt.mpr hlt)
    simp [hlt, hz, run_readGpr _ _ h, run_readRegister _ h.pc,
      sign_extend, Sail.BitVec.signExtend, hJump]
  · have hz : zopz0zI_u (s.reg x) (s.reg y) = false := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_false (mt Int.ofNat_lt.mp hlt)
    simp [hlt, hz, run_readGpr _ _ h, RETIRE_SUCCESS]

private theorem read16_linked (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 1 < 60)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((linkedByte hi lo (off + 1)).append (linkedByte hi lo off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) hoff
  rw [readValue_two]; dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

private theorem read32_linked (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 3 < 60)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((linkedByte hi lo (off + 3)).append (linkedByte hi lo (off + 2))).append
        (linkedByte hi lo (off + 1))).append (linkedByte hi lo off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) (by omega)
  have h2 := hCode (off + 2) (by omega)
  have h3 := hCode (off + 3) hoff
  rw [readValue_four]; dsimp only [read32Mem]
  rw [show (base + BitVec.ofNat 64 off) + 3#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 2#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]

private theorem read32_linked_auipc (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i) :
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
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i) :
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

private theorem dec_caddiSpSub (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x1101#16).run m = .ok iCaddiSpSub m := by
  have hne : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iCaddiSpSub
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_sdsp2_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe806#16).run m = .ok iSdsp2_1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp2_1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sdsp0_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe02e#16).run m = .ok iSdsp0_11 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSdsp0_11
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_auipc (s : SailMachine) (b : ScalarBoard s) (hi20 : BitVec 20) :
    (ext_decode (auipcWord hi20)).run s = .ok (iAuipc hi20) s := by
  unfold ext_decode encdec_backwards iAuipc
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
  unfold ext_decode encdec_backwards iJalr
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_ntl, jalr_ne_pause, jalr_ne_lpad,
    jalr_extract_19_15, jalr_extract_14_12, jalr_extract_11_7,
    jalr_extract_6_0, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld336_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x15053503#32).run m = .ok iLd336_10 m := by
  unfold ext_decode encdec_backwards iLd336_10
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_cbnez (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe18d#16).run m = .ok iCbnez m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCbnez
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi5_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x40050293#32).run m = .ok iAddi5_10 m := by
  unfold ext_decode encdec_backwards iAddi5_10
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00a2ee63#32).run m = .ok iBltu m := by
  unfold ext_decode encdec_backwards iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lui6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00100337#32).run m = .ok iLui6 m := by
  unfold ext_decode encdec_backwards iLui6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0062f363#32).run m = .ok iBgeu m := by
  unfold ext_decode encdec_backwards iBgeu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_cmv5_6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x829a#16).run m = .ok iCmv5_6 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCmv5_6
  simp (config := {decide := true}) [bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m b.bare,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_ldsp0_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6582#16).run m = .ok iLdsp0_11 m := by
  have hne : (regidx.Regidx 11#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp0_11
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd0_5_11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0055b023#32).run m = .ok iSd0_5_11 m := by
  unfold ext_decode encdec_backwards iSd0_5_11
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_cli10_0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok iCli10_0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli10_0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_cli10_4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok iCli10_4 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli10_4
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ldsp2_1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x60c2#16).run m = .ok iLdsp2_1 m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iLdsp2_1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_addi16spAdd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6105#16).run m = .ok iAddi16spAdd m := by
  unfold ext_decode_compressed encdec_compressed_backwards iAddi16spAdd
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_jrRa (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iJrRa m := by
  have hne : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iJrRa
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

-- Callee decode theorems
private theorem run_extM_of_scalar (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

private theorem c_dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4299#16).run m = .ok c_iCli5_6 m := by
  unfold ext_decode_compressed encdec_compressed_backwards c_iCli5_6
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_02 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x025552b3#32).run m = .ok c_iDivu m := by
  unfold ext_decode encdec_backwards c_iDivu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, run_extM_of_scalar m b,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_06 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02050313#32).run m = .ok c_iAddi6_32 m := by
  unfold ext_decode encdec_backwards c_iAddi6_32
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem c_dec_0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4585#16).run m = .ok c_iCli11_1 m := by
  unfold ext_decode_compressed encdec_compressed_backwards c_iCli11_1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_0c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00a36663#32).run m = .ok c_iBltu m := by
  unfold ext_decode encdec_backwards c_iBltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00530533#32).run m = .ok c_iAdd10 m := by
  unfold ext_decode encdec_backwards c_iAdd10
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem c_dec_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x006535b3#32).run m = .ok c_iSltu11 m := by
  unfold ext_decode encdec_backwards c_iSltu11
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

/-! ## Fetch Preconditions (Generic Window Size `len`) -/

private theorem fetch_rvc_pre {canRead : Addr → Nat → Bool} {len : Nat}
    {base : Addr} {s : CPU} {off : Nat}
    (hPlaced : RAMWindow base len) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat len p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ len) (hoff2 : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) := by
  have hno := hPlaced.noWrap
  have hoff_lt : off < 2 ^ 64 := by omega
  have hpcNat : s.pc.toNat = base.toNat + off := by
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have hWin2 : RAMWindow s.pc 2 := hPc ▸ hPlaced.offset (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hPc ▸ hPlaced.offset hoff
  have hSpan2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    canReadSpan_of fun j hj => by
      apply hImgRead; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
      omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    canReadSpan_of fun j hj => by
      apply hImgRead; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
      omega
  exact ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩

private theorem fetch_base_pre {canRead : Addr → Nat → Bool} {len : Nat}
    {base : Addr} {s : CPU} {off : Nat}
    (hPlaced : RAMWindow base len) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat len p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ len) (hoff2 : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true) := by
  have hno := hPlaced.noWrap
  have hoff_lt : off < 2 ^ 64 := by omega
  have hpcNat : s.pc.toNat = base.toNat + off := by
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have hWin4 : RAMWindow s.pc 4 := hPc ▸ hPlaced.offset hoff
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    canReadSpan_of fun j hj => by
      apply hImgRead; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
      omega
  have hSpan2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    canReadSpan_of fun j hj => by
      apply hImgRead; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
      omega
  have hSpan2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ =>
    canReadSpan_of fun j hj => by
      apply hImgRead
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + (2 + j) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (off + (2 + j)) < 2 ^ 64)]
      omega
  exact ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩

/-! ## Concrete `stepScalar` Transitions for Caller Instructions -/

private theorem store64_eq_cpu_mem (mem : Lantern.Reference.Memory) (a v : Addr) :
    (fun p =>
      if p = a + 7#64 then v.extractLsb' 56 8
      else if p = a + 6#64 then v.extractLsb' 48 8
      else if p = a + 5#64 then v.extractLsb' 40 8
      else if p = a + 4#64 then v.extractLsb' 32 8
      else if p = a + 3#64 then v.extractLsb' 24 8
      else if p = a + 2#64 then v.extractLsb' 16 8
      else if p = a + 1#64 then v.extractLsb' 8 8
      else if p = a then v.extractLsb' 0 8
      else mem p) = store64Mem mem a v := rfl

private theorem step_caddiSpSub {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some iCaddiSpSub) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCaddiSpSub) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := fetch_rvc_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0x1101#16 := by
    rw [hPc, read16_linked s base hi lo 0 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE ((0x20#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported iCaddiSpSub).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((0x20#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
  have hse : ((0x20#6 : BitVec 6).signExtend 12 : BitVec 12).signExtend 64 = (0x20#6 : BitVec 6).signExtend 64 := rfl
  dsimp only at hexec; rw [hse] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 iCaddiSpSub exp 2#5 (s.reg 2#5 + (0x20#6 : BitVec 6).signExtend 64) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x1101#16 hw16 (by decide) iCaddiSpSub (dec_caddiSpSub m hBoard) hret, hboard', hagree'⟩

private theorem step_sdsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 62) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (src : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val) (hrvc : isRVC hw16val = true)
    (hexpand : ∀ pc', (executeSupported inst).run (setNextPC m pc') =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (off12, .Regidx src, .Regidx 2#5, 8)))) (setNextPC m pc'))
    (hCpuStep : cpuStep s inst = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + off12.signExtend 64) (s.reg src) })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := fetch_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src 2#5 off12 hWin hAlign (hexpand (cpuAdvance s 2).pc)
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; rw [store64_eq_cpu_mem]
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4 hw16val hw16 hrvc inst hdec hret, hboard', hagree''⟩

private theorem step_sdsp2_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 2)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp2_1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp2_1) := by
  have hw16 : readValue s.mem s.pc 2 = 0xe806#16 := by
    rw [hPc, read16_linked s base hi lo 2 (by decide) hCode]; simp [linkedByte]; decide
  exact step_sdsp_gen m s base 2 (by decide) (by decide) 0xe806#16 iSdsp2_1 1#5 16#12
    (dec_sdsp2_1 m hBoard) hw16 (by decide) (fun _ => rfl) rfl hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign

private theorem step_sdsp0_11 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 4)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp0_11) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp0_11) := by
  have hw16 : readValue s.mem s.pc 2 = 0xe02e#16 := by
    rw [hPc, read16_linked s base hi lo 4 (by decide) hCode]; simp [linkedByte]; decide
  have hwin0 : RAMWindow (s.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by simpa using hWin
  have hal0 : (s.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by simpa using hAlign
  exact step_sdsp_gen m s base 4 (by decide) (by decide) 0xe02e#16 iSdsp0_11 11#5 0#12
    (dec_sdsp0_11 m hBoard) hw16 (by decide) (fun _ => rfl) (by simp [cpuStep]) hBoard hAgree hPlaced hBase4 hImgRead hPc hwin0 hal0

private theorem step_ld336_10 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 6)
    (hWin : RAMWindow (s.reg 10#5 + 336#64) 8)
    (hRead : canReadSpan canRead (s.reg 10#5 + 336#64) 8 = true)
    (hAlign : (s.reg 10#5 + 336#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iLd336_10) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLd336_10) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := fetch_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x15053503#32 := by
    rw [hPc, read32_linked s base hi lo 6 (by decide) hCode]; simp [linkedByte]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 6 (by decide) hCode]; simp [linkedByte]; decide
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hwin' : RAMWindow (s.reg 10#5 + (336#12 : BitVec 12).signExtend 64) 8 := by simpa using hWin
  have hread' : canReadSpan canRead (s.reg 10#5 + (336#12 : BitVec 12).signExtend 64) 8 = true := by simpa using hRead
  have hal' : (s.reg 10#5 + (336#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by simpa using hAlign
  have hexec := execute_LOAD8_RAM next s 10#5 10#5 336#12
    (hBoard.of_system (SystemRegistersAgree.setNextPC m pc'))
    (hAgree.regs.next pc') (hAgree.ram.of_mem_eq rfl) hwin' hal' hread'
  have hse : ((336#12 : BitVec 12).signExtend 64) = 336#64 := rfl
  rw [hse] at hexec
  have hexec' : (executeSupported iLd336_10).run next =
      .ok (.Retire_Success ()) (writeGpr next 10#5 (read64Mem s.mem (s.reg 10#5 + 336#64))) := by
    simpa [iLd336_10, executeSupported, executeScalar] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 iLd336_10 10#5 (read64Mem s.mem (s.reg 10#5 + 336#64)) hexec'
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x15053503#32 hw32 hnrvc iLd336_10 (dec_ld336_10 m hBoard) hret, hboard', hagree'⟩

private theorem step_auipc {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 10) :
    ∃ m', stepScalar.run m = .ok (some (iAuipc hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iAuipc hi)) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := fetch_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = auipcWord hi := by
    rw [hPc]; exact read32_linked_auipc s base hi lo hCode
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 10 (by decide) hCode]
    apply isRVC_of_low3
    dsimp only [linkedByte]
    simp only [show 10 ≤ 10 ∧ 10 < 14 from by decide, show 8 * (10 - 10) = 0 from rfl]
    exact auipc_low_mod4 hi
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec := run_UTYPE_AUIPC next s (hAgree.regs.next pc') 1#5 hi
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 (iAuipc hi) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    (auipcWord hi) hw32 hnrvc (iAuipc hi) (dec_auipc m hBoard hi) hret, hboard', hagree'⟩

private theorem step_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 14)
    (hTargetMod : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (iJalr lo)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iJalr lo)) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := fetch_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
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
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jalr m s hAgree hBoard 4 lo 1#5 1#5 hTargetMod
  have hMask : Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 = s.reg 1#5 + lo.signExtend 64 :=
    sail_update_even _ hTargetMod
  have hagree'' : StateAgrees canRead m' (cpuStep s (iJalr lo)) := by
    simpa [cpuStep, hMask] using hagree'
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    (jalrWord lo) hw32 hnrvc (iJalr lo) (dec_jalr m hBoard lo) hret, hboard', hagree''⟩


private theorem step_cbnez {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 18) :
    ∃ m', stepScalar.run m = .ok (some iCbnez) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCbnez) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := fetch_rvc_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0xe18d#16 := by
    rw [hPc, read16_linked s base hi lo 18 (by decide) hCode]; simp [linkedByte]
  let imm9 : BitVec 9 := (17#8 : BitVec 8) +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 11#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCbnez).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [iCbnez, exp, imm13, imm9]
    simp [executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend,
      sign_extend, Sail.BitVec.signExtend]
  have himm_eq : imm13.signExtend 64 = 34#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by decide
  have hz : s.reg 0#5 = 0#64 := rfl
  have h0 : zreg = .Regidx 0#5 := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 11#5 ≠ 0#64) = true then setNextPC next (s.pc + 34#64) else next) := by
    have he := run_BTYPE_BNE next s (hAgree.regs.next pc')
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 11#5 0#5 imm13 himm2 hm2
    rw [hz, himm_eq] at he
    dsimp only [exp]; rw [h0]
    by_cases hnz : s.reg 11#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hnz])]; rw [ite_eq_left hnz] at he; exact he
    · rw [ite_eq_right (by simp [hnz])]; rw [ite_eq_right hnz] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded m s hAgree hBoard 2 iCbnez exp (decide (s.reg 11#5 ≠ 0#64)) (s.pc + 34#64) hexp hexec
  have hcpu : { s with pc := if decide (s.reg 11#5 ≠ 0#64) = true then s.pc + 34#64 else pc' } = cpuStep s iCbnez := by
    by_cases hnz : s.reg 11#5 ≠ 0#64 <;> simp [hnz, cpuStep, pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0xe18d#16 hw16 (by decide) iCbnez (dec_cbnez m hBoard) hret, hboard', hagree'⟩

private theorem step_addi5_10 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 20) :
    ∃ m', stepScalar.run m = .ok (some iAddi5_10) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi5_10) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := fetch_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x40050293#32 := by
    rw [hPc, read32_linked s base hi lo 20 (by decide) hCode]; simp [linkedByte]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 20 (by decide) hCode]; simp [linkedByte]; decide
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1024#12 10#5 5#5 .ADDI
  have hse : (1024#12 : BitVec 12).signExtend 64 = 1024#64 := rfl
  dsimp only at hexec; rw [hse] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 iAddi5_10 5#5 (s.reg 10#5 + 1024#64) hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x40050293#32 hw32 hnrvc iAddi5_10 (dec_addi5_10 m hBoard) hret, hboard', hagree'⟩

private theorem step_bltu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 24) :
    ∃ m', stepScalar.run m = .ok (some iBltu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBltu) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := fetch_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x00a2ee63#32 := by
    rw [hPc, read32_linked s base hi lo 24 (by decide) hCode]; simp [linkedByte]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 24 (by decide) hCode]; simp [linkedByte]; decide
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm_eq : (28#13 : BitVec 13).signExtend 64 = 28#64 := rfl
  have himm2 : ((28#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported iBltu).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 5#5).toNat < (s.reg 10#5).toNat) = true then setNextPC next (s.pc + 28#64) else next) := by
    have he := run_BTYPE_BLTU next s (hAgree.regs.next pc')
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 5#5 10#5 28#13 himm2 hm2
    rw [himm_eq] at he
    by_cases hlt : (s.reg 5#5).toNat < (s.reg 10#5).toNat
    · rw [ite_eq_left (by simp [hlt])]; rw [ite_eq_left hlt] at he; exact he
    · rw [ite_eq_right (by simp [hlt])]; rw [ite_eq_right hlt] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch m s hAgree hBoard 4 iBltu (decide ((s.reg 5#5).toNat < (s.reg 10#5).toNat)) (s.pc + 28#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 5#5).toNat < (s.reg 10#5).toNat) = true then s.pc + 28#64 else pc' } = cpuStep s iBltu := by
    by_cases hlt : (s.reg 5#5).toNat < (s.reg 10#5).toNat <;> simp [hlt, cpuStep, pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x00a2ee63#32 hw32 hnrvc iBltu (dec_bltu m hBoard) hret, hboard', hagree'⟩

private theorem step_lui6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 28) :
    ∃ m', stepScalar.run m = .ok (some iLui6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLui6) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := fetch_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x00100337#32 := by
    rw [hPc, read32_linked s base hi lo 28 (by decide) hCode]; simp [linkedByte]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 28 (by decide) hCode]; simp [linkedByte]; decide
  have hexec := exec_UTYPE_LUI (setNextPC m (cpuAdvance s 4).pc) 0x100#20 6#5
  have hval : ((0x100#20 : BitVec 20) +++ 0#12).signExtend 64 = 0x100000#64 := rfl
  rw [hval] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 iLui6 6#5 0x100000#64 hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x00100337#32 hw32 hnrvc iLui6 (dec_lui6 m hBoard) hret, hboard', hagree'⟩

private theorem step_bgeu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 32) :
    ∃ m', stepScalar.run m = .ok (some iBgeu) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iBgeu) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := fetch_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x0062f363#32 := by
    rw [hPc, read32_linked s base hi lo 32 (by decide) hCode]; simp [linkedByte]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 32 (by decide) hCode]; simp [linkedByte]; decide
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm_eq : (6#13 : BitVec 13).signExtend 64 = 6#64 := rfl
  have himm2 : ((6#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported iBgeu).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 6#5).toNat ≤ (s.reg 5#5).toNat) = true then setNextPC next (s.pc + 6#64) else next) := by
    have he := run_BTYPE_BGEU next s (hAgree.regs.next pc')
      (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 5#5 6#5 6#13 himm2 hm2
    rw [himm_eq] at he
    by_cases hge : (s.reg 6#5).toNat ≤ (s.reg 5#5).toNat
    · rw [ite_eq_left (by simp [hge])]; rw [ite_eq_left hge] at he; exact he
    · rw [ite_eq_right (by simp [hge])]; rw [ite_eq_right hge] at he; exact he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch m s hAgree hBoard 4 iBgeu (decide ((s.reg 6#5).toNat ≤ (s.reg 5#5).toNat)) (s.pc + 6#64) hexec
  have hcpu : { s with pc := if decide ((s.reg 6#5).toNat ≤ (s.reg 5#5).toNat) = true then s.pc + 6#64 else pc' } = cpuStep s iBgeu := by
    by_cases hge : (s.reg 6#5).toNat ≤ (s.reg 5#5).toNat <;> simp [hge, cpuStep, pc']
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x0062f363#32 hw32 hnrvc iBgeu (dec_bgeu m hBoard) hret, hboard', hagree'⟩

private theorem step_cmv5_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 36) :
    ∃ m', stepScalar.run m = .ok (some iCmv5_6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCmv5_6) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := fetch_rvc_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0x829a#16 := by
    rw [hPc, read16_linked s base hi lo 36 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 0#5, .Regidx 5#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexpand : (executeSupported iCmv5_6).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 5#5 (s.reg 6#5)) := by
    have he := exec_RTYPE next s (hAgree.regs.next pc') 6#5 0#5 5#5 .ADD
    simpa [exp, CPU.reg] using he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 iCmv5_6 exp 5#5 (s.reg 6#5) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x829a#16 hw16 (by decide) iCmv5_6 (dec_cmv5_6 m hBoard) hret, hboard', hagree'⟩

private theorem step_ldsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 62) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (rd : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val) (hrvc : isRVC hw16val = true)
    (hexpand : ∀ pc', (executeSupported inst).run (setNextPC m pc') =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8)))) (setNextPC m pc'))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + off12.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := fetch_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
  let exp : instruction := .Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := next) rfl
  have hex := execute_LOAD8_RAM (canRead := canRead) next s 2#5 rd off12 hboardNext (hAgree.regs.next _) hramNext hWin hAlign hSpanSp
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst exp rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)) (hexpand (cpuAdvance s 2).pc) hex
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by rw [hCpuStep]; exact hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4 hw16val hw16 hrvc inst hdec hret, hboard', hagree''⟩

private theorem step_ldsp0_11 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 38)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp0_11) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp0_11) := by
  have hw16 : readValue s.mem s.pc 2 = 0x6582#16 := by
    rw [hPc, read16_linked s base hi lo 38 (by decide) hCode]; simp [linkedByte]; decide
  have ha0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  exact step_ldsp_gen m s base 38 (by decide) (by decide) 0x6582#16 iLdsp0_11 11#5 0#12
    (dec_ldsp0_11 m hBoard) hw16 (by decide) (fun _ => rfl) (by simp [cpuStep, ha0])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by simpa [ha0] using hWin) (by simpa [ha0] using hAlign) (by simpa [ha0] using hSpanSp)


private theorem step_cli10 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 62) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (imm6 : BitVec 6)
    (hse : (imm6.signExtend 12).signExtend 64 = imm6.signExtend 64)
    (hdec : (ext_decode_compressed hw16val).run m = .ok (.Make_instruction_C (.C_LI (imm6, .Regidx 10#5))) m)
    (hw16 : readValue s.mem (base + BitVec.ofNat 64 off) 2 = hw16val) (hrvc : isRVC hw16val = true)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_C (.C_LI (imm6, .Regidx 10#5)))) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (.Make_instruction_C (.C_LI (imm6, .Regidx 10#5)))) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := fetch_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
  let inst := instruction.Make_instruction_C (.C_LI (imm6, .Regidx 10#5))
  let exp : instruction := .Make_instruction_I (.ITYPE (imm6.signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    simp [inst, exp, executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) (imm6.signExtend 12) 0#5 10#5 .ADDI
  have hz : s.reg 0#5 = 0#64 := rfl
  have h0 : zreg = .Regidx 0#5 := rfl
  dsimp only at hexec; rw [hz, BitVec.zero_add, hse] at hexec
  have hexec' : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 10#5 (imm6.signExtend 64)) := by
    simpa [exp, h0] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 inst exp 10#5 (imm6.signExtend 64) hexpand hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    hw16val (hPc ▸ hw16) hrvc inst hdec hret, hboard', hagree'⟩

private theorem step_ldsp2_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 62) (hoff2 : off % 2 = 0)
    (hw16 : readValue s.mem s.pc 2 = 0x60c2#16)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 16#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp2_1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp2_1) := by
  have ha16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  exact step_ldsp_gen m s base off hoff hoff2 0x60c2#16 iLdsp2_1 1#5 16#12
    (dec_ldsp2_1 m hBoard) hw16 (by decide) (fun _ => rfl) (by simp [cpuStep, ha16])
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha16]) (by rwa [ha16]) (by rwa [ha16])

private theorem step_addi16spAdd {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 62) (hoff2 : off % 2 = 0)
    (hw16 : readValue s.mem s.pc 2 = 0x6105#16)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some iAddi16spAdd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi16spAdd) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := fetch_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
  let exp : instruction := .Make_instruction_I (.ITYPE ((2#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported iAddi16spAdd).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((2#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 iAddi16spAdd exp 2#5
      (s.reg 2#5 + (((2#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x6105#16 hw16 (by decide) iAddi16spAdd (dec_addi16spAdd m hBoard) hret, hboard', hagree'⟩

private theorem step_jrRa {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 62) (hoff2 : off % 2 = 0)
    (hw16 : readValue s.mem s.pc 2 = 0x8082#16)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iJrRa) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iJrRa) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := fetch_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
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
    0x8082#16 hw16 (by decide) iJrRa (dec_jrRa m hBoard) hret, hboard', hagree'⟩

/-! ## Callee Execution & Composition with `Lantern.RISCV64.lantern_compressed_len.equal` -/

private theorem c_read16 (s : CPU) (cBase : Addr) (off : Nat) (hoff : off + 1 < 26)
    (hCode : ∀ i < 26, s.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i) :
    readValue s.mem (cBase + BitVec.ofNat 64 off) 2 =
      ((cLinkedByte (off + 1)).append (cLinkedByte off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) hoff
  rw [readValue_two]; dsimp only [read16Mem]
  rw [show (cBase + BitVec.ofNat 64 off) + 1#64 = cBase + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

private theorem c_read32 (s : CPU) (cBase : Addr) (off : Nat) (hoff : off + 3 < 26)
    (hCode : ∀ i < 26, s.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i) :
    readValue s.mem (cBase + BitVec.ofNat 64 off) 4 =
      ((((cLinkedByte (off + 3)).append (cLinkedByte (off + 2))).append
        (cLinkedByte (off + 1))).append (cLinkedByte off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) (by omega)
  have h2 := hCode (off + 2) (by omega)
  have h3 := hCode (off + 3) hoff
  rw [readValue_four]; dsimp only [read32Mem]
  rw [show (cBase + BitVec.ofNat 64 off) + 3#64 = cBase + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (cBase + BitVec.ofNat 64 off) + 2#64 = cBase + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (cBase + BitVec.ofNat 64 off) + 1#64 = cBase + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]


private theorem step_sd0_5_11 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 62) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 62 p → canRead p 1 = true)
    (hCode : ∀ i < 60, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 40)
    (hWin : RAMWindow (s.reg 11#5) 8)
    (hAlign : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSd0_5_11) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSd0_5_11) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := fetch_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x0055b023#32 := by
    rw [hPc, read32_linked s base hi lo 40 (by decide) hCode]; simp [linkedByte]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi lo 40 (by decide) hCode]; simp [linkedByte]; decide
  have hwin0 : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by simpa using hWin
  have hal0 : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by simpa using hAlign
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8 m s hAgree hBoard 5#5 11#5 0#12 hwin0 hal0
  have hagree'' : StateAgrees canRead m' (cpuStep s iSd0_5_11) := by
    dsimp only [cpuStep, iSd0_5_11]
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]
    have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    simp only [h0, BitVec.add_zero]
    exact congrArg some (congrFun (store64_eq_cpu_mem s.mem (s.reg 11#5) (s.reg 5#5)) p)
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4 hSpan4 hSpan2 hSpan2b
    0x0055b023#32 hw32 hnrvc iSd0_5_11 (dec_sd0_5_11 m hBoard) hret, hboard', hagree''⟩

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hdiv0 : s.reg rs2 = 6#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / 6)
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have h6 : Sail.BitVec.toNatInt (6#64 : Addr) = (6 : Int) := rfl
  have hnat : Sail.BitVec.toNatInt (s.reg rs1) = Int.ofNat (s.reg rs1).toNat := rfl
  have hk : (s.reg rs1).toNat / 6 < 2 ^ 64 := by have := (s.reg rs1).isLt; omega
  have htrunc : to_bits_truncate (l := 64) (((s.reg rs1).toNat : Int) / 6) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / 6) := by
    apply BitVec.eq_of_toNat_eq
    have hdiv_int : (((s.reg rs1).toNat : Int) / 6) = (((s.reg rs1).toNat / 6 : Nat) : Int) := by omega
    rw [hdiv_int]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hmod65 : (((s.reg rs1).toNat / 6 : Nat) : Int) % ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        (((s.reg rs1).toNat / 6 : Nat) : Int) := by
      change (((s.reg rs1).toNat / 6 : Nat) : Int) % (2 ^ 65 : Int) = _; omega
    rw [hmod65, Int.toNat_natCast]
  simp [executeSupported, executeScalar, execute_DIV, run_map, run_readGpr m s hagree,
    run_writeGpr, hdiv0, h6, hnat, Functions.not, htrunc, RETIRE_SUCCESS]

private theorem callee_trace_and_spec (canRead : Addr → Nat → Bool)
    (m6 : SailMachine) (s6 : CPU) (cBase retAddr : Addr) (nVal : Nat) (hn_lt : nVal < 2 ^ 64)
    (hBoard : ScalarBoard m6) (hAgree : StateAgrees canRead m6 s6)
    (hCWin : RAMWindow cBase 28) (hCBase4 : cBase.toNat % 4 = 0)
    (hCImgRead : ∀ p, Within cBase.toNat 28 p → canRead p 1 = true)
    (hCCode : ∀ i < 26, s6.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i)
    (hPc6 : s6.pc = cBase) (hA0 : s6.reg 10#5 = BitVec.ofNat 64 nVal)
    (hRa6 : s6.reg 1#5 = retAddr) (hRaEven : retAddr.toNat % 2 = 0)
    (hSp6Align : (s6.reg 2#5).toNat % 16 = 0)
    (hSp6RAM : 0x80000000 ≤ (s6.reg 2#5).toNat ∧ (s6.reg 2#5).toNat ≤ 0x100000000) :
    ∃ (fm : SailMachine) (fs : CPU) (evsC : List Event),
      (∀ pm ps evsR, SailDWalk canRead 0 fm fs pm ps evsR → SailDWalk canRead 1 m6 s6 pm ps (evsC ++ evsR)) ∧
      evsC.length = (if 2 ^ 64 ≤ nVal + 32 then 6 else 8) ∧
      (∀ ev ∈ evsC, ev.accesses = [] ∧ ev.target = none ∧ ev.sp = s6.reg 2#5) ∧
      ScalarBoard fm ∧ StateAgrees canRead fm fs ∧
      fs.pc = retAddr ∧ fs.mem = s6.mem ∧
      (∀ r ∈ lp64dPreservedRegs, fs.reg (BitVec.ofNat 5 r) = s6.reg (BitVec.ofNat 5 r)) ∧
      fs.reg 11#5 = (if 2 ^ 64 ≤ CompressedLen.boundNat nVal then 1#64 else 0#64) ∧
      (CompressedLen.boundNat nVal < 2 ^ 64 → (fs.reg 10#5).toNat = CompressedLen.boundNat nVal) := by
  let cArg : Lantern.Reference.CompressedLen.Args := UInt64.ofNat nVal
  have hcArg_toNat : cArg.toNat = nVal := by
    simp [cArg, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn_lt]
  let cEnv : Lantern.Proofs.RISCV64.Contract.Env :=
    { sail := m6
      cpu := s6
      base := cBase
      textBytes := Lantern.Models.RISCV64.lantern_compressed_len.bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := Lantern.Proofs.RISCV64.Helpers.RegistersAgree m6 s6
      board := Lantern.Proofs.RISCV64.lantern_compressed_len.Board cBase m6
      placed := Lantern.Proofs.RISCV64.lantern_compressed_len.Loaded cBase m6
      imageRead := Lantern.Proofs.RISCV64.lantern_compressed_len.HasExtM m6
      canRead := canRead
      canWrite := fun _ _ => false
      execRun := Lantern.Proofs.RISCV64.lantern_compressed_len.FnRun }
  have hcLoaded : Lantern.Proofs.RISCV64.lantern_compressed_len.Loaded cBase m6 := by
    have hb26 : canRead (cBase + BitVec.ofNat 64 26) 1 = true := hCImgRead _ (by
      have hno := hCWin.noWrap; unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 26 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cBase.toNat + 26 < 2 ^ 64)]; omega)
    have hb27 : canRead (cBase + BitVec.ofNat 64 27) 1 = true := hCImgRead _ (by
      have hno := hCWin.noWrap; unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 27 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cBase.toNat + 27 < 2 ^ 64)]; omega)
    refine ⟨fun i hi => ?_, s6.mem (cBase + 26#64), s6.mem (cBase + 27#64), ?_, ?_⟩
    · have hi' : i < 26 := by simpa [show Lantern.Models.RISCV64.lantern_compressed_len.bytes0.size = 26 from by decide] using hi
      have hcr : canRead (cBase + BitVec.ofNat 64 i) 1 = true := hCImgRead _ (by
        have hno := hCWin.noWrap; unfold Within
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : cBase.toNat + i < 2 ^ 64)]; omega)
      rw [hAgree.ram _ hcr, hCCode i hi']
    · exact hAgree.ram _ hb26
    · exact hAgree.ram _ hb27
  have hcAdm : Lantern.RISCV64.lantern_compressed_len.machine.admissible cEnv s6.mem cArg := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { board := hBoard.toSailBoard hCBase4 hCWin
        view := hAgree.regs
        placed := hcLoaded
        imageRead := ⟨0x800000000014112d, hBoard.misa, rfl⟩
        memory := fun _ => rfl
        pc := by simpa [cEnv] using hPc6
        argCount := by simp
        argRegs := fun i hi => by
          simp only [List.length_singleton] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          simpa [cEnv, hcArg_toNat] using hA0
        argFit := fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx; rw [hcArg_toNat]; exact hn_lt
        spAligned := by simpa [cEnv] using hSp6Align
        stackBound := rfl
        stackRAM := ⟨by simpa [cEnv, Lantern.Reference.CompressedLen.spec] using hSp6RAM.1,
                     by simpa [cEnv] using hSp6RAM.2⟩
        raEven := by simpa [cEnv, hRa6] using hRaEven
        stackApart := fun _ h => False.elim (by unfold Contract.stack at h; dsimp [cEnv] at h; omega)
        dataApart := fun _ h => False.elim h
        stackPerm := fun _ h => False.elim (by unfold Contract.stack at h; dsimp [cEnv] at h; omega)
        readPerm := fun _ h => False.elim h
        writePerm := fun _ h => False.elim h }
  obtain ⟨⟨⟨fcSail, fcCpu⟩, rC, evsSpec, hFnRun, hProj⟩, hUniqC⟩ :=
    Lantern.RISCV64.lantern_compressed_len.equal cEnv s6.mem cArg trivial hcAdm
  have ⟨hGuarC, hRetC⟩ := hUniqC ⟨fcSail, fcCpu⟩ rC ⟨evsSpec, hFnRun, hProj⟩
  -- Step c0 (0x00): c.li t0, 6
  obtain ⟨hm2_0, hWin2_0, hWin4_0, hSpan2_0, hSpan4_0⟩ :=
    fetch_rvc_pre hCWin hCBase4 hCImgRead (by simpa using hPc6 : s6.pc = cBase + BitVec.ofNat 64 0) (by decide) (by decide)
  have hcw0 : readValue s6.mem s6.pc 2 = 0x4299#16 := by
    rw [hPc6, show cBase = cBase + BitVec.ofNat 64 0 from (BitVec.add_zero cBase).symm,
      c_read16 s6 cBase 0 (by decide) hCCode]; simp [cLinkedByte]; decide
  let cExp0 : instruction := .Make_instruction_I (.ITYPE ((6#6 : BitVec 6).signExtend 12, zreg, .Regidx 5#5, .ADDI))
  have hcEx0 : (executeSupported c_iCli5_6).run (setNextPC m6 (cpuAdvance s6 2).pc) =
      .ok (.ExecuteAs cExp0) (setNextPC m6 (cpuAdvance s6 2).pc) := by
    simp [cExp0, executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have hcExec0 : (executeSupported cExp0).run (setNextPC m6 (cpuAdvance s6 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m6 (cpuAdvance s6 2).pc) 5#5 6#64) := by
    have he := exec_ITYPE (setNextPC m6 (cpuAdvance s6 2).pc) s6 (hAgree.regs.next _) ((6#6 : BitVec 6).signExtend 12) 0#5 5#5 .ADDI
    have hz : s6.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he; rw [hz, BitVec.zero_add, show ((6#6 : BitVec 6).signExtend 12 : BitVec 12).signExtend 64 = 6#64 from rfl] at he
    simpa [cExp0, h0] using he
  obtain ⟨m_c1, hret_c0, hbd_c1, hag_c1⟩ := retire_gpr_expanded m6 s6 hAgree hBoard 2 c_iCli5_6 cExp0 5#5 6#64 hcEx0 hcExec0
  have hst_c0 : stepScalar.run m6 = .ok (some c_iCli5_6) m_c1 :=
    stepScalar_rvc m6 m_c1 s6 hAgree hBoard hm2_0 hWin2_0 hWin4_0 hSpan2_0 hSpan4_0 0x4299#16 hcw0 (by decide) c_iCli5_6 (c_dec_00 m6 hBoard) hret_c0
  let s_c1 := cpuStep s6 c_iCli5_6
  have hag_c1' : StateAgrees canRead m_c1 s_c1 := by
    simpa [s_c1, cpuStep, show ((6#6 : BitVec 6).signExtend 64 : BitVec 64) = 6#64 from rfl] using hag_c1
  have hpc_c1 : s_c1.pc = cBase + BitVec.ofNat 64 2 := by simp [s_c1, cpuStep, hPc6]
  have hmem_c1 : s_c1.mem = s6.mem := by simp [s_c1, cpuStep]
  have ht0_c1 : s_c1.reg 5#5 = 6#64 := by simp [s_c1, cpuStep, cpuPut_reg_eq]
  have ha0_c1 : s_c1.reg 10#5 = BitVec.ofNat 64 nVal := by
    simp only [s_c1, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA0]
  have hsp_c1 : s_c1.reg 2#5 = s6.reg 2#5 := by simp only [s_c1, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hra_c1 : s_c1.reg 1#5 = retAddr := by simp only [s_c1, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hRa6]
  -- Step c1 (0x02): divu t0, a0, t0
  obtain ⟨hm2_1, hWin4_1, hSpan4_1, hSpan2_1, hSpan2b_1⟩ := fetch_base_pre hCWin hCBase4 hCImgRead hpc_c1 (by decide) (by decide)
  have hcw1 : readValue s_c1.mem s_c1.pc 4 = 0x025552b3#32 := by
    rw [hpc_c1, c_read32 s_c1 cBase 2 (by decide) (fun i hi => hmem_c1 ▸ hCCode i hi)]; simp [cLinkedByte]; decide
  have hnrvc_1 : isRVC (readValue s_c1.mem s_c1.pc 2) = false := by
    rw [hpc_c1, c_read16 s_c1 cBase 2 (by decide) (fun i hi => hmem_c1 ▸ hCCode i hi)]; simp [cLinkedByte]; decide
  have hcExec1 := exec_DIVU (setNextPC m_c1 (cpuAdvance s_c1 4).pc) s_c1 (hag_c1'.regs.next _) 5#5 10#5 5#5 ht0_c1
  obtain ⟨m_c2, hret_c1, hbd_c2, hag_c2⟩ :=
    retire_gpr m_c1 s_c1 hag_c1' hbd_c1 4 c_iDivu 5#5 (BitVec.ofNat 64 ((s_c1.reg 10#5).toNat / 6)) hcExec1
  have hst_c1 : stepScalar.run m_c1 = .ok (some c_iDivu) m_c2 :=
    stepScalar_base m_c1 m_c2 s_c1 hag_c1' hbd_c1 hm2_1 hWin4_1 hSpan4_1 hSpan2_1 hSpan2b_1 0x025552b3#32 hcw1 hnrvc_1 c_iDivu (c_dec_02 m_c1 hbd_c1) hret_c1
  let s_c2 := cpuStep s_c1 c_iDivu
  have hag_c2' : StateAgrees canRead m_c2 s_c2 := by
    simpa [s_c2, cpuStep, ht0_c1, show (6#64 : Addr).toNat = 6 from rfl] using hag_c2
  have hpc_c2 : s_c2.pc = cBase + BitVec.ofNat 64 6 := by simp [s_c2, cpuStep, hpc_c1, pc_step]
  have hmem_c2 : s_c2.mem = s6.mem := by simp [s_c2, cpuStep, hmem_c1]
  have ha0_c2 : s_c2.reg 10#5 = BitVec.ofNat 64 nVal := by
    simp only [s_c2, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha0_c1]
  have hsp_c2 : s_c2.reg 2#5 = s6.reg 2#5 := by simp only [s_c2, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp_c1]
  have hra_c2 : s_c2.reg 1#5 = retAddr := by simp only [s_c2, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra_c1]
  -- Step c2 (0x06): addi t1, a0, 32
  obtain ⟨hm2_2, hWin4_2, hSpan4_2, hSpan2_2, hSpan2b_2⟩ := fetch_base_pre hCWin hCBase4 hCImgRead hpc_c2 (by decide) (by decide)
  have hcw2 : readValue s_c2.mem s_c2.pc 4 = 0x02050313#32 := by
    rw [hpc_c2, c_read32 s_c2 cBase 6 (by decide) (fun i hi => hmem_c2 ▸ hCCode i hi)]; simp [cLinkedByte]; decide
  have hnrvc_2 : isRVC (readValue s_c2.mem s_c2.pc 2) = false := by
    rw [hpc_c2, c_read16 s_c2 cBase 6 (by decide) (fun i hi => hmem_c2 ▸ hCCode i hi)]; simp [cLinkedByte]; decide
  have hcExec2 : (executeSupported c_iAddi6_32).run (setNextPC m_c2 (cpuAdvance s_c2 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m_c2 (cpuAdvance s_c2 4).pc) 6#5 (s_c2.reg 10#5 + 32#64)) := by
    have he := exec_ITYPE (setNextPC m_c2 (cpuAdvance s_c2 4).pc) s_c2 (hag_c2'.regs.next _) 32#12 10#5 6#5 .ADDI
    simpa [c_iAddi6_32, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl] using he
  obtain ⟨m_c3, hret_c2, hbd_c3, hag_c3⟩ :=
    retire_gpr m_c2 s_c2 hag_c2' hbd_c2 4 c_iAddi6_32 6#5 (s_c2.reg 10#5 + 32#64) hcExec2
  have hst_c2 : stepScalar.run m_c2 = .ok (some c_iAddi6_32) m_c3 :=
    stepScalar_base m_c2 m_c3 s_c2 hag_c2' hbd_c2 hm2_2 hWin4_2 hSpan4_2 hSpan2_2 hSpan2b_2 0x02050313#32 hcw2 hnrvc_2 c_iAddi6_32 (c_dec_06 m_c2 hbd_c2) hret_c2
  let s_c3 := cpuStep s_c2 c_iAddi6_32
  have hpc_c3 : s_c3.pc = cBase + BitVec.ofNat 64 10 := by simp [s_c3, cpuStep, hpc_c2, pc_step]
  have hmem_c3 : s_c3.mem = s6.mem := by simp [s_c3, cpuStep, hmem_c2]
  have ha0_c3 : s_c3.reg 10#5 = BitVec.ofNat 64 nVal := by simp only [s_c3, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha0_c2]
  have ht1_c3 : s_c3.reg 6#5 = BitVec.ofNat 64 nVal + 32#64 := by simp [s_c3, cpuStep, cpuPut_reg_eq, ha0_c2]
  have hsp_c3 : s_c3.reg 2#5 = s6.reg 2#5 := by simp only [s_c3, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp_c2]
  have hra_c3 : s_c3.reg 1#5 = retAddr := by simp only [s_c3, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra_c2]
  -- Step c3 (0x0a): c.li a1, 1
  obtain ⟨hm2_3, hWin2_3, hWin4_3, hSpan2_3, hSpan4_3⟩ := fetch_rvc_pre hCWin hCBase4 hCImgRead hpc_c3 (by decide) (by decide)
  have hcw3 : readValue s_c3.mem s_c3.pc 2 = 0x4585#16 := by
    rw [hpc_c3, c_read16 s_c3 cBase 10 (by decide) (fun i hi => hmem_c3 ▸ hCCode i hi)]; simp [cLinkedByte]; decide
  let cExp3 : instruction := .Make_instruction_I (.ITYPE ((1#6 : BitVec 6).signExtend 12, zreg, .Regidx 11#5, .ADDI))
  have hcEx3 : (executeSupported c_iCli11_1).run (setNextPC m_c3 (cpuAdvance s_c3 2).pc) =
      .ok (.ExecuteAs cExp3) (setNextPC m_c3 (cpuAdvance s_c3 2).pc) := by
    simp [cExp3, executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have hcExec3 : (executeSupported cExp3).run (setNextPC m_c3 (cpuAdvance s_c3 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m_c3 (cpuAdvance s_c3 2).pc) 11#5 1#64) := by
    have he := exec_ITYPE (setNextPC m_c3 (cpuAdvance s_c3 2).pc) s_c3 (hag_c3.regs.next _) ((1#6 : BitVec 6).signExtend 12) 0#5 11#5 .ADDI
    have hz : s_c3.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he; rw [hz, BitVec.zero_add, show ((1#6 : BitVec 6).signExtend 12 : BitVec 12).signExtend 64 = 1#64 from rfl] at he
    simpa [cExp3, h0] using he
  obtain ⟨m_c4, hret_c3, hbd_c4, hag_c4⟩ := retire_gpr_expanded m_c3 s_c3 hag_c3 hbd_c3 2 c_iCli11_1 cExp3 11#5 1#64 hcEx3 hcExec3
  have hst_c3 : stepScalar.run m_c3 = .ok (some c_iCli11_1) m_c4 :=
    stepScalar_rvc m_c3 m_c4 s_c3 hag_c3 hbd_c3 hm2_3 hWin2_3 hWin4_3 hSpan2_3 hSpan4_3 0x4585#16 hcw3 (by decide) c_iCli11_1 (c_dec_0a m_c3 hbd_c3) hret_c3
  let s_c4 := cpuStep s_c3 c_iCli11_1
  have hag_c4' : StateAgrees canRead m_c4 s_c4 := by
    simpa [s_c4, cpuStep, show ((1#6 : BitVec 6).signExtend 64 : BitVec 64) = 1#64 from rfl] using hag_c4
  have hpc_c4 : s_c4.pc = cBase + BitVec.ofNat 64 12 := by simp [s_c4, cpuStep, hpc_c3, pc_step]
  have hmem_c4 : s_c4.mem = s6.mem := by simp [s_c4, cpuStep, hmem_c3]
  have ha0_c4 : s_c4.reg 10#5 = BitVec.ofNat 64 nVal := by simp only [s_c4, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha0_c3]
  have ht1_c4 : s_c4.reg 6#5 = BitVec.ofNat 64 nVal + 32#64 := by simp only [s_c4, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ht1_c3]
  have hsp_c4 : s_c4.reg 2#5 = s6.reg 2#5 := by simp only [s_c4, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp_c3]
  have hra_c4 : s_c4.reg 1#5 = retAddr := by simp only [s_c4, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra_c3]
  -- Step c4 (0x0c): bltu t1, a0, +12
  obtain ⟨hm2_4, hWin4_4, hSpan4_4, hSpan2_4, hSpan2b_4⟩ := fetch_base_pre hCWin hCBase4 hCImgRead hpc_c4 (by decide) (by decide)
  have hcw4 : readValue s_c4.mem s_c4.pc 4 = 0x00a36663#32 := by
    rw [hpc_c4, c_read32 s_c4 cBase 12 (by decide) (fun i hi => hmem_c4 ▸ hCCode i hi)]; simp [cLinkedByte]; decide
  have hnrvc_4 : isRVC (readValue s_c4.mem s_c4.pc 2) = false := by
    rw [hpc_c4, c_read16 s_c4 cBase 12 (by decide) (fun i hi => hmem_c4 ▸ hCCode i hi)]; simp [cLinkedByte]; decide
  have hcExec4 : (executeSupported c_iBltu).run (setNextPC m_c4 (cpuAdvance s_c4 4).pc) =
      .ok (.Retire_Success ())
        (if decide ((s_c4.reg 6#5).toNat < (s_c4.reg 10#5).toNat) = true then
          setNextPC (setNextPC m_c4 (cpuAdvance s_c4 4).pc) (s_c4.pc + 12#64)
        else setNextPC m_c4 (cpuAdvance s_c4 4).pc) := by
    let pc' := (cpuAdvance s_c4 4).pc
    let next := setNextPC m_c4 pc'
    have hbdNext := hbd_c4.of_system (SystemRegistersAgree.setNextPC m_c4 pc')
    have hpc_even : (s_c4.pc + 12#64).toNat % 2 = 0 := by
      have hno := hCWin.noWrap
      rw [hpc_c4, pc_step, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cBase.toNat + 24 < 2 ^ 64)]
      omega
    have haligned : Sail.BitVec.access (s_c4.pc + (12#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
      rw [show (12#13 : BitVec 13).signExtend 64 = 12#64 from rfl]; exact access0_of_mod2_local hpc_even
    have he := exec_BLTU next s_c4 (hag_c4'.regs.next _) hbdNext.bare 12#13 10#5 6#5 haligned
    simpa only [c_iBltu, show (12#13 : BitVec 13).signExtend 64 = 12#64 from rfl, decide_eq_true_eq] using he
  obtain ⟨m_c5, hret_c4, hbd_c5, hag_c5⟩ :=
    retire_branch m_c4 s_c4 hag_c4' hbd_c4 4 c_iBltu (decide ((s_c4.reg 6#5).toNat < (s_c4.reg 10#5).toNat)) (s_c4.pc + 12#64) hcExec4
  have hst_c4 : stepScalar.run m_c4 = .ok (some c_iBltu) m_c5 :=
    stepScalar_base m_c4 m_c5 s_c4 hag_c4' hbd_c4 hm2_4 hWin4_4 hSpan4_4 hSpan2_4 hSpan2b_4 0x00a36663#32 hcw4 hnrvc_4 c_iBltu (c_dec_0c m_c4 hbd_c4) hret_c4
  let s_c5 := cpuStep s_c4 c_iBltu
  have hag_c5' : StateAgrees canRead m_c5 s_c5 := by
    have hcpu : { s_c4 with pc := if decide ((s_c4.reg 6#5).toNat < (s_c4.reg 10#5).toNat) = true then s_c4.pc + 12#64 else (cpuAdvance s_c4 4).pc } = s_c5 := by
      by_cases hlt : (s_c4.reg 6#5).toNat < (s_c4.reg 10#5).toNat <;> simp [hlt, s_c5, cpuStep, cpuAdvance]
    rwa [hcpu] at hag_c5
  have hmem_c5 : s_c5.mem = s6.mem := by simp [s_c5, cpuStep, hmem_c4]
  have hsp_c5 : s_c5.reg 2#5 = s6.reg 2#5 := by simp only [s_c5, cpuStep]; exact hsp_c4
  have hra_c5 : s_c5.reg 1#5 = retAddr := by simp only [s_c5, cpuStep]; exact hra_c4
  have hlt1_iff : (s_c4.reg 6#5).toNat < (s_c4.reg 10#5).toNat ↔ 2 ^ 64 ≤ nVal + 32 := by
    rw [ht1_c4, ha0_c4, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]
    change (nVal + 32) % 2 ^ 64 < nVal ↔ 2 ^ 64 ≤ nVal + 32; omega
  have step_c_ret : ∀ (m_r : SailMachine) (s_r : CPU),
      ScalarBoard m_r → StateAgrees canRead m_r s_r → s_r.mem = s6.mem →
      s_r.pc = cBase + BitVec.ofNat 64 24 → s_r.reg 1#5 = retAddr →
      ∃ m_f, stepScalar.run m_r = .ok (some iJrRa) m_f ∧
        ScalarBoard m_f ∧ StateAgrees canRead m_f (cpuStep s_r iJrRa) := by
    intro m_r s_r hbd_r hag_r hmem_r hpc_r hra_r
    obtain ⟨hm2_r, hWin2_r, hWin4_r, hSpan2_r, hSpan4_r⟩ := fetch_rvc_pre hCWin hCBase4 hCImgRead hpc_r (by decide) (by decide)
    have hcw_r : readValue s_r.mem s_r.pc 2 = 0x8082#16 := by
      rw [hpc_r, c_read16 s_r cBase 24 (by decide) (fun i hi => hmem_r ▸ hCCode i hi)]; simp [cLinkedByte]; decide
    let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
    let pc' := (cpuAdvance s_r 2).pc
    let next := setNextPC m_r pc'
    have hexp : (executeSupported iJrRa).run next = .ok (.ExecuteAs exp) next := rfl
    have hexec := run_JALR_zero next s_r (hag_r.regs.next pc')
      (hbd_r.of_system (SystemRegistersAgree.setNextPC m_r pc')) 1#5 0#5 pc' (lookup_setNextPC m_r pc') (hra_r ▸ hRaEven)
    obtain ⟨m_f, hret_r, hbd_f, hag_f⟩ := retire_jump_expanded m_r s_r hag_r hbd_r 2 iJrRa exp (s_r.reg 1#5) hexp hexec
    have hcpu : { s_r with pc := s_r.reg 1#5 } = cpuStep s_r iJrRa := by
      simp only [cpuStep, mask1_eq_of_even _ (hra_r ▸ hRaEven)]
    rw [hcpu] at hag_f
    exact ⟨m_f, stepScalar_rvc m_r m_f s_r hag_r hbd_r hm2_r hWin2_r hWin4_r hSpan2_r hSpan4_r 0x8082#16 hcw_r (by decide) iJrRa (dec_jrRa m_r hbd_r) hret_r, hbd_f, hag_f⟩
  cases hFnRun with
  | ret hRet0 hStep0 _ _ => rw [hst_c0] at hStep0; cases hStep0; cases hRet0
  | step _ hStep0 _ _ hFn1 =>
    rw [hst_c0] at hStep0; cases hStep0
    cases hFn1 with
    | ret hRet1 hStep1 _ _ => rw [hst_c1] at hStep1; cases hStep1; cases hRet1
    | step _ hStep1 _ _ hFn2 =>
      rw [hst_c1] at hStep1; cases hStep1
      cases hFn2 with
      | ret hRet2 hStep2 _ _ => rw [hst_c2] at hStep2; cases hStep2; cases hRet2
      | step _ hStep2 _ _ hFn3 =>
        rw [hst_c2] at hStep2; cases hStep2
        cases hFn3 with
        | ret hRet3 hStep3 _ _ => rw [hst_c3] at hStep3; cases hStep3; cases hRet3
        | step _ hStep3 _ _ hFn4 =>
          rw [hst_c3] at hStep3; cases hStep3
          cases hFn4 with
          | ret hRet4 hStep4 _ _ => rw [hst_c4] at hStep4; cases hStep4; cases hRet4
          | step _ hStep4 _ _ hFn5 =>
            rw [hst_c4] at hStep4; cases hStep4
            by_cases hov1 : 2 ^ 64 ≤ nVal + 32
            · have hlt_t : (s_c4.reg 6#5).toNat < (s_c4.reg 10#5).toNat := hlt1_iff.mpr hov1
              have hpc_c5 : s_c5.pc = cBase + BitVec.ofNat 64 24 := by
                simp [s_c5, cpuStep, hlt_t, hpc_c4, pc_step]
              obtain ⟨fm, hst_c5, hbd_f, hag_f⟩ := step_c_ret m_c5 s_c5 hbd_c5 hag_c5' hmem_c5 hpc_c5 hra_c5
              let fs := cpuStep s_c5 iJrRa
              cases hFn5 with
              | step hnret5 hStep5 _ _ _ =>
                rw [hst_c5] at hStep5; cases hStep5
                simp [isRetIns] at hnret5
              | ret _ hStep5 hag_fc _ =>
                rw [hst_c5] at hStep5; cases hStep5
                have hreg_eq : ∀ r : Reg, fs.reg r = fcCpu.reg r := fun r => by
                  apply Option.some.inj; dsimp only [fs]; rw [← hag_f.regs.gprs r, hag_fc.gprs r]
                let evsC : List Event :=
                  [mkEvent s6 c_iCli5_6, mkEvent s_c1 c_iDivu, mkEvent s_c2 c_iAddi6_32,
                   mkEvent s_c3 c_iCli11_1, mkEvent s_c4 c_iBltu, mkEvent s_c5 iJrRa]
                refine ⟨fcSail, fs, evsC, ?_, by simp [evsC, hov1], ?_, hbd_f, hag_f, ?_, ?_, ?_, ?_, ?_⟩
                · intro pm ps evsR hTail
                  exact .step rfl rfl hst_c0 rfl hag_c1'
                    (.step rfl rfl hst_c1 rfl hag_c2'
                    (.step rfl rfl hst_c2 rfl hag_c3
                    (.step rfl rfl hst_c3 rfl hag_c4'
                    (.step rfl rfl hst_c4 rfl hag_c5'
                    (.ret rfl hst_c5 rfl hag_f hTail)))))
                · intro ev hev
                  simp only [evsC, List.mem_cons, List.not_mem_nil, or_false] at hev
                  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
                    simp only [mkEvent, dataAccessesAt, targetAt]
                  · exact ⟨trivial, trivial, trivial⟩
                  · exact ⟨trivial, trivial, hsp_c1⟩
                  · exact ⟨trivial, trivial, hsp_c2⟩
                  · exact ⟨trivial, trivial, hsp_c3⟩
                  · exact ⟨trivial, trivial, hsp_c4⟩
                  · exact ⟨trivial, trivial, hsp_c5⟩
                · simp only [fs, cpuStep, hra_c5]; exact mask1_eq_of_even _ hRaEven
                · simp only [fs, cpuStep]; exact hmem_c5
                · intro r hr
                  rw [hreg_eq (BitVec.ofNat 5 r)]
                  simpa using hRetC.1.2 r hr
                · rw [hreg_eq 11#5, hRetC.2]
                  dsimp only [cEnv]; rw [hA0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]
                · intro hnb
                  rw [hreg_eq 10#5]
                  have hres := hGuarC.result
                  rw [hProj] at hres
                  dsimp only [cEnv, Lantern.Reference.CompressedLen.spec, project] at hres
                  simpa only [show (10 : Reg) = 10#5 from rfl, hcArg_toNat] using hres.2.1 (by rw [hcArg_toNat]; exact hnb)
            · have hlt_f : ¬((s_c4.reg 6#5).toNat < (s_c4.reg 10#5).toNat) := mt hlt1_iff.mp hov1
              have hpc_c5 : s_c5.pc = cBase + BitVec.ofNat 64 16 := by
                simp [s_c5, cpuStep, hlt_f, hpc_c4, cpuAdvance, pc_step]
              -- Step c5 (0x10): add a0, t1, t0
              obtain ⟨hm2_5, hWin4_5, hSpan4_5, hSpan2_5, hSpan2b_5⟩ := fetch_base_pre hCWin hCBase4 hCImgRead hpc_c5 (by decide) (by decide)
              have hcw5 : readValue s_c5.mem s_c5.pc 4 = 0x00530533#32 := by
                rw [hpc_c5, c_read32 s_c5 cBase 16 (by decide) (fun i hi => hmem_c5 ▸ hCCode i hi)]; simp [cLinkedByte]; decide
              have hnrvc_5 : isRVC (readValue s_c5.mem s_c5.pc 2) = false := by
                rw [hpc_c5, c_read16 s_c5 cBase 16 (by decide) (fun i hi => hmem_c5 ▸ hCCode i hi)]; simp [cLinkedByte]; decide
              have hcExec5 : (executeSupported c_iAdd10).run (setNextPC m_c5 (cpuAdvance s_c5 4).pc) =
                  .ok (.Retire_Success ()) (writeGpr (setNextPC m_c5 (cpuAdvance s_c5 4).pc) 10#5 (s_c5.reg 6#5 + s_c5.reg 5#5)) := by
                simpa [c_iAdd10] using exec_RTYPE (setNextPC m_c5 (cpuAdvance s_c5 4).pc) s_c5 (hag_c5'.regs.next _) 5#5 6#5 10#5 .ADD
              obtain ⟨m_c6, hret_c5, hbd_c6, hag_c6⟩ :=
                retire_gpr m_c5 s_c5 hag_c5' hbd_c5 4 c_iAdd10 10#5 (s_c5.reg 6#5 + s_c5.reg 5#5) hcExec5
              have hst_c5 : stepScalar.run m_c5 = .ok (some c_iAdd10) m_c6 :=
                stepScalar_base m_c5 m_c6 s_c5 hag_c5' hbd_c5 hm2_5 hWin4_5 hSpan4_5 hSpan2_5 hSpan2b_5 0x00530533#32 hcw5 hnrvc_5 c_iAdd10 (c_dec_10 m_c5 hbd_c5) hret_c5
              let s_c6 := cpuStep s_c5 c_iAdd10
              have hpc_c6 : s_c6.pc = cBase + BitVec.ofNat 64 20 := by simp [s_c6, cpuStep, hpc_c5, pc_step]
              have hmem_c6 : s_c6.mem = s6.mem := by simp [s_c6, cpuStep, hmem_c5]
              have hsp_c6 : s_c6.reg 2#5 = s6.reg 2#5 := by simp only [s_c6, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp_c5]
              have hra_c6 : s_c6.reg 1#5 = retAddr := by simp only [s_c6, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra_c5]
              -- Step c6 (0x14): sltu a1, a0, t1
              obtain ⟨hm2_6, hWin4_6, hSpan4_6, hSpan2_6, hSpan2b_6⟩ := fetch_base_pre hCWin hCBase4 hCImgRead hpc_c6 (by decide) (by decide)
              have hcw6 : readValue s_c6.mem s_c6.pc 4 = 0x006535b3#32 := by
                rw [hpc_c6, c_read32 s_c6 cBase 20 (by decide) (fun i hi => hmem_c6 ▸ hCCode i hi)]; simp [cLinkedByte]; decide
              have hnrvc_6 : isRVC (readValue s_c6.mem s_c6.pc 2) = false := by
                rw [hpc_c6, c_read16 s_c6 cBase 20 (by decide) (fun i hi => hmem_c6 ▸ hCCode i hi)]; simp [cLinkedByte]; decide
              have hcExec6 : (executeSupported c_iSltu11).run (setNextPC m_c6 (cpuAdvance s_c6 4).pc) =
                  .ok (.Retire_Success ()) (writeGpr (setNextPC m_c6 (cpuAdvance s_c6 4).pc) 11#5
                    (if (s_c6.reg 10#5).toNat < (s_c6.reg 6#5).toNat then 1 else 0)) := by
                simpa [c_iSltu11] using exec_RTYPE (setNextPC m_c6 (cpuAdvance s_c6 4).pc) s_c6 (hag_c6.regs.next _) 6#5 10#5 11#5 .SLTU
              obtain ⟨m_c7, hret_c6, hbd_c7, hag_c7⟩ :=
                retire_gpr m_c6 s_c6 hag_c6 hbd_c6 4 c_iSltu11 11#5 (if (s_c6.reg 10#5).toNat < (s_c6.reg 6#5).toNat then 1 else 0) hcExec6
              have hst_c6 : stepScalar.run m_c6 = .ok (some c_iSltu11) m_c7 :=
                stepScalar_base m_c6 m_c7 s_c6 hag_c6 hbd_c6 hm2_6 hWin4_6 hSpan4_6 hSpan2_6 hSpan2b_6 0x006535b3#32 hcw6 hnrvc_6 c_iSltu11 (c_dec_14 m_c6 hbd_c6) hret_c6
              let s_c7 := cpuStep s_c6 c_iSltu11
              have hpc_c7 : s_c7.pc = cBase + BitVec.ofNat 64 24 := by simp [s_c7, cpuStep, hpc_c6, pc_step]
              have hmem_c7 : s_c7.mem = s6.mem := by simp [s_c7, cpuStep, hmem_c6]
              have hsp_c7 : s_c7.reg 2#5 = s6.reg 2#5 := by simp only [s_c7, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hsp_c6]
              have hra_c7 : s_c7.reg 1#5 = retAddr := by simp only [s_c7, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hra_c6]
              -- Step c7 (0x18): c.jr ra
              obtain ⟨fm, hst_c7, hbd_f, hag_f⟩ := step_c_ret m_c7 s_c7 hbd_c7 hag_c7 hmem_c7 hpc_c7 hra_c7
              let fs := cpuStep s_c7 iJrRa
              cases hFn5 with
              | ret hRet5 hStep5 _ _ => rw [hst_c5] at hStep5; cases hStep5; cases hRet5
              | step _ hStep5 _ _ hFn6 =>
                rw [hst_c5] at hStep5; cases hStep5
                cases hFn6 with
                | ret hRet6 hStep6 _ _ => rw [hst_c6] at hStep6; cases hStep6; cases hRet6
                | step _ hStep6 _ _ hFn7 =>
                  rw [hst_c6] at hStep6; cases hStep6
                  cases hFn7 with
                  | step hnret7 hStep7 _ _ _ =>
                    rw [hst_c7] at hStep7; cases hStep7; simp [isRetIns] at hnret7
                  | ret _ hStep7 hag_fc _ =>
                    rw [hst_c7] at hStep7; cases hStep7
                    have hreg_eq : ∀ r : Reg, fs.reg r = fcCpu.reg r := fun r => by
                      apply Option.some.inj; dsimp only [fs]; rw [← hag_f.regs.gprs r, hag_fc.gprs r]
                    let evsC : List Event :=
                      [mkEvent s6 c_iCli5_6, mkEvent s_c1 c_iDivu, mkEvent s_c2 c_iAddi6_32,
                       mkEvent s_c3 c_iCli11_1, mkEvent s_c4 c_iBltu, mkEvent s_c5 c_iAdd10,
                       mkEvent s_c6 c_iSltu11, mkEvent s_c7 iJrRa]
                    refine ⟨fcSail, fs, evsC, ?_, by simp [evsC, hov1], ?_, hbd_f, hag_f, ?_, ?_, ?_, ?_, ?_⟩
                    · intro pm ps evsR hTail
                      exact .step rfl rfl hst_c0 rfl hag_c1'
                        (.step rfl rfl hst_c1 rfl hag_c2'
                        (.step rfl rfl hst_c2 rfl hag_c3
                        (.step rfl rfl hst_c3 rfl hag_c4'
                        (.step rfl rfl hst_c4 rfl hag_c5'
                        (.step rfl rfl hst_c5 rfl hag_c6
                        (.step rfl rfl hst_c6 rfl hag_c7
                        (.ret rfl hst_c7 rfl hag_f hTail)))))))
                    · intro ev hev
                      simp only [evsC, List.mem_cons, List.not_mem_nil, or_false] at hev
                      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                        simp only [mkEvent, dataAccessesAt, targetAt]
                      · exact ⟨trivial, trivial, trivial⟩
                      · exact ⟨trivial, trivial, hsp_c1⟩
                      · exact ⟨trivial, trivial, hsp_c2⟩
                      · exact ⟨trivial, trivial, hsp_c3⟩
                      · exact ⟨trivial, trivial, hsp_c4⟩
                      · exact ⟨trivial, trivial, hsp_c5⟩
                      · exact ⟨trivial, trivial, hsp_c6⟩
                      · exact ⟨trivial, trivial, hsp_c7⟩
                    · simp only [fs, cpuStep, hra_c7]; exact mask1_eq_of_even _ hRaEven
                    · simp only [fs, cpuStep]; exact hmem_c7
                    · intro r hr
                      rw [hreg_eq (BitVec.ofNat 5 r)]
                      simpa using hRetC.1.2 r hr
                    · rw [hreg_eq 11#5, hRetC.2]
                      dsimp only [cEnv]; rw [hA0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]
                    · intro hnb
                      rw [hreg_eq 10#5]
                      have hres := hGuarC.result
                      rw [hProj] at hres
                      dsimp only [cEnv, Lantern.Reference.CompressedLen.spec, project] at hres
                      simpa only [show (10 : Reg) = 10#5 from rfl, hcArg_toNat] using hres.2.1 (by rw [hcArg_toNat]; exact hnb)

/-! ## Caller Prefix + Tail Proofs -/

private theorem bv64_sub32_add16_toNat (sp : Addr) (h32 : 32 ≤ sp.toNat) :
    (sp - 32#64 + 16#64).toNat = sp.toNat - 16 := by
  have hle : (32#64 : Addr) ≤ sp := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hsub : (sp - 32#64).toNat = sp.toNat - 32 := by
    rw [BitVec.toNat_sub_of_le hle, show (32#64 : Addr).toNat = 32 from rfl]
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64),
    Nat.mod_eq_of_lt (by have := sp.isLt; omega : sp.toNat - 32 + 16 < 2 ^ 64)]
  omega

private theorem within_payload_byte (a : Args) (hfit : Fits a.config configSize) {j : Nat} (hj : j < 8) :
    Within a.config configSize (addr a.config + 336#64 + BitVec.ofNat 64 j) := by
  dsimp only [Fits, configSize] at hfit
  unfold Within configSize
  have hnat : (addr a.config + 336#64 + BitVec.ofNat 64 j).toNat = a.config + 336 + j := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
      show (336 : Nat) % 2 ^ 64 = 336 from by decide,
      Nat.mod_eq_of_lt (by omega : a.config + 336 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.config + 336 + j < 2 ^ 64)]
  rw [hnat]; omega

private theorem within_out_byte (a : Args) (hfit : Fits a.out 8) {j : Nat} (hj : j < 8) :
    Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [addr_add_nat]; unfold Within
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
  omega

private def expectedReads (sp : Addr) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  if 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) ∨ 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) then
    [⟨true, sp - 32#64 + 16#64, 8⟩, ⟨true, sp - 32#64, 8⟩, ⟨false, addr a.config + 336#64, 8⟩, ⟨false, sp - 32#64 + 16#64, 8⟩]
  else
    [⟨true, sp - 32#64 + 16#64, 8⟩, ⟨true, sp - 32#64, 8⟩, ⟨false, addr a.config + 336#64, 8⟩,
     ⟨false, sp - 32#64, 8⟩, ⟨true, addr a.out, 8⟩, ⟨false, sp - 32#64 + 16#64, 8⟩]

private theorem eval_tail_ov_at52 (e : Env) (hi : BitVec 20) (lo : BitVec 12)
    (hWin62 : RAMWindow e.base 62) (hBase4 : e.base.toNat % 4 = 0)
    (hImgRead62 : ∀ p, Within e.base.toNat 62 p → e.canRead p 1 = true)
    (hSp32 : 32 ≤ (e.cpu.reg 2#5).toNat) (hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0)
    (hStackSubWin : ∀ {off : Nat}, off + 8 ≤ 32 → RAMWindow (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 off) 8)
    (hStackSpan : ∀ {off : Nat}, off + 8 ≤ 32 → canReadSpan e.canRead (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 off) 8 = true)
    (hRaEven : (e.cpu.reg 1#5).toNat % 2 = 0)
    (ms : SailMachine) (ss : CPU)
    (hBd : ScalarBoard ms) (hAg : StateAgrees e.canRead ms ss)
    (hPc : ss.pc = e.base + BitVec.ofNat 64 52)
    (hSp : ss.reg 2#5 = e.cpu.reg 2#5 - 32#64)
    (hCode : ∀ i < 60, ss.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hReadRa : read64Mem ss.mem (e.cpu.reg 2#5 - 32#64 + 16#64) = e.cpu.reg 1#5)
    (hPres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → ss.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ (mf : SailMachine) (sf : CPU) (evsTail : List Event),
      SailDWalk e.canRead 0 ms ss mf sf evsTail ∧
      evsTail.length = 4 ∧
      evsTail.flatMap Event.accesses = [⟨false, e.cpu.reg 2#5 - 32#64 + 16#64, 8⟩] ∧
      evsTail.filterMap (fun ev => ev.target.map e.calleeName) = [] ∧
      (∀ ev ∈ evsTail, ev.sp = e.cpu.reg 2#5 - 32#64 ∨ ev.sp = e.cpu.reg 2#5) ∧
      sf.pc = e.cpu.reg 1#5 ∧
      sf.reg 2#5 = e.cpu.reg 2#5 ∧
      sf.mem = ss.mem ∧
      sf.reg 10#5 = 4#64 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  have hWinS16 : RAMWindow (e.cpu.reg 2#5 - 32#64 + 16#64) 8 := hStackSubWin (off := 16) (by decide)
  have hSpanS16 : canReadSpan e.canRead (e.cpu.reg 2#5 - 32#64 + 16#64) 8 = true := hStackSpan (off := 16) (by decide)
  have hAlignS16 : (e.cpu.reg 2#5 - 32#64 + 16#64).toNat % 8 = 0 := by
    rw [bv64_sub32_add16_toNat _ hSp32]
    have hsp8 : (e.cpu.reg 2#5).toNat % 8 = 0 := by omega
    omega
  -- 0x34: c.li a0, 4
  have hw52 : readValue ss.mem (e.base + BitVec.ofNat 64 52) 2 = 0x4511#16 := by
    rw [read16_linked ss e.base hi lo 52 (by decide) hCode]; simp [linkedByte]; decide
  obtain ⟨m1, hs1, hB1, hA1⟩ :=
    step_cli10 ms ss e.base 52 (by decide) (by decide) 0x4511#16 4#6 rfl (dec_cli10_4 ms hBd) hw52 (by decide)
      hBd hAg hWin62 hBase4 hImgRead62 hPc
  let s1 := cpuStep ss iCli10_4
  have hPc1 : s1.pc = e.base + BitVec.ofNat 64 54 := by dsimp only [s1]; rw [cpuStep_cli10_4]; dsimp only [cpuAdvance]; rw [hPc, pc_step]; rfl
  have hSp1 : s1.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    dsimp only [s1]; rw [cpuStep_cli10_4, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hSp]
  have hMem1 : s1.mem = ss.mem := by dsimp only [s1]; rw [cpuStep_cli10_4]; rfl
  have hA0_1 : s1.reg 10#5 = 4#64 := by
    dsimp only [s1]; rw [cpuStep_cli10_4, cpuPut_reg_eq _ (by decide)]; rfl
  have hPres1 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
    dsimp only [s1]
    rw [cpuStep_cli10_4, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.1, cpuAdvance_reg, hPres r hr hr2]
  -- 0x36: c.ldsp ra, 16(sp)
  have hw54 : readValue s1.mem (e.base + BitVec.ofNat 64 54) 2 = 0x60c2#16 := by
    rw [hMem1, read16_linked ss e.base hi lo 54 (by decide) hCode]; simp [linkedByte]; decide
  obtain ⟨m2, hs2, hB2, hA2⟩ :=
    step_ldsp2_1 m1 s1 e.base 54 (by decide) (by decide) (hPc1 ▸ hw54) hB1 hA1 hWin62 hBase4 hImgRead62 hPc1
      (by rw [hSp1]; exact hWinS16) (by rw [hSp1]; exact hAlignS16) (by rw [hSp1]; exact hSpanS16)
  let s2 := cpuStep s1 iLdsp2_1
  have hPc2 : s2.pc = e.base + BitVec.ofNat 64 56 := by dsimp only [s2]; rw [cpuStep_ldsp2_1]; dsimp only [cpuAdvance]; rw [hPc1, pc_step]; rfl
  have hSp2 : s2.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    dsimp only [s2]; rw [cpuStep_ldsp2_1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hSp1]
  have hMem2 : s2.mem = ss.mem := by dsimp only [s2]; rw [cpuStep_ldsp2_1]; dsimp only [cpuPut, cpuAdvance]; exact hMem1
  have hA0_2 : s2.reg 10#5 = 4#64 := by
    dsimp only [s2]; rw [cpuStep_ldsp2_1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA0_1]
  have hRa2 : s2.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s2]; rw [cpuStep_ldsp2_1, cpuPut_reg_eq _ (by decide), hSp1, hMem1, hReadRa]
  have hPres2 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
    dsimp only [s2]
    rw [cpuStep_ldsp2_1, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.1, cpuAdvance_reg, hPres1 r hr hr2]
  -- 0x38: c.addi16sp 32
  have hw56 : readValue s2.mem (e.base + BitVec.ofNat 64 56) 2 = 0x6105#16 := by
    rw [hMem2, read16_linked ss e.base hi lo 56 (by decide) hCode]; simp [linkedByte]; decide
  obtain ⟨m3, hs3, hB3, hA3⟩ :=
    step_addi16spAdd m2 s2 e.base 56 (by decide) (by decide) (hPc2 ▸ hw56) hB2 hA2 hWin62 hBase4 hImgRead62 hPc2
  let s3 := cpuStep s2 iAddi16spAdd
  have hPc3 : s3.pc = e.base + BitVec.ofNat 64 58 := by dsimp only [s3]; rw [cpuStep_addi16spAdd]; dsimp only [cpuAdvance]; rw [hPc2, pc_step]; rfl
  have hSp3 : s3.reg 2#5 = e.cpu.reg 2#5 := by
    dsimp only [s3]; rw [cpuStep_addi16spAdd, cpuPut_reg_eq _ (by decide), hSp2]
    have h32 : (((2#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64 : BitVec 64) = 32#64 := rfl
    rw [h32, BitVec.sub_add_cancel]
  have hMem3 : s3.mem = ss.mem := by dsimp only [s3]; rw [cpuStep_addi16spAdd]; dsimp only [cpuPut, cpuAdvance]; exact hMem2
  have hA0_3 : s3.reg 10#5 = 4#64 := by
    dsimp only [s3]; rw [cpuStep_addi16spAdd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA0_2]
  have hRa3 : s3.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s3]; rw [cpuStep_addi16spAdd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hRa2]
  have hPres3 : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    by_cases hr2 : r = 2
    · subst hr2; exact hSp3
    · have hne2 : BitVec.ofNat 5 r ≠ 2#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        have hlt : r < 32 := by
          simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [Nat.mod_eq_of_lt hlt] at this; exact hr2 this
      dsimp only [s3]
      rw [cpuStep_addi16spAdd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 hne2, cpuAdvance_reg, hPres2 r hr hr2]
  -- 0x3a: c.jr ra
  have hw58 : readValue s3.mem (e.base + BitVec.ofNat 64 58) 2 = 0x8082#16 := by
    rw [hMem3, read16_linked ss e.base hi lo 58 (by decide) hCode]; simp [linkedByte]; decide
  obtain ⟨mf, hsf, _, hAf⟩ :=
    step_jrRa m3 s3 e.base 58 (by decide) (by decide) (hPc3 ▸ hw58) hB3 hA3 hWin62 hBase4 hImgRead62 hPc3 (hRa3 ▸ hRaEven)
  let sf := cpuStep s3 iJrRa
  let evsTail : List Event :=
    [mkEvent ss iCli10_4, mkEvent s1 iLdsp2_1, mkEvent s2 iAddi16spAdd, mkEvent s3 iJrRa]
  have hwTail : SailDWalk e.canRead 0 ms ss mf sf evsTail :=
    .step rfl rfl hs1 rfl hA1
      (.step rfl rfl hs2 rfl hA2
      (.step rfl rfl hs3 rfl hA3
      (.done rfl hsf rfl hAf)))
  refine ⟨mf, sf, evsTail, hwTail, rfl, ?_, ?_, ?_, ?_, hSp3, hMem3, hA0_3, hPres3⟩
  · simp only [evsTail, List.flatMap_cons, List.flatMap_nil, mkEvent, dataAccessesAt, hSp1,
      List.nil_append, List.append_nil]
  · simp [evsTail, mkEvent, targetAt]
  · intro ev hev
    simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl
    · left; simp [mkEvent, hSp]
    · left; simp [mkEvent, hSp1]
    · left; simp [mkEvent, hSp2]
    · right; simp [mkEvent, hSp3]
  · simp only [sf, cpuStep, hRa3]; exact mask1_eq_of_even _ hRaEven

set_option maxHeartbeats 1200000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hFix : fixEnv e)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ (mf : SailMachine) (sf : CPU) (evs : List Event),
      e.execRun e.sail e.cpu mf sf evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e sf evs) ∧
      Returned e ⟨mf, sf⟩ ∧
      evs.flatMap Event.accesses = expectedReads (e.cpu.reg 2#5) m a ∧
      calls e evs = ["lantern_compressed_len"] ∧
      evs.length = stepBound m a := by
  rcases hEnt with ⟨hcfg_al, hout_al, hfit_cfg, hfit_out, hapart⟩
  rcases hFix with ⟨hText, hEntOff, hBoardEq, hViewEq, hImgReadEq, hExecEq,
    cBase, hi, lo, _hReloc, hCalleeName, hTarget, hPlacedEq, hCR60, hCR61,
    hCWin, hCBase4, hCCode, hCProps⟩
  have hBoard0 : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 := hBoardEq ▸ hAdm.board
  have hView0 : StateAgrees e.canRead e.sail e.cpu := hViewEq ▸ hAdm.view
  have hPlaced0 : RAMWindow e.base (bytes0.size + 2) ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := hPlacedEq ▸ hAdm.placed
  have hWin62 : RAMWindow e.base 62 := hPlaced0.1
  have hBase4 : e.base.toNat % 4 = 0 := hPlaced0.2.1
  have hCode60 : ∀ i < 60, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := hPlaced0.2.2
  have hImgRead60 : ∀ p, Within e.base.toNat 60 p → e.canRead p 1 = true := by
    intro p hp; apply (hImgReadEq ▸ hAdm.imageRead) p; unfold image; rwa [hText]
  have hImgRead62 : ∀ p, Within e.base.toNat 62 p → e.canRead p 1 = true := by
    intro p hp
    by_cases hp60 : p.toNat < e.base.toNat + 60
    · exact hImgRead60 p ⟨hp.1, hp60⟩
    · have hno := hWin62.noWrap
      have h601 : e.base + 60#64 = p ∨ e.base + 61#64 = p := by
        have hlt : p.toNat = e.base.toNat + 60 ∨ p.toNat = e.base.toNat + 61 := by unfold Within at hp; omega
        rcases hlt with h60 | h61
        · left; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact h60.symm
        · right; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact h61.symm
      rcases h601 with rfl | rfl
      · exact hCR60
      · exact hCR61
  have hMem0 : ∀ p, e.cpu.mem p = m p := hAdm.memory
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hEntOff]
  have ha0 : e.cpu.reg 10#5 = addr a.config := hAdm.argRegs 0 (by simp [argsList, MaxMessageSize.argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.out := hAdm.argRegs 1 (by simp [argsList, MaxMessageSize.argsList])
  have hBound32 : e.bound = 32 := hAdm.stackBound
  have hSpRAM : 0x80000000 + 32 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := hAdm.stackRAM
  have hSp32 : 32 ≤ (e.cpu.reg 2#5).toNat := by omega
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := hAdm.spAligned
  have hRaEven : (e.cpu.reg 1#5).toNat % 2 = 0 := hAdm.raEven
  have hSpSub32 : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32 := by
    have hle : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [BitVec.toNat_sub_of_le hle, show (32#64 : BitVec 64).toNat = 32 from rfl]
  have hStackSubWin : ∀ {off : Nat}, off + 8 ≤ 32 → RAMWindow (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 off) 8 := by
    intro off hoff
    have hnat : (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 off).toNat = (e.cpu.reg 2#5).toNat - 32 + off := by
      rw [BitVec.toNat_add, hSpSub32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨by rw [hnat]; omega, by rw [hnat]; omega⟩
  have hStackSpan : ∀ {off : Nat}, off + 8 ≤ 32 → canReadSpan e.canRead (e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff; apply canReadSpan_of; intro j hj
    apply (hAdm.stackPerm _ ?_).1
    have hnat : ((e.cpu.reg 2#5 - 32#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 32 + off + j := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, hSpSub32, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32, hnat]; omega
  -- Step 0 (0x00): c.addi sp, -32
  obtain ⟨m1, hs0, hB1, hA1⟩ :=
    step_caddiSpSub e.sail e.cpu e.base hi lo hBoard0.1 hView0 hWin62 hBase4 hImgRead62 hCode60 hPc0
  let s1 := cpuStep e.cpu iCaddiSpSub
  have hPc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by dsimp only [s1]; rw [cpuStep_caddiSpSub]; dsimp only [cpuPut, cpuAdvance]; rw [hPc0, pc_step]; rfl
  have hSp1 : s1.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    have hneg : ((0x20#6 : BitVec 6).signExtend 64 : BitVec 64) = -32#64 := rfl
    simp only [s1, cpuStep, hneg]; rw [cpuPut_reg_eq _ (by decide)]
    exact (BitVec.sub_eq_add_neg (e.cpu.reg 2#5) 32#64).symm
  have hA1_1 : s1.reg 11#5 = addr a.out := by simp only [s1, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha1]
  have hA0_1 : s1.reg 10#5 = addr a.config := by simp only [s1, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha0]
  have hRa_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by simp only [s1, cpuStep]; rw [cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hMem1 : s1.mem = e.cpu.mem := by simp [s1, cpuStep]
  have hCode1 : ∀ i < 60, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := hMem1 ▸ hCode60
  -- Step 1 (0x02): c.sdsp ra, 16(sp)
  have hWinS16 : RAMWindow (s1.reg 2#5 + 16#64) 8 := by rw [hSp1]; exact hStackSubWin (off := 16) (by decide)
  have hAlignS16 : (s1.reg 2#5 + 16#64).toNat % 8 = 0 := by
    rw [hSp1, bv64_sub32_add16_toNat _ hSp32]; omega
  obtain ⟨m2, hs1, hB2, hA2⟩ :=
    step_sdsp2_1 m1 s1 e.base hi lo hB1 hA1 hWin62 hBase4 hImgRead62 hCode1 hPc1 hWinS16 hAlignS16
  let s2 := cpuStep s1 iSdsp2_1
  have hPc2 : s2.pc = e.base + BitVec.ofNat 64 4 := by dsimp only [s2]; rw [cpuStep_sdsp2_1]; dsimp only [cpuAdvance]; rw [hPc1, pc_step]
  have hSp2 : s2.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by dsimp only [s2]; rw [cpuStep_sdsp2_1]; dsimp only [cpuAdvance]; exact hSp1
  have hA1_2 : s2.reg 11#5 = addr a.out := by dsimp only [s2]; rw [cpuStep_sdsp2_1]; dsimp only [cpuAdvance]; exact hA1_1
  have hA0_2 : s2.reg 10#5 = addr a.config := by dsimp only [s2]; rw [cpuStep_sdsp2_1]; dsimp only [cpuAdvance]; exact hA0_1
  have hMem2_out : ∀ p, ¬Within (e.cpu.reg 2#5 - 32#64 + 16#64).toNat 8 p → s2.mem p = e.cpu.mem p := by
    intro p hnw; dsimp only [s2]; rw [cpuStep_sdsp2_1]; dsimp only; rw [hSp1]
    rw [show e.cpu.reg 2#5 - 32#64 + 16#64 = addr (e.cpu.reg 2#5 - 32#64 + 16#64).toNat from by
      apply BitVec.eq_of_toNat_eq; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]]
    have hfit : Fits (e.cpu.reg 2#5 - 32#64 + 16#64).toNat 8 := by unfold Fits; rw [bv64_sub32_add16_toNat _ hSp32]; omega
    rw [store64Mem_outside s1.mem _ _ hfit p hnw, hMem1]
  have hCode2 : ∀ i < 60, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => by
    rw [hMem2_out (e.base + BitVec.ofNat 64 i) (fun hw => (hAdm.stackApart (e.base + BitVec.ofNat 64 i) (by
      unfold Within at hw; rw [bv64_sub32_add16_toNat _ hSp32] at hw
      have hst : stack e (e.base + BitVec.ofNat 64 i) ↔
          (e.cpu.reg 2#5).toNat - 32 ≤ (e.base + BitVec.ofNat 64 i).toNat ∧
          (e.base + BitVec.ofNat 64 i).toNat < (e.cpu.reg 2#5).toNat := by
        unfold stack; rw [hBound32]; rfl
      rw [hst]; have := hSp32; omega)).1 (by
      unfold image Within; rw [hText, show bytes0.size = 60 from rfl]
      have hno := hWin62.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show e.base.toNat + i < 2 ^ 64 by omega)]; omega))]
    exact hCode60 i hi'
  -- Step 2 (0x04): c.sdsp a1, 0(sp)
  have hWinS0 : RAMWindow (s2.reg 2#5) 8 := by rw [hSp2]; simpa using hStackSubWin (off := 0) (by decide)
  have hAlignS0 : (s2.reg 2#5).toNat % 8 = 0 := by rw [hSp2, hSpSub32]; omega
  obtain ⟨m3, hs2, hB3, hA3⟩ :=
    step_sdsp0_11 m2 s2 e.base hi lo hB2 hA2 hWin62 hBase4 hImgRead62 hCode2 hPc2 hWinS0 hAlignS0
  let s3 := cpuStep s2 iSdsp0_11
  have hPc3 : s3.pc = e.base + BitVec.ofNat 64 6 := by dsimp only [s3]; rw [cpuStep_sdsp0_11]; dsimp only [cpuAdvance]; rw [hPc2, pc_step]
  have hSp3 : s3.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by dsimp only [s3]; rw [cpuStep_sdsp0_11]; dsimp only [cpuAdvance]; exact hSp2
  have hA0_3 : s3.reg 10#5 = addr a.config := by dsimp only [s3]; rw [cpuStep_sdsp0_11]; dsimp only [cpuAdvance]; exact hA0_2
  have hMem3_out : ∀ p, ¬Within (e.cpu.reg 2#5 - 32#64).toNat 8 p → s3.mem p = s2.mem p := by
    intro p hnw; dsimp only [s3]; rw [cpuStep_sdsp0_11]; dsimp only; rw [hSp2]
    rw [show e.cpu.reg 2#5 - 32#64 = addr (e.cpu.reg 2#5 - 32#64).toNat from by
      apply BitVec.eq_of_toNat_eq; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]]
    have hfit : Fits (e.cpu.reg 2#5 - 32#64).toNat 8 := by unfold Fits; rw [hSpSub32]; omega
    exact store64Mem_outside s2.mem _ _ hfit p hnw
  have hMem3_outside : ∀ p, ¬stack e p → s3.mem p = m p := fun p hnst => by
    have hn0 : ¬Within (e.cpu.reg 2#5 - 32#64).toNat 8 p := fun hw => hnst (by
      unfold Within at hw; rw [hSpSub32] at hw; unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32]; omega)
    have hn16 : ¬Within (e.cpu.reg 2#5 - 32#64 + 16#64).toNat 8 p := fun hw => hnst (by
      unfold Within at hw; rw [bv64_sub32_add16_toNat _ hSp32] at hw; unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32]; omega)
    rw [hMem3_out p hn0, hMem2_out p hn16, hMem0 p]
  have hCode3 : ∀ i < 60, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => by
    rw [hMem3_outside _ (fun hst => (hAdm.stackApart _ hst).1 (by
      unfold image Within; rw [hText, show bytes0.size = 60 from rfl]
      have hno := hWin62.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show e.base.toNat + i < 2 ^ 64 by omega)]; omega)), ← hMem0]
    exact hCode60 i hi'
  have hMem3_ra : read64Mem s3.mem (e.cpu.reg 2#5 - 32#64 + 16#64) = e.cpu.reg 1#5 := by
    have hs3_disj : ∀ k < 8,
        s3.mem ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 k) =
          s2.mem ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 k) := fun k hk => by
      apply hMem3_out
      unfold Within; rw [BitVec.toNat_add, bv64_sub32_add16_toNat _ hSp32, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega), hSpSub32]
      omega
    rw [read64Mem_congr s3.mem s2.mem _ hs3_disj]
    have hfit : Fits (e.cpu.reg 2#5 - 32#64 + 16#64).toNat 8 := by unfold Fits; rw [bv64_sub32_add16_toNat _ hSp32]; omega
    have hadr : addr (e.cpu.reg 2#5 - 32#64 + 16#64).toNat = e.cpu.reg 2#5 - 32#64 + 16#64 := by
      apply BitVec.eq_of_toNat_eq; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
    have hs2_eq : s2.mem = store64Mem s1.mem (addr (e.cpu.reg 2#5 - 32#64 + 16#64).toNat) (e.cpu.reg 1#5) := by
      have hm : s2.mem = store64Mem s1.mem (e.cpu.reg 2#5 - 32#64 + 16#64) (e.cpu.reg 1#5) := by
        dsimp only [s2]; rw [cpuStep_sdsp2_1]; simp only [hSp1, hRa_1]
      rwa [← hadr] at hm
    have hs2_rd := read64Mem_store64Mem s1.mem (e.cpu.reg 2#5 - 32#64 + 16#64).toNat (e.cpu.reg 1#5) hfit
    rw [← hs2_eq, hadr] at hs2_rd; exact hs2_rd
  have hMem3_out_ptr : read64Mem s3.mem (e.cpu.reg 2#5 - 32#64) = addr a.out := by
    have hfit : Fits (e.cpu.reg 2#5 - 32#64).toNat 8 := by unfold Fits; rw [hSpSub32]; omega
    have hadr : addr (e.cpu.reg 2#5 - 32#64).toNat = e.cpu.reg 2#5 - 32#64 := by
      apply BitVec.eq_of_toNat_eq; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
    have hs3_eq : s3.mem = store64Mem s2.mem (addr (e.cpu.reg 2#5 - 32#64).toNat) (addr a.out) := by
      have hm : s3.mem = store64Mem s2.mem (e.cpu.reg 2#5 - 32#64) (addr a.out) := by
        dsimp only [s3]; rw [cpuStep_sdsp0_11]; simp only [hSp2, hA1_2]
      rwa [← hadr] at hm
    have hs3_rd := read64Mem_store64Mem s2.mem (e.cpu.reg 2#5 - 32#64).toNat (addr a.out) hfit
    rw [← hs3_eq, hadr] at hs3_rd; exact hs3_rd
  -- Step 3 (0x06): ld a0, 336(a0)
  have hPayloadAddr : addr a.config + 336#64 = addr (a.config + maxPayloadSizeOffset) := by
    dsimp only [maxPayloadSizeOffset]
    rw [addr_add_nat]
  have hPaySpan : canReadSpan e.canRead (s3.reg 10#5 + 336#64) 8 = true := by
    rw [hA0_3]; apply canReadSpan_of; intro j hj
    exact hAdm.readPerm _ (within_payload_byte a hfit_cfg hj)
  have hfit_pay : Fits (a.config + maxPayloadSizeOffset) 8 := by
    dsimp only [Fits, configSize, maxPayloadSizeOffset] at hfit_cfg ⊢; omega
  have hPayWin : RAMWindow (s3.reg 10#5 + 336#64) 8 := by
    rw [hA0_3, hPayloadAddr]
    apply ramWindow_of_canRead8 e.canRead hBoard0.2 hfit_pay; intro j hj
    rw [← hPayloadAddr]; exact hAdm.readPerm _ (within_payload_byte a hfit_cfg hj)
  have hPayAlign : (s3.reg 10#5 + 336#64).toNat % 8 = 0 := by
    rw [hA0_3, hPayloadAddr, addr]
    dsimp only [Fits, configSize, maxPayloadSizeOffset] at hfit_cfg ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + 336 < 2 ^ 64)]
    omega
  obtain ⟨m4, hs3, hB4, hA4⟩ :=
    step_ld336_10 m3 s3 e.base hi lo hB3 hA3 hWin62 hBase4 hImgRead62 hCode3 hPc3 hPayWin hPaySpan hPayAlign
  let s4 := cpuStep s3 iLd336_10
  have hPc4 : s4.pc = e.base + BitVec.ofNat 64 10 := by dsimp only [s4]; rw [cpuStep_ld336_10]; dsimp only [cpuAdvance]; rw [hPc3, pc_step]; rfl
  have hSp4 : s4.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    dsimp only [s4]; rw [cpuStep_ld336_10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hSp3]
  have hMem4 : s4.mem = s3.mem := by dsimp only [s4]; rw [cpuStep_ld336_10]; dsimp only [cpuPut, cpuAdvance]; rfl
  have hA0_4 : s4.reg 10#5 = BitVec.ofNat 64 (maxPayloadSizeAt m a.config) := by
    have hdisj : ∀ k < 8, s3.mem ((addr a.config + 336#64) + BitVec.ofNat 64 k) = m ((addr a.config + 336#64) + BitVec.ofNat 64 k) := by
      intro k hk
      apply hMem3_outside
      intro hst
      exact (hAdm.stackApart _ hst).2.1 (within_payload_byte a hfit_cfg hk)
    dsimp only [s4]
    rw [cpuStep_ld336_10, cpuPut_reg_eq _ (by decide), hA0_3, read64Mem_congr s3.mem m _ hdisj, hPayloadAddr]
    have hcongr : read64Mem m (addr (a.config + maxPayloadSizeOffset)) = BitVec.ofNat 64 (maxPayloadSizeAt m a.config) := by
      apply BitVec.eq_of_toNat_eq
      rw [read64Mem_eq_u64At _ _ hfit_pay, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (maxPayloadSizeAt_lt m a.config)]
      rfl
    exact hcongr
  -- Step 4 (0x0a): auipc ra, hi
  obtain ⟨m5, hs4, hB5, hA5⟩ :=
    step_auipc m4 s4 e.base hi lo hB4 hA4 hWin62 hBase4 hImgRead62 (hMem4 ▸ hCode3) hPc4
  let s5 := cpuStep s4 (iAuipc hi)
  have hPc5 : s5.pc = e.base + BitVec.ofNat 64 14 := by dsimp only [s5]; rw [cpuStep_auipc]; dsimp only [cpuAdvance]; rw [hPc4, pc_step]; rfl
  have hSp5 : s5.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    dsimp only [s5]; rw [cpuStep_auipc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hSp4]
  have hMem5 : s5.mem = s3.mem := by dsimp only [s5]; rw [cpuStep_auipc]; dsimp only [cpuPut, cpuAdvance]; exact hMem4
  have hA0_5 : s5.reg 10#5 = BitVec.ofNat 64 (maxPayloadSizeAt m a.config) := by
    dsimp only [s5]; rw [cpuStep_auipc, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA0_4]
  have hRa_5 : s5.reg 1#5 = e.base + 10#64 + (hi.signExtend 64 <<< 12) := by
    dsimp only [s5]; rw [cpuStep_auipc, cpuPut_reg_eq _ (by decide), hPc4, signExtend_auipc_shift]
  -- Step 5 (0x0e): jalr ra, lo(ra)
  have hTgt_e2 : (s5.reg 1#5 + lo.signExtend 64).toNat % 2 = 0 := by
    rw [hRa_5, hTarget]; omega
  obtain ⟨m6, hs5, hB6, hA6⟩ :=
    step_jalr m5 s5 e.base hi lo hB5 hA5 hWin62 hBase4 hImgRead62 (hMem5 ▸ hCode3) hPc5 hTgt_e2
  let s6 := cpuStep s5 (iJalr lo)
  have hPc6 : s6.pc = cBase := by
    dsimp only [s6]; rw [cpuStep_jalr, sail_update_even _ hTgt_e2, hRa_5, hTarget]
  have hRa6 : s6.reg 1#5 = e.base + BitVec.ofNat 64 18 := by
    dsimp only [s6]; rw [cpuStep_jalr_reg, cpuPut_reg_eq _ (by decide)]
    dsimp only [cpuAdvance]; rw [hPc5, pc_step]
  have hSp6 : s6.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    dsimp only [s6]; rw [cpuStep_jalr_reg, cpuPut_reg_ne _ (by decide) (by decide), hSp5]
  have hA0_6 : s6.reg 10#5 = BitVec.ofNat 64 (maxPayloadSizeAt m a.config) := by
    dsimp only [s6]; rw [cpuStep_jalr_reg, cpuPut_reg_ne _ (by decide) (by decide), hA0_5]
  have hMem6 : s6.mem = s3.mem := by dsimp only [s6]; rw [cpuStep_jalr]; dsimp only [cpuPut, cpuAdvance]; exact hMem5
  have hPres6 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
    have hne2 : BitVec.ofNat 5 r ≠ 2#5 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      have hlt : r < 32 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [Nat.mod_eq_of_lt hlt] at this; exact hr2 this
    have h6 : s6.reg (BitVec.ofNat 5 r) = s5.reg (BitVec.ofNat 5 r) := by
      dsimp only [s6]; rw [cpuStep_jalr_reg, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.1]
    have h5 : s5.reg (BitVec.ofNat 5 r) = s4.reg (BitVec.ofNat 5 r) := by
      dsimp only [s5]; rw [cpuStep_auipc, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.1, cpuAdvance_reg]
    have h4 : s4.reg (BitVec.ofNat 5 r) = s3.reg (BitVec.ofNat 5 r) := by
      dsimp only [s4]; rw [cpuStep_ld336_10, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.1, cpuAdvance_reg]
    have h3 : s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      have hs31 : s3.reg (BitVec.ofNat 5 r) = s1.reg (BitVec.ofNat 5 r) := by dsimp only [s3]; rw [cpuStep_sdsp0_11]; dsimp only [cpuAdvance, s2]; rw [cpuStep_sdsp2_1]; rfl
      rw [hs31]; dsimp only [s1]
      rw [cpuStep_caddiSpSub, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 hne2, cpuAdvance_reg]
    rw [h6, h5, h4, h3]
  have hCCode6 : ∀ i < 26, s6.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i := fun i hi' => by
    rw [hMem6, hMem3_outside _ (fun hst => (hCProps _ (by
      have hno := hCWin.noWrap; unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cBase.toNat + i < 2 ^ 64)]; omega)).2.1 hst), ← hMem0]
    exact hCCode i hi'
  have hRa6Even : (e.base + BitVec.ofNat 64 18).toNat % 2 = 0 := by
    have hno := hWin62.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 18 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : e.base.toNat + 18 < 2 ^ 64)]
    omega
  have hSp6Align : (s6.reg 2#5).toNat % 16 = 0 := by rw [hSp6, hSpSub32]; omega
  have hSp6RAM : 0x80000000 ≤ (s6.reg 2#5).toNat ∧ (s6.reg 2#5).toNat ≤ 0x100000000 := by
    rw [hSp6, hSpSub32]; omega
  -- Callee execution + specification composition
  obtain ⟨fm, fs, evsC, hCWalk, hCLen, hCInfo, hBd_f, hAg_f, hPc_f, hMem_f, hPres_f, hA1_f, hA0_f⟩ :=
    callee_trace_and_spec e.canRead m6 s6 cBase (e.base + BitVec.ofNat 64 18)
      (maxPayloadSizeAt m a.config) (maxPayloadSizeAt_lt m a.config)
      hB6 hA6 hCWin hCBase4 (fun p hp => (hCProps p hp).1) hCCode6 hPc6 hA0_6 hRa6 hRa6Even hSp6Align hSp6RAM
  have hMem_f3 : fs.mem = s3.mem := hMem_f.trans hMem6
  have hSp_f : fs.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hPres_f 2 (by simp [lp64dPreservedRegs]), hSp6]
  have hPres_f0 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fs.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 =>
    (hPres_f r hr).trans (hPres6 r hr hr2)
  have hCode_f : ∀ i < 60, fs.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := hMem_f3 ▸ hCode3
  let evsPre : List Event :=
    [mkEvent e.cpu iCaddiSpSub, mkEvent s1 iSdsp2_1, mkEvent s2 iSdsp0_11,
     mkEvent s3 iLd336_10, mkEvent s4 (iAuipc hi), mkEvent s5 (iJalr lo)] ++ evsC
  have hwLift : ∀ pm ps evsTail, SailDWalk e.canRead 0 fm fs pm ps evsTail →
      SailDWalk e.canRead 0 e.sail e.cpu pm ps (evsPre ++ evsTail) := fun pm ps evsTail hTail => by
    simp only [evsPre, List.cons_append, List.nil_append]
    exact .step rfl rfl hs0 rfl hA1
      (.step rfl rfl hs1 rfl hA2
      (.step rfl rfl hs2 rfl hA3
      (.step rfl rfl hs3 rfl hA4
      (.step rfl rfl hs4 rfl hA5
      (.call rfl hs5 rfl hA6 (hCWalk pm ps evsTail hTail))))))
  have hPre_acc : evsPre.flatMap Event.accesses =
      [⟨true, e.cpu.reg 2#5 - 32#64 + 16#64, 8⟩, ⟨true, e.cpu.reg 2#5 - 32#64, 8⟩, ⟨false, addr a.config + 336#64, 8⟩] := by
    have hC_nil : evsC.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hCInfo ev hev).1
    simp only [evsPre, List.flatMap_cons,
      mkEvent, dataAccessesAt, hSp1, hSp2, hA0_3, hC_nil, List.cons_append, List.nil_append, List.append_nil]
  have hPre_calls : calls e evsPre = ["lantern_compressed_len"] := by
    have hC_nc : evsC.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ev hev; rw [(hCInfo ev hev).2.1]; rfl
    unfold calls
    simp only [evsPre, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      mkEvent, targetAt, hRa_5, hTarget, sail_update_even _ (by omega : cBase.toNat % 2 = 0), Option.map_none, Option.map_some, hC_nc, hCalleeName]
    rfl
  have hPre_len : evsPre.length = 6 + (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 6 else 8) := by
    simp only [evsPre, List.length_append, List.length_cons, List.length_nil, hCLen]
  have hsub32 : e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 32#64) = 32#64 := by
    apply BitVec.eq_of_toNat_eq
    have hle : (e.cpu.reg 2#5 - 32#64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [hSpSub32]; omega)
    rw [BitVec.toNat_sub_of_le hle, hSpSub32, BitVec.toNat_ofNat]; omega
  have hPre_sp : ∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 32 := by
    intro ev hev
    simp only [evsPre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | hevC
    · simp [mkEvent]
    · simp [mkEvent, hSp1, hsub32]
    · simp [mkEvent, hSp2, hsub32]
    · simp [mkEvent, hSp3, hsub32]
    · simp [mkEvent, hSp4, hsub32]
    · simp [mkEvent, hSp5, hsub32]
    · rw [(hCInfo ev hevC).2.2, hSp6, hsub32]; decide
  have hPre_sp_or : ∀ ev ∈ evsPre, ev.sp = e.cpu.reg 2#5 - 32#64 ∨ ev.sp = e.cpu.reg 2#5 := by
    intro ev hev
    simp only [evsPre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | hevC
    · right; rfl
    · left; simp [mkEvent, hSp1]
    · left; simp [mkEvent, hSp2]
    · left; simp [mkEvent, hSp3]
    · left; simp [mkEvent, hSp4]
    · left; simp [mkEvent, hSp5]
    · left; rw [(hCInfo ev hevC).2.2, hSp6]
  -- Step 6 (0x12): c.bnez a1, +34
  obtain ⟨m7, hs6, hB7, hA7⟩ :=
    step_cbnez fm fs e.base hi lo hBd_f hAg_f hWin62 hBase4 hImgRead62 hCode_f hPc_f
  let s7 := cpuStep fs iCbnez
  have hSp7 : s7.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by dsimp only [s7]; rw [cpuStep_cbnez]; exact hSp_f
  have hMem7 : s7.mem = s3.mem := by dsimp only [s7]; rw [cpuStep_cbnez]; exact hMem_f3
  have hPres7 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
    dsimp only [s7]; rw [cpuStep_cbnez]; exact hPres_f0 r hr hr2
  have hA0_7 : s7.reg 10#5 = fs.reg 10#5 := by rw [show s7 = cpuStep fs iCbnez from rfl, cpuStep_cbnez, with_pc_reg]
  have hCode7 : ∀ i < 60, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := hMem7 ▸ hCode3
  have hStackUse_helper : ∀ (xs : List Event),
      (∀ ev ∈ xs, ev.sp = e.cpu.reg 2#5 - 32#64 ∨ ev.sp = e.cpu.reg 2#5) →
      stackUse e xs ≤ 32 := by
    intro xs hxs
    unfold stackUse
    have hfold : ∀ (ys : List Event) (init : Nat),
        (∀ ev ∈ ys, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 32) → init ≤ 32 →
        (ys.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max init ≤ 32 := by
      intro ys; induction ys with
      | nil => intro init _ hi; exact hi
      | cons y ys ih =>
        intro init hy hi; apply ih _ (fun ev hev => hy ev (by simp [hev]))
        exact Nat.max_le.mpr ⟨hi, hy y (by simp)⟩
    refine hfold xs 0 (fun ev hev => ?_) (by decide)
    rcases hxs ev hev with h32 | h0
    · rw [h32, hsub32]; decide
    · rw [h0]; simp
  by_cases hov1 : 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config)
  · -- Branch 1: Callee overflow (`a1 = 1`), jump to 0x34 (`52`)
    have ha1_t : fs.reg 11#5 ≠ 0#64 := by rw [hA1_f]; simp [hov1]
    have hPc7 : s7.pc = e.base + BitVec.ofNat 64 52 := by
      dsimp only [s7]; rw [cpuStep_cbnez, ite_eq_left ha1_t, hPc_f, pc_step]
    obtain ⟨mf, sf, evsOv, hwOv, hOvLen, hOvAcc, hOvCalls, hOvSp, hPc_sf, hSp_sf, hMem_sf0, hA0_sf, hPres_sf⟩ :=
      eval_tail_ov_at52 e hi lo hWin62 hBase4 hImgRead62 hSp32 hSpAlign hStackSubWin hStackSpan hRaEven
        m7 s7 hB7 hA7 hPc7 hSp7 hCode7 (hMem7 ▸ hMem3_ra) hPres7
    let evsTail : List Event := mkEvent fs iCbnez :: evsOv
    let evs : List Event := evsPre ++ evsTail
    have hWalk : e.execRun e.sail e.cpu mf sf evs := by
      rw [hExecEq]; exact hwLift mf sf evsTail (.step rfl rfl hs6 rfl hA7 hwOv)
    have hOr : 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) ∨ 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) := Or.inl hov1
    have hevs_acc : evs.flatMap Event.accesses = expectedReads (e.cpu.reg 2#5) m a := by
      simp only [evs, evsTail, expectedReads, hOr, ↓reduceIte, List.flatMap_append, hPre_acc,
        List.flatMap_cons, mkEvent, dataAccessesAt, hOvAcc, List.cons_append, List.nil_append]
    have hreads : ∀ p ∈ (project e sf evs).reads, spec.readable m a p := by
      intro p hp
      change p ∈ dataBytes e false evs at hp
      unfold dataBytes at hp; rw [hevs_acc] at hp
      simp only [expectedReads, hOr, ↓reduceIte, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨⟨da, ⟨hda, hwr⟩, hpa⟩, hfilt⟩
      dsimp only [spec, MaxMessageSize.spec, MaxMessageSize.readable]
      rcases hda with rfl | rfl | rfl | rfl
      · cases hwr
      · cases hwr
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
        rcases hpa with ⟨j, hj, rfl⟩
        exact within_payload_byte a hfit_cfg hj
      · exfalso
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
        rcases hpa with ⟨j, hj, rfl⟩
        have hstk : stack e ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j) := by
          have hnat : ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
            rw [BitVec.toNat_add, bv64_sub32_add16_toNat _ hSp32, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
          unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32, hnat]; omega
        simp [hstk] at hfilt
    have hwrites : ∀ p ∈ (project e sf evs).writes, spec.writable m a p := by
      intro p hp
      change p ∈ dataBytes e true evs at hp
      unfold dataBytes at hp; rw [hevs_acc] at hp
      simp only [expectedReads, hOr, ↓reduceIte, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨⟨da, ⟨hda, hwr⟩, hpa⟩, hfilt⟩
      rcases hda with rfl | rfl | rfl | rfl
      · exfalso
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
        rcases hpa with ⟨j, hj, rfl⟩
        have hstk : stack e ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j) := by
          have hnat : ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
            rw [BitVec.toNat_add, bv64_sub32_add16_toNat _ hSp32, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
          unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32, hnat]; omega
        simp [hstk] at hfilt
      · exfalso
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
        rcases hpa with ⟨j, hj, rfl⟩
        have hstk : stack e ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j) := by
          have hnat : ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 32 + j := by
            rw [BitVec.toNat_add, hSpSub32, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
          unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32, hnat]; omega
        simp [hstk] at hfilt
      · cases hwr
      · cases hwr
    have hCalls : calls e evs = ["lantern_compressed_len"] := by
      have hpc' : evsPre.filterMap (fun ev => ev.target.map e.calleeName) = ["lantern_compressed_len"] := hPre_calls
      unfold calls; dsimp only [evs]; rw [List.filterMap_append, hpc']
      simp only [evsTail, List.filterMap_cons, mkEvent, targetAt, Option.map_none, hOvCalls, List.append_nil]
    have hStackUse : stackUse e evs ≤ 32 := by
      apply hStackUse_helper; intro ev hev
      rw [List.mem_append] at hev
      rcases hev with hp | ht
      · exact hPre_sp_or ev hp
      · simp only [evsTail, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · left; simp [mkEvent, hSp_f]
        · exact hOvSp ev ht'
    have hMem_sf : ∀ p, ¬stack e p → sf.mem p = m p := fun p hnst => by
      rw [hMem_sf0, hMem7, hMem3_outside p hnst]
    have hSt_sf : (sf.reg 10#5).toNat = Status.INVALID_OVERFLOW := by rw [hA0_sf]; rfl
    have hSameOut : SameBytes m sf.mem a.out 8 := fun j hj => by
      apply hMem_sf; intro hst; apply (hAdm.stackApart _ hst).2.2 (by rw [← addr_add_nat]; exact within_out_byte a hfit_out hj)
    have hLen : evs.length = stepBound m a := by
      dsimp only [evs]; rw [List.length_append, hPre_len]; simp only [evsTail, List.length_cons, hOvLen]
      unfold stepBound; simp [hov1]
    have hGeFramed : 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) := by
      unfold framedNat framingOverhead; omega
    have hGuar : spec.Guarantees .riscv64 stepBound (stack e) m a (project e sf evs) :=
      { result := by dsimp only [project]; exact (spec_result_overflow hGeFramed).mpr ⟨hSt_sf, hSameOut⟩
        writes := fun p hp => Or.inl (hwrites p hp)
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p _ _ hnstk => hMem_sf p hnstk
        rollback := fun _ _ hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := by simp [project, hCalls, spec, MaxMessageSize.spec]
        stack := by dsimp only [project, spec, MaxMessageSize.spec, MaxMessageSize.stackBytes]; exact hStackUse
        steps := by dsimp only [project]; exact Nat.le_of_eq hLen
        effects := by simp [project, spec, MaxMessageSize.spec] }
    exact ⟨mf, sf, evs, hWalk, hGuar, ⟨hPc_sf, hPres_sf⟩, hevs_acc, hCalls, hLen⟩
  · -- Branch 2 or 3: `a1 = 0`, fall through to `0x14` (`20`)
    have hlt_bn : boundNat (maxPayloadSizeAt m a.config) < 2 ^ 64 := by omega
    have ha1_f : ¬(fs.reg 11#5 ≠ 0#64) := by rw [hA1_f]; simp [hov1]
    have hPc7 : s7.pc = e.base + BitVec.ofNat 64 20 := by
      dsimp only [s7]; rw [cpuStep_cbnez, ite_eq_right ha1_f]; dsimp only [cpuAdvance]; rw [hPc_f, pc_step]
    -- Step 7 (0x14): addi t0, a0, 1024
    obtain ⟨m8, hs7, hB8, hA8⟩ :=
      step_addi5_10 m7 s7 e.base hi lo hB7 hA7 hWin62 hBase4 hImgRead62 hCode7 hPc7
    let s8 := cpuStep s7 iAddi5_10
    have hPc8 : s8.pc = e.base + BitVec.ofNat 64 24 := by dsimp only [s8]; rw [cpuStep_addi5_10]; dsimp only [cpuAdvance]; rw [hPc7, pc_step]; rfl
    have hSp8 : s8.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
      dsimp only [s8]; rw [cpuStep_addi5_10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hSp7]
    have hMem8 : s8.mem = s3.mem := by dsimp only [s8]; rw [cpuStep_addi5_10]; dsimp only [cpuPut, cpuAdvance]; exact hMem7
    have hA0_8 : s8.reg 10#5 = BitVec.ofNat 64 (boundNat (maxPayloadSizeAt m a.config)) := by
      dsimp only [s8]; rw [cpuStep_addi5_10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA0_7]
      apply BitVec.eq_of_toNat_eq
      rw [hA0_f hlt_bn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_bn]
    have hT0_8 : s8.reg 5#5 = BitVec.ofNat 64 (boundNat (maxPayloadSizeAt m a.config)) + 1024#64 := by
      dsimp only [s8]; rw [cpuStep_addi5_10, cpuPut_reg_eq _ (by decide), hA0_7]
      have hba : fs.reg 10#5 = BitVec.ofNat 64 (boundNat (maxPayloadSizeAt m a.config)) := by
        apply BitVec.eq_of_toNat_eq
        rw [hA0_f hlt_bn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_bn]
      rw [hba]
    have hPres8 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
      dsimp only [s8]
      rw [cpuStep_addi5_10, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1, cpuAdvance_reg, hPres7 r hr hr2]
    have hCode8 : ∀ i < 60, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := hMem8 ▸ hCode3
    -- Step 8 (0x18): bltu t0, a0, +28
    obtain ⟨m9, hs8, hB9, hA9⟩ :=
      step_bltu m8 s8 e.base hi lo hB8 hA8 hWin62 hBase4 hImgRead62 hCode8 hPc8
    let s9 := cpuStep s8 iBltu
    have hSp9 : s9.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by rw [show s9 = cpuStep s8 iBltu from rfl, cpuStep_bltu, with_pc_reg]; exact hSp8
    have hMem9 : s9.mem = s3.mem := by rw [show s9 = cpuStep s8 iBltu from rfl, cpuStep_bltu, with_pc_mem]; exact hMem8
    have hPres9 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
      rw [show s9 = cpuStep s8 iBltu from rfl, cpuStep_bltu, with_pc_reg]; exact hPres8 r hr hr2
    have hCode9 : ∀ i < 60, s9.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := hMem9 ▸ hCode3
    have hbltu_iff : (s8.reg 5#5).toNat < (s8.reg 10#5).toNat ↔ 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) := by
      rw [hT0_8, hA0_8, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt_bn, show 1024 % 2 ^ 64 = 1024 from by decide]
      unfold framedNat framingOverhead
      change (boundNat (maxPayloadSizeAt m a.config) + 1024) % 2 ^ 64 < boundNat (maxPayloadSizeAt m a.config) ↔
        2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) + 1024
      omega
    by_cases hov2 : 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config)
    · -- Branch 2: Framing overflow -> jump to 0x34 (`52`)
      have hbl_t : (s8.reg 5#5).toNat < (s8.reg 10#5).toNat := hbltu_iff.mpr hov2
      have hPc9 : s9.pc = e.base + BitVec.ofNat 64 52 := by
        rw [show s9 = cpuStep s8 iBltu from rfl, cpuStep_bltu, ite_eq_left hbl_t, hPc8, pc_step]
      obtain ⟨mf, sf, evsOv, hwOv, hOvLen, hOvAcc, hOvCalls, hOvSp, hPc_sf, hSp_sf, hMem_sf0, hA0_sf, hPres_sf⟩ :=
        eval_tail_ov_at52 e hi lo hWin62 hBase4 hImgRead62 hSp32 hSpAlign hStackSubWin hStackSpan hRaEven
          m9 s9 hB9 hA9 hPc9 hSp9 hCode9 (hMem9 ▸ hMem3_ra) hPres9
      let evsTail : List Event := [mkEvent fs iCbnez, mkEvent s7 iAddi5_10, mkEvent s8 iBltu] ++ evsOv
      let evs : List Event := evsPre ++ evsTail
      have hWalk : e.execRun e.sail e.cpu mf sf evs := by
        rw [hExecEq]; exact hwLift mf sf evsTail
          (.step rfl rfl hs6 rfl hA7
          (.step rfl rfl hs7 rfl hA8
          (.step rfl rfl hs8 rfl hA9 hwOv)))
      have hOr : 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) ∨ 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) := Or.inr hov2
      have hevs_acc : evs.flatMap Event.accesses = expectedReads (e.cpu.reg 2#5) m a := by
        simp only [evs, evsTail, expectedReads, hOr, ↓reduceIte, List.flatMap_append, hPre_acc,
          List.flatMap_cons, mkEvent, dataAccessesAt, hOvAcc, List.cons_append, List.nil_append]
      have hreads : ∀ p ∈ (project e sf evs).reads, spec.readable m a p := by
        intro p hp
        change p ∈ dataBytes e false evs at hp
        unfold dataBytes at hp; rw [hevs_acc] at hp
        simp only [expectedReads, hOr, ↓reduceIte, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨⟨da, ⟨hda, hwr⟩, hpa⟩, hfilt⟩
        dsimp only [spec, MaxMessageSize.spec, MaxMessageSize.readable]
        rcases hda with rfl | rfl | rfl | rfl
        · cases hwr
        · cases hwr
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
          rcases hpa with ⟨j, hj, rfl⟩
          exact within_payload_byte a hfit_cfg hj
        · exfalso
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
          rcases hpa with ⟨j, hj, rfl⟩
          have hstk : stack e ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j) := by
            have hnat : ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
              rw [BitVec.toNat_add, bv64_sub32_add16_toNat _ hSp32, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
            unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32, hnat]; omega
          simp [hstk] at hfilt
      have hwrites : ∀ p ∈ (project e sf evs).writes, spec.writable m a p := by
        intro p hp
        change p ∈ dataBytes e true evs at hp
        unfold dataBytes at hp; rw [hevs_acc] at hp
        simp only [expectedReads, hOr, ↓reduceIte, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨⟨da, ⟨hda, hwr⟩, hpa⟩, hfilt⟩
        rcases hda with rfl | rfl | rfl | rfl
        · exfalso
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
          rcases hpa with ⟨j, hj, rfl⟩
          have hstk : stack e ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j) := by
            have hnat : ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
              rw [BitVec.toNat_add, bv64_sub32_add16_toNat _ hSp32, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
            unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32, hnat]; omega
          simp [hstk] at hfilt
        · exfalso
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
          rcases hpa with ⟨j, hj, rfl⟩
          have hstk : stack e ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j) := by
            have hnat : ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 32 + j := by
              rw [BitVec.toNat_add, hSpSub32, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
            unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32, hnat]; omega
          simp [hstk] at hfilt
        · cases hwr
        · cases hwr
      have hCalls : calls e evs = ["lantern_compressed_len"] := by
        have hpc' : evsPre.filterMap (fun ev => ev.target.map e.calleeName) = ["lantern_compressed_len"] := hPre_calls
        unfold calls; dsimp only [evs]; rw [List.filterMap_append, hpc']
        simp only [evsTail, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          mkEvent, targetAt, Option.map_none, hOvCalls, List.append_nil]
      have hStackUse : stackUse e evs ≤ 32 := by
        apply hStackUse_helper; intro ev hev
        rw [List.mem_append] at hev
        rcases hev with hp | ht
        · exact hPre_sp_or ev hp
        · simp only [evsTail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with (rfl | rfl | rfl) | ht'
          · left; simp [mkEvent, hSp_f]
          · left; simp [mkEvent, hSp7]
          · left; simp [mkEvent, hSp8]
          · exact hOvSp ev ht'
      have hMem_sf : ∀ p, ¬stack e p → sf.mem p = m p := fun p hnst => by
        rw [hMem_sf0, hMem9, hMem3_outside p hnst]
      have hSt_sf : (sf.reg 10#5).toNat = Status.INVALID_OVERFLOW := by rw [hA0_sf]; rfl
      have hSameOut : SameBytes m sf.mem a.out 8 := fun j hj => by
        apply hMem_sf; intro hst; apply (hAdm.stackApart _ hst).2.2 (by rw [← addr_add_nat]; exact within_out_byte a hfit_out hj)
      have hLen : evs.length = stepBound m a := by
        dsimp only [evs]; rw [List.length_append, hPre_len]; simp only [evsTail, List.length_append, List.length_cons, List.length_nil, hOvLen]
        unfold stepBound; simp [hov1, hov2]
      have hGuar : spec.Guarantees .riscv64 stepBound (stack e) m a (project e sf evs) :=
        { result := by dsimp only [project]; exact (spec_result_overflow hov2).mpr ⟨hSt_sf, hSameOut⟩
          writes := fun p hp => Or.inl (hwrites p hp)
          reads := fun p hp => Or.inl (hreads p hp)
          unchanged := fun p _ _ hnstk => hMem_sf p hnstk
          rollback := fun _ _ hst => False.elim hst
          noFailedEffects := fun _ => rfl
          calls := by simp [project, hCalls, spec, MaxMessageSize.spec]
          stack := by dsimp only [project, spec, MaxMessageSize.spec, MaxMessageSize.stackBytes]; exact hStackUse
          steps := by dsimp only [project]; exact Nat.le_of_eq hLen
          effects := by simp [project, spec, MaxMessageSize.spec] }
      exact ⟨mf, sf, evs, hWalk, hGuar, ⟨hPc_sf, hPres_sf⟩, hevs_acc, hCalls, hLen⟩
    · -- Branch 3: No overflow (`framedNat < 2^64`)
      have hflt : framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64 := by omega
      have hbl_f : ¬((s8.reg 5#5).toNat < (s8.reg 10#5).toNat) := mt hbltu_iff.mp hov2
      have hPc9 : s9.pc = e.base + BitVec.ofNat 64 28 := by
        rw [show s9 = cpuStep s8 iBltu from rfl, cpuStep_bltu, ite_eq_right hbl_f, cpuAdvance_pc, hPc8, pc_step]
      have hT0_9 : s9.reg 5#5 = BitVec.ofNat 64 (framedNat (maxPayloadSizeAt m a.config)) := by
        rw [show s9 = cpuStep s8 iBltu from rfl, cpuStep_bltu, with_pc_reg, hT0_8]
        apply BitVec.eq_of_toNat_eq
        have h1024 : (1024#64 : Addr).toNat = 1024 := rfl
        rw [BitVec.toNat_add, h1024, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt_bn, Nat.mod_eq_of_lt (by unfold framedNat framingOverhead at hflt; omega),
          Nat.mod_eq_of_lt hflt]
        unfold framedNat framingOverhead; rfl
      -- Step 9 (0x1c): lui t1, 0x100
      obtain ⟨m10, hs9, hB10, hA10⟩ :=
        step_lui6 m9 s9 e.base hi lo hB9 hA9 hWin62 hBase4 hImgRead62 hCode9 hPc9
      let s10 := cpuStep s9 iLui6
      have hPc10 : s10.pc = e.base + BitVec.ofNat 64 32 := by
        rw [show s10 = cpuStep s9 iLui6 from rfl, cpuStep_lui6, cpuPut_pc, cpuAdvance_pc, hPc9, pc_step]
      have hSp10 : s10.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
        rw [show s10 = cpuStep s9 iLui6 from rfl, cpuStep_lui6, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hSp9]
      have hMem10 : s10.mem = s3.mem := by
        rw [show s10 = cpuStep s9 iLui6 from rfl, cpuStep_lui6, cpuPut_mem, cpuAdvance_mem]; exact hMem9
      have hT0_10 : s10.reg 5#5 = BitVec.ofNat 64 (framedNat (maxPayloadSizeAt m a.config)) := by
        rw [show s10 = cpuStep s9 iLui6 from rfl, cpuStep_lui6, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hT0_9]
      have hT1_10 : s10.reg 6#5 = 0x100000#64 := by
        rw [show s10 = cpuStep s9 iLui6 from rfl, cpuStep_lui6, cpuPut_reg_eq _ (by decide)]
      have hPres10 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
        rw [show s10 = cpuStep s9 iLui6 from rfl, cpuStep_lui6, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.1, cpuAdvance_reg, hPres9 r hr hr2]
      have hCode10 : ∀ i < 60, s10.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := hMem10 ▸ hCode3
      -- Step 10 (0x20): bgeu t0, t1, +6
      obtain ⟨m11, hs10, hB11, hA11⟩ :=
        step_bgeu m10 s10 e.base hi lo hB10 hA10 hWin62 hBase4 hImgRead62 hCode10 hPc10
      let s11 := cpuStep s10 iBgeu
      have hSp11 : s11.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
        rw [show s11 = cpuStep s10 iBgeu from rfl, cpuStep_bgeu, with_pc_reg]; exact hSp10
      have hMem11 : s11.mem = s3.mem := by
        rw [show s11 = cpuStep s10 iBgeu from rfl, cpuStep_bgeu, with_pc_mem]; exact hMem10
      have hPres11 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
        rw [show s11 = cpuStep s10 iBgeu from rfl, cpuStep_bgeu, with_pc_reg]; exact hPres10 r hr hr2
      have hbgeu_iff : (s10.reg 6#5).toNat ≤ (s10.reg 5#5).toNat ↔ 1048576 ≤ framedNat (maxPayloadSizeAt m a.config) := by
        have h1048 : (0x100000#64 : Addr).toNat = 1048576 := rfl
        rw [hT1_10, hT0_10, h1048, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hflt]
      -- Common suffix from 0x26 (`38`) after optional `c.mv t0, t1`
      have hJoin : ∀ (mJ : SailMachine) (sJ : CPU) (evsJ : List Event),
          (∀ pm ps evsT, SailDWalk e.canRead 0 mJ sJ pm ps evsT → SailDWalk e.canRead 0 e.sail e.cpu pm ps (evsPre ++ evsJ ++ evsT)) →
          evsJ.length = (if 1048576 ≤ framedNat (maxPayloadSizeAt m a.config) then 5 else 6) →
          evsJ.flatMap Event.accesses = [] →
          evsJ.filterMap (fun ev => ev.target.map e.calleeName) = [] →
          (∀ ev ∈ evsJ, ev.sp = e.cpu.reg 2#5 - 32#64 ∨ ev.sp = e.cpu.reg 2#5) →
          ScalarBoard mJ → StateAgrees e.canRead mJ sJ →
          sJ.pc = e.base + BitVec.ofNat 64 38 →
          sJ.reg 2#5 = e.cpu.reg 2#5 - 32#64 →
          sJ.mem = s3.mem →
          sJ.reg 5#5 = BitVec.ofNat 64 (sizeNat (maxPayloadSizeAt m a.config)) →
          (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sJ.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
          ∃ (mf : SailMachine) (sf : CPU) (evs : List Event),
            e.execRun e.sail e.cpu mf sf evs ∧
            spec.Guarantees .riscv64 stepBound (stack e) m a (project e sf evs) ∧
            Returned e ⟨mf, sf⟩ ∧
            evs.flatMap Event.accesses = expectedReads (e.cpu.reg 2#5) m a ∧
            calls e evs = ["lantern_compressed_len"] ∧
            evs.length = stepBound m a := by
        intro mJ sJ evsJ hwJ hJLen hJAcc hJCalls hJSp hBdJ hAgJ hPcJ hSpJ hMemJ hT0J hPresJ
        have hCodeJ : ∀ i < 60, sJ.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := hMemJ ▸ hCode3
        have hWinS0 : RAMWindow (sJ.reg 2#5) 8 := by rw [hSpJ]; simpa using hStackSubWin (off := 0) (by decide)
        have hSpanS0 : canReadSpan e.canRead (sJ.reg 2#5) 8 = true := by rw [hSpJ]; simpa using hStackSpan (off := 0) (by decide)
        have hAlignS0 : (sJ.reg 2#5).toNat % 8 = 0 := by rw [hSpJ, hSpSub32]; omega
        -- 0x26: c.ldsp a1, 0(sp)
        obtain ⟨m12, hsJ1, hB12, hA12⟩ :=
          step_ldsp0_11 mJ sJ e.base hi lo hBdJ hAgJ hWin62 hBase4 hImgRead62 hCodeJ hPcJ hWinS0 hAlignS0 hSpanS0
        let s12 := cpuStep sJ iLdsp0_11
        have hPc12 : s12.pc = e.base + BitVec.ofNat 64 40 := by
          rw [show s12 = cpuStep sJ iLdsp0_11 from rfl, cpuStep_ldsp0_11, cpuPut_pc, cpuAdvance_pc, hPcJ, pc_step]
        have hSp12 : s12.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
          rw [show s12 = cpuStep sJ iLdsp0_11 from rfl, cpuStep_ldsp0_11, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hSpJ]
        have hMem12 : s12.mem = s3.mem := by
          rw [show s12 = cpuStep sJ iLdsp0_11 from rfl, cpuStep_ldsp0_11, cpuPut_mem, cpuAdvance_mem]; exact hMemJ
        have hT0_12 : s12.reg 5#5 = BitVec.ofNat 64 (sizeNat (maxPayloadSizeAt m a.config)) := by
          rw [show s12 = cpuStep sJ iLdsp0_11 from rfl, cpuStep_ldsp0_11, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hT0J]
        have hA1_12 : s12.reg 11#5 = addr a.out := by
          rw [show s12 = cpuStep sJ iLdsp0_11 from rfl, cpuStep_ldsp0_11, cpuPut_reg_eq _ (by decide), hSpJ, hMemJ, hMem3_out_ptr]
        have hPres12 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
          rw [show s12 = cpuStep sJ iLdsp0_11 from rfl, cpuStep_ldsp0_11, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.2, cpuAdvance_reg, hPresJ r hr hr2]
        -- 0x28: sd t0, 0(a1)
        have hOutWin : RAMWindow (s12.reg 11#5) 8 := by
          rw [hA1_12]; apply ramWindow_of_canRead8 e.canRead hBoard0.2 hfit_out; intro j hj
          exact (hAdm.writePerm _ (within_out_byte a hfit_out hj)).1
        have hOutAlign : (s12.reg 11#5).toNat % 8 = 0 := by
          rw [hA1_12, addr, BitVec.toNat_ofNat]
          dsimp only [Fits] at hfit_out
          rw [Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; exact hout_al
        obtain ⟨m13, hsJ2, hB13, hA13⟩ :=
          step_sd0_5_11 m12 s12 e.base hi lo hB12 hA12 hWin62 hBase4 hImgRead62 (hMem12 ▸ hCode3) hPc12 hOutWin hOutAlign
        let s13 := cpuStep s12 iSd0_5_11
        have hPc13 : s13.pc = e.base + BitVec.ofNat 64 44 := by
          rw [show s13 = cpuStep s12 iSd0_5_11 from rfl, cpuStep_sd0_5_11, with_mem_pc, cpuAdvance_pc, hPc12, pc_step]
        have hSp13 : s13.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
          rw [show s13 = cpuStep s12 iSd0_5_11 from rfl, cpuStep_sd0_5_11, with_mem_reg, cpuAdvance_reg]; exact hSp12
        have hPres13 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
          rw [show s13 = cpuStep s12 iSd0_5_11 from rfl, cpuStep_sd0_5_11, with_mem_reg, cpuAdvance_reg]; exact hPres12 r hr hr2
        have hMem13_out_eq : ∀ p, ¬Within a.out 8 p → s13.mem p = s3.mem p := fun p hnw => by
          rw [show s13 = cpuStep s12 iSd0_5_11 from rfl, cpuStep_sd0_5_11_mem, hA1_12]
          rw [store64Mem_outside s12.mem a.out _ hfit_out p hnw, hMem12]
        have hMem13_nonstack : ∀ p, ¬Within a.out 8 p → ¬stack e p → s13.mem p = m p := fun p hnw hnst => by
          rw [hMem13_out_eq p hnw, hMem3_outside p hnst]
        have hMem13_out : u64At s13.mem a.out = sizeNat (maxPayloadSizeAt m a.config) := by
          have hsz_lt : sizeNat (maxPayloadSizeAt m a.config) < 2 ^ 64 := by
            unfold sizeNat minMessageSize; exact Nat.max_lt.mpr ⟨hflt, by decide⟩
          have hwr : u64At (store64Mem s12.mem (addr a.out) (BitVec.ofNat 64 (sizeNat (maxPayloadSizeAt m a.config)))) a.out =
              sizeNat (maxPayloadSizeAt m a.config) := by
            rw [u64At_store64Mem _ _ _ hfit_out, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
          have hm13 : s13.mem = store64Mem s12.mem (addr a.out) (BitVec.ofNat 64 (sizeNat (maxPayloadSizeAt m a.config))) := by
            rw [show s13 = cpuStep s12 iSd0_5_11 from rfl, cpuStep_sd0_5_11_mem, hA1_12, hT0_12]
          rw [hm13]; exact hwr
        have hMem13_ra : read64Mem s13.mem (e.cpu.reg 2#5 - 32#64 + 16#64) = e.cpu.reg 1#5 := by
          have hdisj : ∀ k < 8,
              s13.mem ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 k) =
                s3.mem ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 k) := fun k hk => by
            apply hMem13_out_eq
            intro hw
            have hstk : stack e ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 k) := by
              have hnat : ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 k).toNat = (e.cpu.reg 2#5).toNat - 16 + k := by
                rw [BitVec.toNat_add, bv64_sub32_add16_toNat _ hSp32, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
              unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32, hnat]; omega
            exact (hAdm.stackApart _ hstk).2.2 hw
          rw [read64Mem_congr s13.mem s3.mem _ hdisj, hMem3_ra]
        have hCode13 : ∀ i < 60, s13.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi' => by
          rw [hMem13_out_eq _ (fun hw => hAdm.dataApart _ hw (by
            unfold image Within; rw [hText, show bytes0.size = 60 from rfl]
            have hno := hWin62.noWrap
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]; omega))]
          exact hCode3 i hi'
        -- 0x2c: c.li a0, 0
        have hw44 : readValue s13.mem (e.base + BitVec.ofNat 64 44) 2 = 0x4501#16 := by
          rw [read16_linked s13 e.base hi lo 44 (by decide) hCode13]; simp [linkedByte]; decide
        obtain ⟨m14, hsJ3, hB14, hA14⟩ :=
          step_cli10 m13 s13 e.base 44 (by decide) (by decide) 0x4501#16 0#6 rfl (dec_cli10_0 m13 hB13) hw44 (by decide)
            hB13 hA13 hWin62 hBase4 hImgRead62 hPc13
        let s14 := cpuStep s13 iCli10_0
        have hPc14 : s14.pc = e.base + BitVec.ofNat 64 46 := by
          rw [show s14 = cpuStep s13 iCli10_0 from rfl, cpuStep_cli10_0, cpuPut_pc, cpuAdvance_pc, hPc13, pc_step]
        have hSp14 : s14.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
          rw [show s14 = cpuStep s13 iCli10_0 from rfl, cpuStep_cli10_0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hSp13]
        have hMem14 : s14.mem = s13.mem := by
          rw [show s14 = cpuStep s13 iCli10_0 from rfl, cpuStep_cli10_0, cpuPut_mem, cpuAdvance_mem]
        have hA0_14 : s14.reg 10#5 = 0#64 := by
          rw [show s14 = cpuStep s13 iCli10_0 from rfl, cpuStep_cli10_0, cpuPut_reg_eq _ (by decide)]; rfl
        have hPres14 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
          rw [show s14 = cpuStep s13 iCli10_0 from rfl, cpuStep_cli10_0, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.2.2.1, cpuAdvance_reg, hPres13 r hr hr2]
        -- 0x2e: c.ldsp ra, 16(sp)
        have hWinS16_14 : RAMWindow (s14.reg 2#5 + 16#64) 8 := by rw [hSp14]; exact hStackSubWin (off := 16) (by decide)
        have hSpanS16_14 : canReadSpan e.canRead (s14.reg 2#5 + 16#64) 8 = true := by rw [hSp14]; exact hStackSpan (off := 16) (by decide)
        have hAlignS16_14 : (s14.reg 2#5 + 16#64).toNat % 8 = 0 := by
          rw [hSp14, bv64_sub32_add16_toNat _ hSp32]; omega
        have hw46 : readValue s14.mem (e.base + BitVec.ofNat 64 46) 2 = 0x60c2#16 := by
          rw [hMem14, read16_linked s13 e.base hi lo 46 (by decide) hCode13]; simp [linkedByte]; decide
        obtain ⟨m15, hsJ4, hB15, hA15⟩ :=
          step_ldsp2_1 m14 s14 e.base 46 (by decide) (by decide) (hPc14 ▸ hw46) hB14 hA14 hWin62 hBase4 hImgRead62 hPc14
            hWinS16_14 hAlignS16_14 hSpanS16_14
        let s15 := cpuStep s14 iLdsp2_1
        have hPc15 : s15.pc = e.base + BitVec.ofNat 64 48 := by
          rw [show s15 = cpuStep s14 iLdsp2_1 from rfl, cpuStep_ldsp2_1, cpuPut_pc, cpuAdvance_pc, hPc14, pc_step]
        have hSp15 : s15.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
          rw [show s15 = cpuStep s14 iLdsp2_1 from rfl, cpuStep_ldsp2_1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hSp14]
        have hMem15 : s15.mem = s13.mem := by
          rw [show s15 = cpuStep s14 iLdsp2_1 from rfl, cpuStep_ldsp2_1, cpuPut_mem, cpuAdvance_mem]; exact hMem14
        have hA0_15 : s15.reg 10#5 = 0#64 := by
          rw [show s15 = cpuStep s14 iLdsp2_1 from rfl, cpuStep_ldsp2_1, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA0_14]
        have hRa_15 : s15.reg 1#5 = e.cpu.reg 1#5 := by
          rw [show s15 = cpuStep s14 iLdsp2_1 from rfl, cpuStep_ldsp2_1, cpuPut_reg_eq _ (by decide), hSp14, hMem14, hMem13_ra]
        have hPres15 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s15.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
          rw [show s15 = cpuStep s14 iLdsp2_1 from rfl, cpuStep_ldsp2_1, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.1, cpuAdvance_reg, hPres14 r hr hr2]
        -- 0x30: c.addi16sp 32
        have hw48 : readValue s15.mem (e.base + BitVec.ofNat 64 48) 2 = 0x6105#16 := by
          rw [hMem15, read16_linked s13 e.base hi lo 48 (by decide) hCode13]; simp [linkedByte]; decide
        obtain ⟨m16, hsJ5, hB16, hA16⟩ :=
          step_addi16spAdd m15 s15 e.base 48 (by decide) (by decide) (hPc15 ▸ hw48) hB15 hA15 hWin62 hBase4 hImgRead62 hPc15
        let s16 := cpuStep s15 iAddi16spAdd
        have hPc16 : s16.pc = e.base + BitVec.ofNat 64 50 := by
          rw [show s16 = cpuStep s15 iAddi16spAdd from rfl, cpuStep_addi16spAdd, cpuPut_pc, cpuAdvance_pc, hPc15, pc_step]
        have hSp16 : s16.reg 2#5 = e.cpu.reg 2#5 := by
          rw [show s16 = cpuStep s15 iAddi16spAdd from rfl, cpuStep_addi16spAdd, cpuPut_reg_eq _ (by decide), hSp15]
          have h32 : (((2#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64 : BitVec 64) = 32#64 := rfl
          rw [h32, BitVec.sub_add_cancel]
        have hMem16 : s16.mem = s13.mem := by
          rw [show s16 = cpuStep s15 iAddi16spAdd from rfl, cpuStep_addi16spAdd, cpuPut_mem, cpuAdvance_mem]; exact hMem15
        have hA0_16 : s16.reg 10#5 = 0#64 := by
          rw [show s16 = cpuStep s15 iAddi16spAdd from rfl, cpuStep_addi16spAdd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hA0_15]
        have hRa_16 : s16.reg 1#5 = e.cpu.reg 1#5 := by
          rw [show s16 = cpuStep s15 iAddi16spAdd from rfl, cpuStep_addi16spAdd, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hRa_15]
        have hPres16 : ∀ r ∈ lp64dPreservedRegs, s16.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
          by_cases hr2 : r = 2
          · subst hr2; exact hSp16
          · have hne2 : BitVec.ofNat 5 r ≠ 2#5 := by
              intro h; have := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat] at this
              have hlt : r < 32 := by
                simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rw [Nat.mod_eq_of_lt hlt] at this; exact hr2 this
            rw [show s16 = cpuStep s15 iAddi16spAdd from rfl, cpuStep_addi16spAdd, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 hne2, cpuAdvance_reg, hPres15 r hr hr2]
        -- 0x32: c.jr ra
        have hw50 : readValue s16.mem (e.base + BitVec.ofNat 64 50) 2 = 0x8082#16 := by
          rw [hMem16, read16_linked s13 e.base hi lo 50 (by decide) hCode13]; simp [linkedByte]; decide
        obtain ⟨mf, hsf, _, hAf⟩ :=
          step_jrRa m16 s16 e.base 50 (by decide) (by decide) (hPc16 ▸ hw50) hB16 hA16 hWin62 hBase4 hImgRead62 hPc16 (hRa_16 ▸ hRaEven)
        let sf := cpuStep s16 iJrRa
        let evsTail : List Event :=
          [mkEvent sJ iLdsp0_11, mkEvent s12 iSd0_5_11, mkEvent s13 iCli10_0,
           mkEvent s14 iLdsp2_1, mkEvent s15 iAddi16spAdd, mkEvent s16 iJrRa]
        let evs : List Event := evsPre ++ evsJ ++ evsTail
        have hWalk : e.execRun e.sail e.cpu mf sf evs := by
          rw [hExecEq]; exact hwJ mf sf evsTail
            (.step rfl rfl hsJ1 rfl hA12
            (.step rfl rfl hsJ2 rfl hA13
            (.step rfl rfl hsJ3 rfl hA14
            (.step rfl rfl hsJ4 rfl hA15
            (.step rfl rfl hsJ5 rfl hA16
            (.done rfl hsf rfl hAf))))))
        have hOrF : ¬(2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) ∨ 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config)) := by
          omega
        have hevs_acc : evs.flatMap Event.accesses = expectedReads (e.cpu.reg 2#5) m a := by
          simp only [evs, evsTail, expectedReads, hOrF, ↓reduceIte, List.flatMap_append, hPre_acc, hJAcc,
            List.flatMap_cons, List.flatMap_nil, mkEvent, dataAccessesAt, hSpJ, hA1_12, hSp14,
            List.cons_append, List.nil_append, List.append_nil]
        have hreads : ∀ p ∈ (project e sf evs).reads, spec.readable m a p := by
          intro p hp
          change p ∈ dataBytes e false evs at hp
          unfold dataBytes at hp; rw [hevs_acc] at hp
          simp only [expectedReads, hOrF, ↓reduceIte, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with ⟨⟨da, ⟨hda, hwr⟩, hpa⟩, hfilt⟩
          dsimp only [spec, MaxMessageSize.spec, MaxMessageSize.readable]
          rcases hda with rfl | rfl | rfl | rfl | rfl | rfl
          · cases hwr
          · cases hwr
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
            rcases hpa with ⟨j, hj, rfl⟩
            exact within_payload_byte a hfit_cfg hj
          · exfalso
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
            rcases hpa with ⟨j, hj, rfl⟩
            have hstk : stack e ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j) := by
              have hnat : ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 32 + j := by
                rw [BitVec.toNat_add, hSpSub32, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
              unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32, hnat]; omega
            simp [hstk] at hfilt
          · cases hwr
          · exfalso
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
            rcases hpa with ⟨j, hj, rfl⟩
            have hstk : stack e ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j) := by
              have hnat : ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
                rw [BitVec.toNat_add, bv64_sub32_add16_toNat _ hSp32, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
              unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32, hnat]; omega
            simp [hstk] at hfilt
        have hwrites : ∀ p ∈ (project e sf evs).writes, spec.writable m a p := by
          intro p hp
          change p ∈ dataBytes e true evs at hp
          unfold dataBytes at hp; rw [hevs_acc] at hp
          simp only [expectedReads, hOrF, ↓reduceIte, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with ⟨⟨da, ⟨hda, hwr⟩, hpa⟩, hfilt⟩
          dsimp only [spec, MaxMessageSize.spec, MaxMessageSize.writable]
          rcases hda with rfl | rfl | rfl | rfl | rfl | rfl
          · exfalso
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
            rcases hpa with ⟨j, hj, rfl⟩
            have hstk : stack e ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j) := by
              have hnat : ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
                rw [BitVec.toNat_add, bv64_sub32_add16_toNat _ hSp32, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
              unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32, hnat]; omega
            simp [hstk] at hfilt
          · exfalso
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
            rcases hpa with ⟨j, hj, rfl⟩
            have hstk : stack e ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j) := by
              have hnat : ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 32 + j := by
                rw [BitVec.toNat_add, hSpSub32, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
              unfold stack; rw [show (2 : Reg) = 2#5 from rfl, hBound32, hnat]; omega
            simp [hstk] at hfilt
          · cases hwr
          · cases hwr
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
            rcases hpa with ⟨j, hj, rfl⟩
            exact within_out_byte a hfit_out hj
          · cases hwr
        have hCalls : calls e evs = ["lantern_compressed_len"] := by
          have hpc' : evsPre.filterMap (fun ev => ev.target.map e.calleeName) = ["lantern_compressed_len"] := hPre_calls
          unfold calls; dsimp only [evs]; rw [List.filterMap_append, List.filterMap_append, hpc', hJCalls]
          have hT : evsTail.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
            simp [evsTail, mkEvent, targetAt]
          rw [hT, List.append_nil, List.append_nil]
        have hStackUse : stackUse e evs ≤ 32 := by
          apply hStackUse_helper; intro ev hev
          rw [List.mem_append, List.mem_append] at hev
          rcases hev with (hp | hj) | ht
          · exact hPre_sp_or ev hp
          · exact hJSp ev hj
          · simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
            · left; simp [mkEvent, hSpJ]
            · left; simp [mkEvent, hSp12]
            · left; simp [mkEvent, hSp13]
            · left; simp [mkEvent, hSp14]
            · left; simp [mkEvent, hSp15]
            · right; simp [mkEvent, hSp16]
        have hMem_sf : ∀ p, ¬Within a.out 8 p → ¬stack e p → sf.mem p = m p := fun p hnw hnst => by
          rw [show sf = cpuStep s16 iJrRa from rfl, cpuStep_jrRa, with_pc_mem, hMem16]; exact hMem13_nonstack p hnw hnst
        have hOut_sf : u64At sf.mem a.out = sizeNat (maxPayloadSizeAt m a.config) := by
          rw [show sf = cpuStep s16 iJrRa from rfl, cpuStep_jrRa, with_pc_mem, hMem16]; exact hMem13_out
        have hSt_sf : (sf.reg 10#5).toNat = Status.OK := by rw [show sf = cpuStep s16 iJrRa from rfl, cpuStep_jrRa, with_pc_reg, hA0_16]; rfl
        have hLen : evs.length = stepBound m a := by
          dsimp only [evs]; rw [List.length_append, List.length_append, hPre_len, hJLen]
          simp only [evsTail, List.length_cons, List.length_nil]
          have hnb : ¬ 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) := by omega
          have hnf : ¬ 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) := by omega
          unfold stepBound; rw [ite_eq_right hnb, ite_eq_right hnf]
          by_cases h1 : 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 <;> by_cases h2 : 1048576 ≤ framedNat (maxPayloadSizeAt m a.config) <;> simp only [h1, h2, ↓reduceIte] <;> omega
        have hSz_lt : sizeNat (maxPayloadSizeAt m a.config) < 2 ^ 64 := by
          unfold sizeNat minMessageSize; exact Nat.max_lt.mpr ⟨hflt, by decide⟩
        have hGuar : spec.Guarantees .riscv64 stepBound (stack e) m a (project e sf evs) :=
          { result := by
              dsimp only [project]
              exact (spec_result_no_overflow hflt).mpr ⟨hSt_sf, by unfold HoldsU64; exact ⟨hSz_lt, hOut_sf⟩⟩
            writes := fun p hp => Or.inl (hwrites p hp)
            reads := fun p hp => Or.inl (hreads p hp)
            unchanged := fun p hnw _ hnstk => hMem_sf p hnw hnstk
            rollback := fun hnz => absurd hSt_sf hnz
            noFailedEffects := fun hnz => absurd hSt_sf hnz
            calls := by simp [project, hCalls, spec, MaxMessageSize.spec]
            stack := by dsimp only [project, spec, MaxMessageSize.spec, MaxMessageSize.stackBytes]; exact hStackUse
            steps := by dsimp only [project]; exact Nat.le_of_eq hLen
            effects := by simp [project, spec, MaxMessageSize.spec] }
        exact ⟨mf, sf, evs, hWalk, hGuar, ⟨by rw [show sf = cpuStep s16 iJrRa from rfl, cpuStep_jrRa, with_pc_pc, hRa_16]; exact mask1_eq_of_even _ hRaEven,
          fun r hr => by rw [show sf = cpuStep s16 iJrRa from rfl, cpuStep_jrRa, with_pc_reg]; exact hPres16 r hr⟩, hevs_acc, hCalls, hLen⟩
      by_cases hge : 1048576 ≤ framedNat (maxPayloadSizeAt m a.config)
      · -- Branch 3a: bgeu taken -> 0x26 (`38`)
        have hbge_t : (s10.reg 6#5).toNat ≤ (s10.reg 5#5).toNat := hbgeu_iff.mpr hge
        have hPc11 : s11.pc = e.base + BitVec.ofNat 64 38 := by
          rw [show s11 = cpuStep s10 iBgeu from rfl, cpuStep_bgeu, ite_eq_left hbge_t, hPc10, pc_step]
        have hT0_11 : s11.reg 5#5 = BitVec.ofNat 64 (sizeNat (maxPayloadSizeAt m a.config)) := by
          rw [show s11 = cpuStep s10 iBgeu from rfl, cpuStep_bgeu, with_pc_reg, hT0_10]
          unfold sizeNat minMessageSize; rw [Nat.max_eq_left hge]
        let evsJ : List Event := [mkEvent fs iCbnez, mkEvent s7 iAddi5_10, mkEvent s8 iBltu, mkEvent s9 iLui6, mkEvent s10 iBgeu]
        exact hJoin m11 s11 evsJ
          (fun pm ps evsT hT => by
            simpa [List.append_assoc] using hwLift pm ps (evsJ ++ evsT)
              (.step rfl rfl hs6 rfl hA7
              (.step rfl rfl hs7 rfl hA8
              (.step rfl rfl hs8 rfl hA9
              (.step rfl rfl hs9 rfl hA10
              (.step rfl rfl hs10 rfl hA11 hT))))))
          (by simp [evsJ, hge])
          (by simp [evsJ, mkEvent, dataAccessesAt])
          (by simp [evsJ, mkEvent, targetAt])
          (fun ev hev => by
            simp only [evsJ, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl
            · left; simp [mkEvent, hSp_f]
            · left; simp [mkEvent, hSp7]
            · left; simp [mkEvent, hSp8]
            · left; simp [mkEvent, hSp9]
            · left; simp [mkEvent, hSp10])
          hB11 hA11 hPc11 hSp11 hMem11 hT0_11 hPres11
      · -- Branch 3b: bgeu not taken -> 0x24 (`36`), c.mv t0, t1 -> 0x26 (`38`)
        have hbge_f : ¬((s10.reg 6#5).toNat ≤ (s10.reg 5#5).toNat) := mt hbgeu_iff.mp hge
        have hPc11 : s11.pc = e.base + BitVec.ofNat 64 36 := by
          rw [show s11 = cpuStep s10 iBgeu from rfl, cpuStep_bgeu, ite_eq_right hbge_f, cpuAdvance_pc, hPc10, pc_step]
        have hT1_11 : s11.reg 6#5 = 0x100000#64 := by
          rw [show s11 = cpuStep s10 iBgeu from rfl, cpuStep_bgeu, with_pc_reg]; exact hT1_10
        have hCode11 : ∀ i < 60, s11.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := hMem11 ▸ hCode3
        obtain ⟨m11b, hs11, hB11b, hA11b⟩ :=
          step_cmv5_6 m11 s11 e.base hi lo hB11 hA11 hWin62 hBase4 hImgRead62 hCode11 hPc11
        let s11b := cpuStep s11 iCmv5_6
        have hPc11b : s11b.pc = e.base + BitVec.ofNat 64 38 := by
          rw [show s11b = cpuStep s11 iCmv5_6 from rfl, cpuStep_cmv5_6, cpuPut_pc, cpuAdvance_pc, hPc11, pc_step]
        have hSp11b : s11b.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
          rw [show s11b = cpuStep s11 iCmv5_6 from rfl, cpuStep_cmv5_6, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hSp11]
        have hMem11b : s11b.mem = s3.mem := by
          rw [show s11b = cpuStep s11 iCmv5_6 from rfl, cpuStep_cmv5_6, cpuPut_mem, cpuAdvance_mem]; exact hMem11
        have hT0_11b : s11b.reg 5#5 = BitVec.ofNat 64 (sizeNat (maxPayloadSizeAt m a.config)) := by
          rw [show s11b = cpuStep s11 iCmv5_6 from rfl, cpuStep_cmv5_6, cpuPut_reg_eq _ (by decide), hT1_11]
          unfold sizeNat minMessageSize
          rw [Nat.max_eq_right (by omega : framedNat (maxPayloadSizeAt m a.config) ≤ 1048576)]
        have hPres11b : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11b.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
          rw [show s11b = cpuStep s11 iCmv5_6 from rfl, cpuStep_cmv5_6, cpuPut_reg_ne _ (lp64d_preserved_ne hr).1 (lp64d_preserved_ne hr).2.2.1, cpuAdvance_reg, hPres11 r hr hr2]
        let evsJ : List Event := [mkEvent fs iCbnez, mkEvent s7 iAddi5_10, mkEvent s8 iBltu, mkEvent s9 iLui6, mkEvent s10 iBgeu, mkEvent s11 iCmv5_6]
        exact hJoin m11b s11b evsJ
          (fun pm ps evsT hT => by
            simpa [List.append_assoc] using hwLift pm ps (evsJ ++ evsT)
              (.step rfl rfl hs6 rfl hA7
              (.step rfl rfl hs7 rfl hA8
              (.step rfl rfl hs8 rfl hA9
              (.step rfl rfl hs9 rfl hA10
              (.step rfl rfl hs10 rfl hA11
              (.step rfl rfl hs11 rfl hA11b hT)))))))
          (by simp [evsJ, hge])
          (by simp [evsJ, mkEvent, dataAccessesAt])
          (by simp [evsJ, mkEvent, targetAt])
          (fun ev hev => by
            simp only [evsJ, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
            · left; simp [mkEvent, hSp_f]
            · left; simp [mkEvent, hSp7]
            · left; simp [mkEvent, hSp8]
            · left; simp [mkEvent, hSp9]
            · left; simp [mkEvent, hSp10]
            · left; simp [mkEvent, hSp11])
          hB11b hA11b hPc11b hSp11b hMem11b hT0_11b hPres11b

/-! ## Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt ⟨hFix, hAdm⟩
  obtain ⟨mf, sf, evs, hWalk, hGuar, hRet, _⟩ := eval_fn e m a hEnt hFix hAdm
  refine ⟨⟨⟨mf, sf⟩, project e sf evs, evs, hWalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hWalk', hProj'⟩
  have hExecEq : e.execRun = SailDWalk e.canRead 0 := hFix.2.2.2.2.2.1
  rw [hExecEq] at hWalk hWalk'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hWalk hWalk'
  rw [hProj']
  exact ⟨hGuar, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt₁ hEnt₂ ⟨hFix₁, hAdm₁⟩ ⟨hFix₂, hAdm₂⟩ hPub hNonSec hex₁ hex₂
  obtain ⟨mf₁, sf₁, evs₁, hW₁, _, _, hAcc₁, hCalls₁, hLen₁⟩ := eval_fn e₁ m₁ a hEnt₁ hFix₁ hAdm₁
  obtain ⟨mf₂, sf₂, evs₂, hW₂, _, _, hAcc₂, hCalls₂, hLen₂⟩ := eval_fn e₂ m₂ a hEnt₂ hFix₂ hAdm₂
  rcases hex₁ with ⟨evs₁', hW₁', rfl⟩
  rcases hex₂ with ⟨evs₂', hW₂', rfl⟩
  have hExec₁ := hFix₁.2.2.2.2.2.1
  have hExec₂ := hFix₂.2.2.2.2.2.1
  rw [hExec₁] at hW₁ hW₁'
  rw [hExec₂] at hW₂ hW₂'
  obtain ⟨_, rfl, rfl⟩ := SailDWalk.unique hW₁ hW₁'
  obtain ⟨_, rfl, rfl⟩ := SailDWalk.unique hW₂ hW₂'
  have hMaxPay : maxPayloadSizeAt m₁ a.config = maxPayloadSizeAt m₂ a.config := by
    have hbyte : ∀ j < 8, m₁ (addr (a.config + maxPayloadSizeOffset + j)) = m₂ (addr (a.config + maxPayloadSizeOffset + j)) := fun j hj => by
      apply hNonSec
      · change Within a.config configSize (addr (a.config + maxPayloadSizeOffset + j))
        unfold Within configSize maxPayloadSizeOffset
        have hfit := hEnt₁.2.2.1; dsimp only [Fits, configSize] at hfit
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + 336 + j < 2 ^ 64)]
        omega
      · simp [spec, MaxMessageSize.spec]
    have hreadLE_congr : ∀ (b k : Nat), (∀ j < k, m₁ (addr (b + j)) = m₂ (addr (b + j))) →
        Lantern.Reference.readLE m₁ b k = Lantern.Reference.readLE m₂ b k := by
      intro b k; induction k generalizing b with
      | zero => intro _; rfl
      | succ k' ih =>
        intro hk
        unfold Lantern.Reference.readLE Lantern.Reference.byteAt
        have h0 := hk 0 (Nat.zero_lt_succ k')
        rw [Nat.add_zero] at h0
        rw [h0, ih (b + 1) (fun j hj => by rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hk (j + 1) (Nat.succ_lt_succ hj))]
    exact hreadLE_congr (a.config + maxPayloadSizeOffset) 8 hbyte
  have hSp : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hPub.2.2.2.2.2.2.1
  have hImg : ∀ p, image e₁ p ↔ image e₂ p := fun p => by
    unfold image; rw [hPub.1, hPub.2.1]
  have hData : ∀ wr : Bool, dataBytes e₁ wr evs₁ = dataBytes e₂ wr evs₂ := fun wr => by
    have hfilt_stk0 : ∀ {e : Env} (hb : e.bound = 32) (h32 : 32 ≤ (e.cpu.reg 2#5).toNat)
        (hsub : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32),
        ((DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 32#64, 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p))) = [] := by
      intro e hb h32 hsub; rw [List.filter_eq_nil_iff]; intro p hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hstk : Contract.stack e ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j) := by
        have hnat : ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 32 + j := by
          rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
        unfold Contract.stack; rw [show (2 : Reg) = 2#5 from rfl, hb, hnat]; omega
      simp [hstk]
    have hfilt_stk0_r : ∀ {e : Env} (hb : e.bound = 32) (h32 : 32 ≤ (e.cpu.reg 2#5).toNat)
        (hsub : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32),
        ((DataAccess.addresses ⟨false, e.cpu.reg 2#5 - 32#64, 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p))) = [] := by
      intro e hb h32 hsub; rw [List.filter_eq_nil_iff]; intro p hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hstk : Contract.stack e ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j) := by
        have hnat : ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 32 + j := by
          rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
        unfold Contract.stack; rw [show (2 : Reg) = 2#5 from rfl, hb, hnat]; omega
      simp [hstk]
    have hfilt_stk16 : ∀ {e : Env} (hb : e.bound = 32) (h32 : 32 ≤ (e.cpu.reg 2#5).toNat),
        ((DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 32#64 + 16#64, 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p))) = [] := by
      intro e hb h32; rw [List.filter_eq_nil_iff]; intro p hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hstk : Contract.stack e ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j) := by
        have hnat : ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
          rw [BitVec.toNat_add, bv64_sub32_add16_toNat _ h32, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
        unfold Contract.stack; rw [show (2 : Reg) = 2#5 from rfl, hb, hnat]; omega
      simp [hstk]
    have hfilt_stk16_r : ∀ {e : Env} (hb : e.bound = 32) (h32 : 32 ≤ (e.cpu.reg 2#5).toNat),
        ((DataAccess.addresses ⟨false, e.cpu.reg 2#5 - 32#64 + 16#64, 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p))) = [] := by
      intro e hb h32; rw [List.filter_eq_nil_iff]; intro p hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hstk : Contract.stack e ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j) := by
        have hnat : ((e.cpu.reg 2#5 - 32#64 + 16#64) + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
          rw [BitVec.toNat_add, bv64_sub32_add16_toNat _ h32, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5).isLt; omega)]
        unfold Contract.stack; rw [show (2 : Reg) = 2#5 from rfl, hb, hnat]; omega
      simp [hstk]
    have hsimp_data : ∀ (e : Env) (m : Lantern.Reference.Memory)
        (hEnt : spec.entry m a)
        (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
        (evs : List Event) (hAcc : evs.flatMap Event.accesses = expectedReads (e.cpu.reg 2#5) m a),
        dataBytes e wr evs =
          if wr then
            (if 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) ∨ 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config)
             then [] else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter fun p => !decide (image e p))
          else (DataAccess.addresses ⟨false, addr a.config + 336#64, 8⟩).filter fun p => !decide (image e p) := by
      intro e m' hEnt' hAdm' evs' hAcc'
      have hb : e.bound = 32 := hAdm'.stackBound
      have h32 : 32 ≤ (e.cpu.reg 2#5).toNat := by
        have hsram := hAdm'.stackRAM
        rw [show spec.stackBound .riscv64 m' a = 32 from rfl, show (2 : Reg) = 2#5 from rfl] at hsram; omega
      have hsub : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32 := by
        have hle : (32#64 : Addr) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
        rw [BitVec.toNat_sub_of_le hle, show (32#64 : Addr).toNat = 32 from rfl]
      unfold dataBytes; rw [hAcc']
      by_cases hor : 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m' a.config) ∨ 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m' a.config) <;> cases wr <;>
        dsimp only [expectedReads] <;>
        simp only [hor, ↓reduceIte, beq_iff_eq, Bool.true_eq_false, Bool.false_eq_true,
          List.filter_cons, List.filter_nil, List.flatMap_cons, List.flatMap_nil,
          List.filter_append, List.append_nil]
      · rw [hfilt_stk16_r hb h32, List.append_nil]
        apply List.filter_congr; intro p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hnst : ¬Contract.stack e (addr a.config + 336#64 + BitVec.ofNat 64 j) := fun hst =>
          (hAdm'.stackApart _ hst).2.1 (within_payload_byte a hEnt'.2.2.1 hj)
        simp [hnst]
      · rw [hfilt_stk16 hb h32, hfilt_stk0 hb h32 hsub, List.append_nil]
      · rw [hfilt_stk0_r hb h32 hsub, hfilt_stk16_r hb h32, List.nil_append, List.append_nil]
        apply List.filter_congr; intro p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hnst : ¬Contract.stack e (addr a.config + 336#64 + BitVec.ofNat 64 j) := fun hst =>
          (hAdm'.stackApart _ hst).2.1 (within_payload_byte a hEnt'.2.2.1 hj)
        simp [hnst]
      · rw [hfilt_stk16 hb h32, hfilt_stk0 hb h32 hsub, List.nil_append]
        apply List.filter_congr; intro p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hnst : ¬Contract.stack e (addr a.out + BitVec.ofNat 64 j) := fun hst =>
          (hAdm'.stackApart _ hst).2.2 (within_out_byte a hEnt'.2.2.2.1 hj)
        simp [hnst]
    rw [hsimp_data e₁ m₁ hEnt₁ hAdm₁ evs₁ hAcc₁, hsimp_data e₂ m₂ hEnt₂ hAdm₂ evs₂ hAcc₂, hMaxPay]
    cases wr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply List.filter_congr; intro p _; exact congrArg (fun b => !b) (decide_eq_decide.mpr (hImg p))
    · simp only [↓reduceIte]
      by_cases hor : 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m₂ a.config) ∨ 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m₂ a.config) <;>
        simp only [hor, ↓reduceIte]
      apply List.filter_congr; intro p _; exact congrArg (fun b => !b) (decide_eq_decide.mpr (hImg p))
  refine ⟨hData false, hData true, ?_, rfl, ?_⟩
  · simp [project, hCalls₁, hCalls₂]
  · simp only [project]; rw [hLen₁, hLen₂]; unfold stepBound; rw [hMaxPay]

/-! ## Non-Vacuity Witness -/

private def wBase  : Addr := 0x80001000#64
private def wCBase : Addr := 0x80002000#64
private def wHi    : BitVec 20 := 1#20
private def wLo    : BitVec 12 := 0xff6#12
private def wSp    : Addr := 0x80010000#64
private def wRa    : Addr := 0x80004000#64

private def wArgs : Args where
  config := 0x80020000
  out    := 0x80030000

private def wCallerBytes : List (BitVec 8) :=
  (List.range 60).map (linkedByte wHi wLo)

private def wCalleeBytes : List (BitVec 8) :=
  (List.range 26).map cLinkedByte

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 60 then
    wCallerBytes[p.toNat - 0x80001000]!
  else if 0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 26 then
    wCalleeBytes[p.toNat - 0x80002000]!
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
  | b :: bs => fillBytes (acc.insert base b) (base + 1) bs

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : base ≤ k ∧ k < base + bs.length) :
    (fillBytes acc base bs).get? k = some bs[k - base]! := by
  induction bs generalizing acc base with
  | nil => simp at hk; omega
  | cons b bs ih =>
      by_cases heq : k = base
      · subst heq
        have hmiss : ∀ (a : Std.ExtHashMap Nat (BitVec 8)) (b0 : Nat) (l : List (BitVec 8)),
            k < b0 → (fillBytes a b0 l).get? k = a.get? k := by
          intro a b0 l; induction l generalizing a b0 with
          | nil => intro _; rfl
          | cons _ l ihl =>
              intro hb0; unfold fillBytes; rw [ihl _ _ (by omega)]
              simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, show b0 ≠ k by omega]
        unfold fillBytes; rw [hmiss _ (k + 1) bs (by omega)]
        simp [Std.ExtHashMap.get?_eq_getElem?]
      · unfold fillBytes; rw [ih _ (base + 1) ⟨by omega, by simp at hk; omega⟩]
        have hidx : k - base = (k - (base + 1)) + 1 := by omega
        rw [hidx]; rfl

private theorem fillBytes_get?_hit_sub (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (h1 : base ≤ k) (h2 : k < base + bs.length) :
    (fillBytes acc base bs).get? k = some bs[k - base]! :=
  fillBytes_get?_hit acc base bs k ⟨h1, h2⟩

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing acc base with
  | nil => rfl
  | cons b bs ih =>
      unfold fillBytes; rw [ih _ (base + 1) (by simp at hk; omega)]
      have hne : base ≠ k := by simp at hk; omega
      simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, hne]

private def wSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  let m0 := fillZeros ∅ 0x80001000 62
  let m1 := fillZeros m0 0x80002000 28
  let m2 := fillZeros m1 0x8000ffe0 32
  let m3 := fillZeros m2 0x80020000 1928
  let m4 := fillZeros m3 0x80030000 8
  fillBytes (fillBytes m4 0x80001000 wCallerBytes) 0x80002000 wCalleeBytes

private def wCPU : CPU where
  pc := wBase
  regs := fun r =>
    if r = 1#5 then wRa
    else if r = 2#5 then wSp
    else if r = 10#5 then addr wArgs.config
    else if r = 11#5 then addr wArgs.out
    else 0#64
  mem := wRefMem

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wSailMem

private def wCanRead (p : Addr) (w : Nat) : Bool :=
  w == 1 &&
  (Within wBase.toNat 62 p ||
   Within wCBase.toNat 28 p ||
   Within (wSp.toNat - 32) 32 p ||
   Within wArgs.config configSize p ||
   Within wArgs.out 8 p)

private def wCanWrite (p : Addr) (w : Nat) : Bool :=
  w == 1 && (Within (wSp.toNat - 32) 32 p || Within wArgs.out 8 p)

private def wEnv : Env where
  sail := wSail
  cpu := wCPU
  base := wBase
  textBytes := bytes0.size
  entryOffset := 0
  bound := 32
  calleeName := fun p => if p == wCBase then "lantern_compressed_len" else ""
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
  have hn_caller : wCallerBytes.length = 60 := by simp [wCallerBytes]
  have hn_callee : wCalleeBytes.length = 26 := by simp [wCalleeBytes]
  change wSailMem.get? p.toNat = some (wRefMem p)
  dsimp only [wSailMem, wRefMem]
  unfold Within wArgs configSize at hp
  dsimp only at hp
  rw [hwBase, hwCBase, hwSp] at hp
  rcases hp with (((hp | hp) | hp) | hp) | hp
  · by_cases hlt : p.toNat < 0x80001000 + 60
    · rw [fillBytes_get?_miss _ 0x80002000 wCalleeBytes p.toNat (Or.inl (by omega))]
      rw [fillBytes_get?_hit_sub _ 0x80001000 wCallerBytes p.toNat hp.1 (by omega)]
      have hc : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 60 := ⟨hp.1, hlt⟩
      rw [ite_eq_left hc, getElem!_pos _ _ (by omega)]
    · rw [fillBytes_get?_miss _ 0x80002000 wCalleeBytes p.toNat (Or.inl (by omega))]
      rw [fillBytes_get?_miss _ 0x80001000 wCallerBytes p.toNat (Or.inr (by omega))]
      rw [fillZeros_get?_miss _ 0x80030000 8 p.toNat (Or.inl (by omega))]
      rw [fillZeros_get?_miss _ 0x80020000 1928 p.toNat (Or.inl (by omega))]
      rw [fillZeros_get?_miss _ 0x8000ffe0 32 p.toNat (Or.inl (by omega))]
      rw [fillZeros_get?_miss _ 0x80002000 28 p.toNat (Or.inl (by omega))]
      rw [fillZeros_get?_hit _ 0x80001000 62 p.toNat ⟨hp.1, hp.2⟩]
      have hnot1 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 60) := by omega
      have hnot2 : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 26) := by omega
      simp [hnot1, hnot2]
  · by_cases hlt : p.toNat < 0x80002000 + 26
    · rw [fillBytes_get?_hit_sub _ 0x80002000 wCalleeBytes p.toNat hp.1 (by omega)]
      have hnot1 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 60) := by omega
      have hc : 0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 26 := ⟨hp.1, hlt⟩
      rw [ite_eq_right hnot1, ite_eq_left hc, getElem!_pos _ _ (by omega)]
    · rw [fillBytes_get?_miss _ 0x80002000 wCalleeBytes p.toNat (Or.inr (by omega))]
      rw [fillBytes_get?_miss _ 0x80001000 wCallerBytes p.toNat (Or.inr (by omega))]
      rw [fillZeros_get?_miss _ 0x80030000 8 p.toNat (Or.inl (by omega))]
      rw [fillZeros_get?_miss _ 0x80020000 1928 p.toNat (Or.inl (by omega))]
      rw [fillZeros_get?_miss _ 0x8000ffe0 32 p.toNat (Or.inl (by omega))]
      rw [fillZeros_get?_hit _ 0x80002000 28 p.toNat ⟨hp.1, hp.2⟩]
      have hnot1 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 60) := by omega
      have hnot2 : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 26) := by omega
      simp [hnot1, hnot2]
  · rw [fillBytes_get?_miss _ 0x80002000 wCalleeBytes p.toNat (Or.inr (by omega))]
    rw [fillBytes_get?_miss _ 0x80001000 wCallerBytes p.toNat (Or.inr (by omega))]
    rw [fillZeros_get?_miss _ 0x80030000 8 p.toNat (Or.inl (by omega))]
    rw [fillZeros_get?_miss _ 0x80020000 1928 p.toNat (Or.inl (by omega))]
    rw [fillZeros_get?_hit _ 0x8000ffe0 32 p.toNat ⟨hp.1, hp.2⟩]
    have hnot1 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 60) := by omega
    have hnot2 : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 26) := by omega
    simp [hnot1, hnot2]
  · rw [fillBytes_get?_miss _ 0x80002000 wCalleeBytes p.toNat (Or.inr (by omega))]
    rw [fillBytes_get?_miss _ 0x80001000 wCallerBytes p.toNat (Or.inr (by omega))]
    rw [fillZeros_get?_miss _ 0x80030000 8 p.toNat (Or.inl (by omega))]
    rw [fillZeros_get?_hit _ 0x80020000 1928 p.toNat ⟨hp.1, hp.2⟩]
    have hnot1 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 60) := by omega
    have hnot2 : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 26) := by omega
    simp [hnot1, hnot2]
  · rw [fillBytes_get?_miss _ 0x80002000 wCalleeBytes p.toNat (Or.inr (by omega))]
    rw [fillBytes_get?_miss _ 0x80001000 wCallerBytes p.toNat (Or.inr (by omega))]
    rw [fillZeros_get?_hit _ 0x80030000 8 p.toNat ⟨hp.1, hp.2⟩]
    have hnot1 : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 60) := by omega
    have hnot2 : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 26) := by omega
    simp [hnot1, hnot2]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hEntW : spec.entry wRefMem wArgs := by
    refine ⟨by decide, by decide, by unfold Fits configSize wArgs; decide, by unfold Fits wArgs; decide, Or.inl (by unfold wArgs configSize; decide)⟩
  have hBoardW : wEnv.board := by
    refine ⟨wSail_board, fun q hq => ?_⟩
    simp only [wCanRead, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq
    rcases hq with ⟨_, hq⟩
    have h1 : wBase.toNat = 0x80001000 := rfl
    have h2 : wCBase.toNat = 0x80002000 := rfl
    have h3 : wSp.toNat = 0x80010000 := rfl
    unfold Within wArgs configSize at hq; dsimp only at hq
    rw [h1, h2, h3] at hq
    rcases hq with (((hq | hq) | hq) | hq) | hq <;> exact ⟨by have := q.isLt; omega, by omega⟩
  have hViewW : wEnv.view := ⟨wSail_regs, wSail_ram⟩
  have hImgReadW : wEnv.imageRead := by
    intro p hp; unfold Within at hp
    simp only [wCanRead, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨trivial, Or.inl (Or.inl (Or.inl (Or.inl ⟨hp.1, by have : bytes0.size = 60 := rfl; omega⟩)))⟩
  have hPlacedW : wEnv.placed := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hi' : i < 60 := by simpa [show bytes0.size = 60 from rfl] using hi
    have hnat : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := rfl
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    change wRefMem (wBase + BitVec.ofNat 64 i) = linkedByte wHi wLo i
    unfold wRefMem; rw [hnat]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 60 := by omega
    rw [ite_eq_left hc, show 0x80001000 + i - 0x80001000 = i from by omega]
    simp [wCallerBytes, hi']
  have hFixW : fixEnv wEnv := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, wCBase, wHi, wLo, rfl, by decide, by decide, rfl,
      by decide, by decide, ⟨by decide, by decide⟩, by decide, fun i hi => ?_, fun p hp => ?_⟩
    · simp only [wEnv, image]
    · have hnat : (wCBase + BitVec.ofNat 64 i).toNat = 0x80002000 + i := by
        have hb : wCBase.toNat = 0x80002000 := rfl
        rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      change wRefMem (wCBase + BitVec.ofNat 64 i) = cLinkedByte i
      unfold wRefMem; rw [hnat]
      have hnot1 : ¬(0x80001000 ≤ 0x80002000 + i ∧ 0x80002000 + i < 0x80001000 + 60) := by omega
      have hc : 0x80002000 ≤ 0x80002000 + i ∧ 0x80002000 + i < 0x80002000 + 26 := by omega
      rw [ite_eq_right hnot1, ite_eq_left hc, show 0x80002000 + i - 0x80002000 = i from by omega]
      simp [wCalleeBytes, hi]
    · unfold Within at hp
      have hcb : wCBase.toNat = 0x80002000 := rfl
      rw [hcb] at hp
      refine ⟨?_, ?_, ?_⟩
      · simp only [wEnv, wCanRead, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨trivial, Or.inl (Or.inl (Or.inl (Or.inr ⟨hp.1, hp.2⟩)))⟩
      · simp only [Contract.stack, wEnv, wCPU, wSp]
        change ¬(0x80010000 - 32 ≤ p.toNat ∧ p.toNat < 0x80010000); omega
      · simp only [Contract.image, Within, wEnv, wBase, show bytes0.size = 60 from rfl]
        change ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 60); omega
  refine ⟨wEnv, wRefMem, wArgs, hEntW, hFixW,
    { board := hBoardW
      view := hViewW
      placed := hPlacedW
      imageRead := hImgReadW
      memory := fun _ => rfl
      pc := rfl
      argCount := by simp [argsList, MaxMessageSize.argsList]
      argRegs := fun i hi => by
        simp only [argsList, MaxMessageSize.argsList, List.length_cons, List.length_nil] at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
      argFit := fun x hx => by
        simp only [argsList, MaxMessageSize.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hstk => by
        simp only [Contract.stack, wEnv, wCPU, wSp] at hstk
        change (0x80010000 - 32 ≤ p.toNat ∧ p.toNat < 0x80010000) at hstk
        refine ⟨fun him => ?_, fun hr => ?_, fun hw => ?_⟩
        · simp only [Contract.image, Within, wEnv, wBase, show bytes0.size = 60 from rfl,
            show (0x80001000#64 : Addr).toNat = 0x80001000 from rfl] at him; omega
        · simp only [spec, MaxMessageSize.spec, MaxMessageSize.readable, Within, wArgs, configSize] at hr; omega
        · simp only [spec, MaxMessageSize.spec, MaxMessageSize.writable, Within, wArgs] at hw; omega
      dataApart := fun p hr him => by
        simp only [spec, MaxMessageSize.spec, MaxMessageSize.writable, Within, wArgs] at hr
        simp only [Contract.image, Within, wEnv, wBase, show bytes0.size = 60 from rfl,
          show (0x80001000#64 : Addr).toNat = 0x80001000 from rfl] at him; omega
      stackPerm := fun p hstk => by
        simp only [Contract.stack, wEnv, wCPU, wSp] at hstk
        change (0x80010000 - 32 ≤ p.toNat ∧ p.toNat < 0x80010000) at hstk
        refine ⟨?_, ?_⟩
        · simp only [wEnv, wCanRead, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          exact ⟨trivial, Or.inl (Or.inl (Or.inr ⟨hstk.1, hstk.2⟩))⟩
        · simp only [wEnv, wCanWrite, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          exact ⟨trivial, Or.inl ⟨hstk.1, hstk.2⟩⟩
      readPerm := fun p hr => by
        simp only [spec, MaxMessageSize.spec, MaxMessageSize.readable, Within, wArgs, configSize] at hr
        simp only [wEnv, wCanRead, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨trivial, Or.inl (Or.inr hr)⟩
      writePerm := fun p hw => by
        simp only [spec, MaxMessageSize.spec, MaxMessageSize.writable, Within, wArgs] at hw
        refine ⟨?_, ?_⟩
        · simp only [wEnv, wCanRead, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          exact ⟨trivial, Or.inr hw⟩
        · simp only [wEnv, wCanWrite, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          exact ⟨trivial, Or.inr hw⟩ }⟩

end Lantern.Proofs.RISCV64.lantern_max_message_size

namespace Lantern.RISCV64.lantern_max_message_size

open Lantern.Reference.MaxMessageSize
open Lantern.Proofs.RISCV64.lantern_max_message_size

abbrev stepBound := Lantern.Proofs.RISCV64.lantern_max_message_size.stepBound
abbrev machine := Lantern.Proofs.RISCV64.lantern_max_message_size.machine

theorem equal : Lantern.Reference.MaxMessageSize.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_max_message_size.equal

theorem publicTrace : Lantern.Reference.MaxMessageSize.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_max_message_size.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.MaxMessageSize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_max_message_size.nonVacuity

end Lantern.RISCV64.lantern_max_message_size
