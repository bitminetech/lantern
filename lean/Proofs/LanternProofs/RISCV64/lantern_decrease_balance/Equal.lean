import LanternReference.DecreaseBalance
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_decrease_balanceImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_saturating_sub.Equal

/-!
Formal verification of `lantern_decrease_balance` on RISC-V (`RV64GC`, LP64D) against
`Lantern.Reference.DecreaseBalance.spec` and the built-code images
`Lantern.Models.RISCV64.lantern_decrease_balance.{bytes0, relocations0}` (`mainnet`, 60 bytes)
and `{bytes1, relocations1}` (`minimal`, 56 bytes), executing on `Lantern.Models.RISCV64.stepScalar`
and composing with `Lantern.RISCV64.lantern_saturating_sub.equal`.
-/

noncomputable section

namespace Lantern.RISCV64.lantern_decrease_balance

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_decrease_balance
open Lantern.Reference
open Lantern.Reference.DecreaseBalance
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.DecreaseBalance.spec

def argsList (a : Args) : List Nat := DecreaseBalance.argsList a

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 29

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetTextBytes : Preset → Nat
  | .mainnet => 60
  | .minimal => 56

def presetRelocs : Preset → List Relocation
  | .mainnet => relocations0
  | .minimal => relocations1

def relocOff : Preset → Nat
  | .mainnet => 0x2e
  | .minimal => 0x2a

def tailOff : Preset → Nat
  | .mainnet => 34
  | .minimal => 30

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| 0x97#32

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| 0x80e7#32

def linkedByte (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) (i : Nat) : BitVec 8 :=
  let off := relocOff p
  if i = off then (auipcWord hi20).extractLsb' 0 8
  else if i = off + 1 then (auipcWord hi20).extractLsb' 8 8
  else if i = off + 2 then (auipcWord hi20).extractLsb' 16 8
  else if i = off + 3 then (auipcWord hi20).extractLsb' 24 8
  else if i = off + 4 then (jalrWord lo12).extractLsb' 0 8
  else if i = off + 5 then (jalrWord lo12).extractLsb' 8 8
  else if i = off + 6 then (jalrWord lo12).extractLsb' 16 8
  else if i = off + 7 then (jalrWord lo12).extractLsb' 24 8
  else BitVec.ofNat 8 ((presetBytes p)[i]!.toNat)

def rawHalf (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) (off : Nat) : BitVec 16 :=
  linkedByte p hi20 lo12 (off + 1) +++ linkedByte p hi20 lo12 off

def rawWord (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) (off : Nat) : BitVec 32 :=
  ((linkedByte p hi20 lo12 (off + 3) +++ linkedByte p hi20 lo12 (off + 2)) +++
    linkedByte p hi20 lo12 (off + 1)) +++ linkedByte p hi20 lo12 off

def calleeByte (i : Nat) : BitVec 8 :=
  Lantern.RISCV64.lantern_saturating_sub.linkedByte i

def calleeHalf (off : Nat) : BitVec 16 :=
  calleeByte (off + 1) +++ calleeByte off

def calleeWord (off : Nat) : BitVec 32 :=
  ((calleeByte (off + 3) +++ calleeByte (off + 2)) +++ calleeByte (off + 1)) +++ calleeByte off

/-! ## Instructions, `dataAccessesAt`, `cpuStep`, and `SailDWalk` -/

private abbrev iCaddi16spNeg : instruction := .Make_instruction_C (.C_ADDI (0x30#6, .Regidx 2#5))
private abbrev iCsdspRa      : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5))
private abbrev iCldIdx       : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3))
private abbrev imLui80       : instruction := .Make_instruction_U (.UTYPE (0x00080#20, .Regidx 17#5, .LUI))
private abbrev inClui1       : instruction := .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5))
private abbrev iAddi140      : instruction := .Make_instruction_I (.ITYPE (0x140#12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iAddi138      : instruction := .Make_instruction_I (.ITYPE (0x138#12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev iCaddA7       : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev iLdCnt        : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 15#5, false, 8))
private abbrev iLdOff        : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 14#5, false, 8))
private abbrev it0           : instruction := .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 10#5))
private abbrev it1           : instruction := .Make_instruction_C (.C_SLLI (3#6, .Regidx 13#5))
private abbrev it2           : instruction := .Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 14#5, .Regidx 10#5, .ADD))
private abbrev it3           : instruction := .Make_instruction_C (.C_MV (.Regidx 11#5, .Regidx 12#5))
private abbrev it4           : instruction := .Make_instruction_C (.C_MV (.Regidx 12#5, .Regidx 10#5))
private abbrev it5 (hi20 : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC))
private abbrev it6 (lo12 : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5))
private abbrev it7           : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5))
private abbrev it8           : instruction := .Make_instruction_C (.C_ADDI (0x10#6, .Regidx 2#5))
private abbrev it9           : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private abbrev cInst0        : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 5#3))
private abbrev cInst1        : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3))
private abbrev cInst2        : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 15#5))
private abbrev cInst3        : instruction := .Make_instruction_B (.BTYPE (8#13, .Regidx 13#5, .Regidx 14#5, .BGEU))
private abbrev cInst4        : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 13#5, .Regidx 15#5, .SUB))
private abbrev cInst5        : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 7#3))
private abbrev cInst6        : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev cInst7        : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

def isCall : instruction → Bool
  | .Make_instruction_J (.JALR (_, _, .Regidx 1#5)) => true
  | _ => false

def isRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5)) => [⟨true, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5)) => [⟨false, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3)) => [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 5#3)) => [⟨false, s.reg 10#5, 8⟩]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) => [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 7#3)) => [⟨true, s.reg 12#5, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 15#5, false, 8)) => [⟨false, s.reg 17#5, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 14#5, false, 8)) => [⟨false, s.reg 17#5, 8⟩]
  | _ => []

def targetAt (s : CPU) : instruction → Option Addr
  | .Make_instruction_J (.JALR (imm, .Regidx 1#5, .Regidx 1#5)) =>
      some (Sail.BitVec.update (s.reg 1#5 + imm.signExtend 64) 0 0#1)
  | _ => none

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI (nzimm, .Regidx 2#5)) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + nzimm.signExtend 64)
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5) (s.reg 1#5) }
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5)) =>
      cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5))
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5))
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 4#3, .Cregidx 7#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 15#5) }
  | .Make_instruction_U (.UTYPE (0x00080#20, .Regidx 17#5, .LUI)) =>
      cpuPut (cpuAdvance s 4) 17#5 0x80000#64
  | .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x1000#64
  | .Make_instruction_I (.ITYPE (0x140#12, .Regidx 17#5, .Regidx 17#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + 0x140#64)
  | .Make_instruction_I (.ITYPE (0x138#12, .Regidx 17#5, .Regidx 17#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + 0x138#64)
  | .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5)
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 15#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 15#5 (read64Mem s.mem (s.reg 17#5))
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 14#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 17#5))
  | .Make_instruction_C (.C_ADD (.Regidx 14#5, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + s.reg 10#5)
  | .Make_instruction_C (.C_SLLI (3#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 <<< 3)
  | .Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 14#5, .Regidx 10#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 10#5 (s.reg 14#5 + s.reg 13#5)
  | .Make_instruction_C (.C_MV (.Regidx 11#5, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 12#5)
  | .Make_instruction_C (.C_MV (.Regidx 12#5, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 10#5)
  | .Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)) =>
      { cpuPut s 1#5 (cpuAdvance s 4).pc with
        pc := Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1 }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 15#5)) =>
      cpuPut (cpuAdvance s 2) 15#5 0#64
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_B (.BTYPE (8#13, .Regidx 13#5, .Regidx 14#5, .BGEU)) =>
      { s with pc := if s.reg 14#5 ≥ s.reg 13#5 then s.pc + 8#64 else s.pc + 4#64 }
  | .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 13#5, .Regidx 15#5, .SUB)) =>
      cpuPut (cpuAdvance s 4) 15#5 (s.reg 13#5 - s.reg 14#5)
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { cpuAdvance s 2 with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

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
      simp [isRet] at hRet₁; split at hRet₁ <;> cases hRet₁ <;> simp [isCall] at hCall₂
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
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isRet] at hRet₁; split at hRet₁ <;> cases hRet₁ <;> simp [isCall] at hCall₂
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isRet] at hRet₂; split at hRet₂ <;> cases hRet₂ <;> simp [isCall] at hCall₁
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isRet] at hRet₂; split at hRet₂ <;> cases hRet₂ <;> simp [isCall] at hCall₁
    | call _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩
    | step hNot₂ _ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hCall₁] at hNot₂; cases hNot₂
  | step hNot₁ hRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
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
      rw [hNot₁] at hCall₂; cases hCall₂
    | step _ _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textBytes = presetTextBytes p ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ q, image e q → e.canRead q 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  ∃ calleeBase : Addr, ∃ hi20 : BitVec 20, ∃ lo12 : BitVec 12,
    presetRelocs p = [⟨relocOff p, "lantern_saturating_sub", "R_RISCV_CALL_PLT"⟩] ∧
    e.calleeName calleeBase = "lantern_saturating_sub" ∧
    (e.base + BitVec.ofNat 64 (relocOff p) + (hi20.signExtend 64 <<< 12)) + lo12.signExtend 64 = calleeBase ∧
    e.placed = (RAMWindow e.base (presetTextBytes p) ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < presetTextBytes p, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte p hi20 lo12 i) ∧
    RAMWindow calleeBase 20 ∧ calleeBase.toNat % 4 = 0 ∧
    (∀ j < 20, e.canRead (calleeBase + BitVec.ofNat 64 j) 1 = true) ∧
    (∀ q, Within calleeBase.toNat 20 q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
    (∀ i < 20, e.cpu.mem (calleeBase + BitVec.ofNat 64 i) = calleeByte i)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ## Word Arithmetic, Bridges & Decoders -/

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
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 8)]
    omega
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
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 256)]
    omega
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

private theorem jalr_ne_19_0 (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 19 0 == 0x00033#20) = false := by
  rw [jalr_extract_lt20 lo12 19 0 (by omega) (by omega)]; rfl

private theorem jalr_rs1 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 19 15 = 1#5 := by
  rw [jalr_extract_lt20 lo12 19 15 (by omega) (by omega)]; rfl

private theorem jalr_funct3 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 14 12 = 0#3 := by
  rw [jalr_extract_lt20 lo12 14 12 (by omega) (by omega)]; rfl

private theorem jalr_rd (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 11 7 = 1#5 := by
  rw [jalr_extract_lt20 lo12 11 7 (by omega) (by omega)]; rfl

private theorem jalr_op (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 6 0 = 0x67#7 := by
  rw [jalr_extract_lt20 lo12 6 0 (by omega) (by omega)]; rfl

private theorem getLsbD_bvAppend {n m : Nat} (x : BitVec n) (y : BitVec m) (k : Nat) :
    (x.append y).getLsbD k = if k < m then y.getLsbD k else x.getLsbD (k - m) := by
  simpa using BitVec.getLsbD_append (x := x) (y := y) (i := k)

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

private theorem cpu_with_pc_reg (s : CPU) (p : Addr) (r : Reg) :
    ({ s with pc := p } : CPU).reg r = s.reg r := by simp [CPU.reg]
private theorem cpu_with_pc_mem (s : CPU) (p : Addr) :
    ({ s with pc := p } : CPU).mem = s.mem := rfl
private theorem cpu_with_mem_reg (s : CPU) (m' : Lantern.Reference.Memory) (r : Reg) :
    ({ s with mem := m' } : CPU).reg r = s.reg r := by simp [CPU.reg]
private theorem cpuAdvance_mem (s : CPU) (n : Nat) : (cpuAdvance s n).mem = s.mem := rfl
private theorem cpuAdvance_reg (s : CPU) (n : Nat) (r : Reg) : (cpuAdvance s n).reg r = s.reg r := by
  simp [CPU.reg, cpuAdvance]

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  have hlt : a + j < 2 ^ 64 := by unfold Fits at hfit; omega
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_of_le_add {a n b k : Nat} (_hle : a ≤ b) (_hadd : b + k ≤ a + n)
    (hfit : Fits a n) {j : Nat} (hj : j < k) :
    Within a n (addr b + BitVec.ofNat 64 j) := by
  have hlt : b + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat b j hlt]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem balancesOffset_fits (p : Preset) :
    balancesOffset p + 16 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem balancesOffset_mod8 (p : Preset) :
    balancesOffset p % 8 = 0 := by
  cases p <;> decide

private theorem target_apart_fixed {m : Lantern.Reference.Memory} {a : Args} (hent : spec.entry m a)
    {p : Lantern.Reference.Address} (hw : Within (targetBalanceAddr m a) 8 p) :
    ¬Within a.state (beaconStateMinBytes a.preset) p := by
  rcases hent with ⟨_, _, _, hle, _, _, _, hidx, _⟩
  unfold Within targetBalanceAddr balanceAddr at *
  omega

private theorem target_apart_other_balance {m : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m a) {i : Nat} (hne : i ≠ u64At m a.index)
    {p : Lantern.Reference.Address} (hw : Within (balanceAddr m a i) 8 p) :
    ¬Within (targetBalanceAddr m a) 8 p := by
  rcases hent with ⟨_, _, _, _, _, _, _, hidx, _⟩
  unfold Within targetBalanceAddr balanceAddr at *
  omega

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
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a + 7 < 2 ^ 64)]
  have h72 := h7.2
  rw [ha7] at h72
  exact ⟨h0.1, by omega⟩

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
  | succ k ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨?_, ih fun j hj => ?_⟩
    · simpa [BitVec.add_zero] using h 0 (by omega)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h (1 + j) (by omega)

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (b : Nat)
    (h : ∀ j < 8, m₁ (addr b + BitVec.ofNat 64 j) = m₂ (addr b + BitVec.ofNat 64 j)) :
    u64At m₁ b = u64At m₂ b := by
  have h' : ∀ j < 8, m₁ (addr (b + j)) = m₂ (addr (b + j)) := by
    intro j hj
    simpa [addr, Lantern.Reference.addr, BitVec.ofNat_add] using h j hj
  have hle : ∀ n ≤ 8, ∀ off, (∀ j < n, m₁ (addr (b + off + j)) = m₂ (addr (b + off + j))) →
      readLE m₁ (b + off) n = readLE m₂ (b + off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hsub' := hsub (j + 1) (by omega)
        rwa [show b + (off + 1) + j = b + off + (j + 1) from by omega])
      simp only [readLE, byteAt, h0]
      rw [show b + off + 1 = b + (off + 1) from by omega, hrest]
  exact hle 8 (Nat.le_refl 8) 0 (by simpa using h')

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  funext p
  simp only [pubFilter]
  have hr2 : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    simp [Contract.stack, hpub.2.2.2.1, hr2]
  have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by
    simp [Contract.image, hpub.1, hpub.2.1]
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]

private theorem dataBytes_eq_filter (e : Env) (w : Bool) (evs : List Event) :
    dataBytes e w evs =
      (((evs.flatMap Event.accesses).filter fun a => a.write == w).flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := rfl

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 ∧
    BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧
    BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
  rcases (by simpa [lp64dPreservedRegs] using hr :
    r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨
    r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem store64Mem_outside_addr (m : Lantern.Reference.Memory) (base : Addr) (v : BitVec 64)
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

private theorem store64Mem_byte_addr (m : Lantern.Reference.Memory) (base : Addr) (v : BitVec 64)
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

private theorem u64At_store64Mem_local (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    u64At (store64Mem m (addr a) v) a = v.toNat :=
  SailData.Mem.u64At_store64Mem m a v hfit

/-! ### `SailData` <-> `Callee` (`Lantern.RISCV64.lantern_saturating_sub`) Bridges -/

private theorem scalarBoard_to_callee {m : SailMachine} (b : ScalarBoard m) :
    _root_.Lantern.RISCV64.lantern_saturating_sub.ScalarBoard m :=
  ⟨b.misa, b.privilege, b.status, b.security, b.pmpConfig, b.pmpAddresses, b.htif, b.pma⟩

private theorem scalarBoard_from_callee {m : SailMachine} (b : _root_.Lantern.RISCV64.lantern_saturating_sub.ScalarBoard m) :
    ScalarBoard m :=
  ⟨b.misa, b.privilege, b.status, b.security, b.pmpConfig, b.pmpAddresses, b.htif, b.pma⟩

private theorem gpr_eq_callee (r : Reg) :
    (Helpers.gpr r).val = (_root_.Lantern.RISCV64.lantern_saturating_sub.gpr r).val := by
  refine Helpers.forall_reg (P := fun r => (Helpers.gpr r).val = (_root_.Lantern.RISCV64.lantern_saturating_sub.gpr r).val) ?_ r
  intro n hn
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | _ + 32 => omega

private theorem readGpr_eq_callee (m : SailMachine) (r : Reg) :
    Helpers.readGpr m r = _root_.Lantern.RISCV64.lantern_saturating_sub.readGpr m r := by
  refine Helpers.forall_reg (P := fun r => Helpers.readGpr m r = _root_.Lantern.RISCV64.lantern_saturating_sub.readGpr m r) ?_ r
  intro n hn
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | _ + 32 => omega

private theorem stateAgrees_to_callee {cr crC : Addr → Nat → Bool}
    (hcr : ∀ p, crC p 1 = true → cr p 1 = true)
    {m : SailMachine} {s : CPU} (ha : StateAgrees cr m s) :
    _root_.Lantern.RISCV64.lantern_saturating_sub.StateAgrees m s crC :=
  ⟨⟨ha.regs.pc, fun r => (readGpr_eq_callee m r).symm.trans (ha.regs.gprs r)⟩,
   fun p hp => ha.ram p (hcr p hp)⟩

private theorem stateAgrees_from_callee {cr crC : Addr → Nat → Bool}
    (hcr : ∀ p, crC p 1 = true ↔ cr p 1 = true)
    {m : SailMachine} {s : CPU} (ha : _root_.Lantern.RISCV64.lantern_saturating_sub.StateAgrees m s crC) :
    StateAgrees cr m s :=
  ⟨⟨ha.regs.pc, fun r => (readGpr_eq_callee m r).trans (ha.regs.gprs r)⟩,
   fun p hp => ha.ram p ((hcr p).mpr hp)⟩

private theorem callee_accessOf_eq_of_reg {s1 s2 : CPU} (hreg : ∀ r, s1.reg r = s2.reg r) (ast : instruction) :
    _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf s1 ast = _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf s2 ast := by
  cases ast with
  | Make_instruction_C c =>
    cases c with
    | C_LD x => rcases x with ⟨imm, crs1, crd⟩; simp [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, hreg]
    | C_SD x => rcases x with ⟨imm, crs1, crs2⟩; simp [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, hreg]
    | _ => simp [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf]
  | _ => simp [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf]

private theorem callee_exec_unique {base ra : Addr} {cr cw : Addr → Nat → Bool}
    {m : SailMachine} {s1 s2 : CPU} {m1 m2 : SailMachine} {f1 f2 : CPU} {evs1 evs2 : List Event}
    (h1 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailExec base ra cr cw m s1 m1 f1 evs1)
    (h2 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailExec base ra cr cw m s2 m2 f2 evs2)
    (hpc : s1.pc = s2.pc) (hreg : ∀ r, s1.reg r = s2.reg r) (hmem : s1.mem = s2.mem) :
    m1 = m2 ∧ f1.pc = f2.pc ∧ (∀ r, f1.reg r = f2.reg r) ∧ f1.mem = f2.mem ∧ evs1 = evs2 := by
  induction h1 generalizing s2 m2 f2 evs2 with
  | done hpc1 =>
    cases h2 with
    | done _ => exact ⟨rfl, hpc, hreg, hmem, rfl⟩
    | step hne _ _ => rw [← hpc] at hne; exact absurd hpc1 hne
  | @step m s1 ma sa m1 f1 ev1 evs1 hne1 hs1 _ ih =>
    cases h2 with
    | done hpc2 => rw [← hpc] at hpc2; exact absurd hpc2 hne1
    | @step _ s2 mb sb _ _ ev2 evs2 _ hs2 hrest2 =>
      rcases hs1 with ⟨_, _, _, ast1, hstep1, _, vw1', hev1, hperm1, hmem1⟩
      rcases hs2 with ⟨_, _, _, ast2, hstep2, _, vw2', hev2, hperm2, hmem2⟩
      have hast : ast1 = ast2 ∧ ma = mb := by
        rw [hstep1] at hstep2
        injection hstep2 with hopt hm
        exact ⟨Option.some.inj hopt, hm⟩
      rcases hast with ⟨hast_eq, rfl⟩
      have hev_eq : ev1 = ev2 := by
        rw [hev1, hev2, hpc, hreg 2, hast_eq, callee_accessOf_eq_of_reg hreg ast2]
      have hpc_eq : sa.pc = sb.pc := by
        have h1' := vw1'.regs.pc; have h2' := vw2'.regs.pc
        rw [h1'] at h2'; exact Option.some.inj h2'
      have hreg_eq : ∀ r, sa.reg r = sb.reg r := fun r => by
        have h1' := vw1'.regs.gprs r; have h2' := vw2'.regs.gprs r
        rw [h1'] at h2'; exact Option.some.inj h2'
      have hmem_eq : sa.mem = sb.mem := by
        funext p
        by_cases hcr : cr p 1 = true
        · have h1' := vw1'.ram p hcr; have h2' := vw2'.ram p hcr
          rw [h1'] at h2'; exact Option.some.inj h2'
        · have hn1 : ∀ a ∈ _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf s1 ast1, a.write = true → ∀ i < a.bytes, p ≠ a.address + BitVec.ofNat 64 i := by
            intro a ha hw i hi heq; subst heq
            have hrw := hperm1 a ha; simp [hw] at hrw; exact hcr (hrw i hi).1
          have hn2 : ∀ a ∈ _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf s2 ast2, a.write = true → ∀ i < a.bytes, p ≠ a.address + BitVec.ofNat 64 i := by
            intro a ha hw i hi heq; subst heq
            have hrw := hperm2 a ha; simp [hw] at hrw; exact hcr (hrw i hi).1
          rw [hmem1 p hn1, hmem2 p hn2, hmem]
      rcases ih hrest2 hpc_eq hreg_eq hmem_eq with ⟨hm, hfp, hfr, hfm, hevs⟩
      exact ⟨hm, hfp, hfr, hfm, by rw [hev_eq, hevs]⟩

/-! ### Instruction Decoders -/

private theorem dec_iCaddi16spNeg (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x1141#16).run s = .ok iCaddi16spNeg s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

private theorem dec_iCsdspRa (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0xe006#16).run s = .ok iCsdspRa s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

private theorem dec_iCldIdx (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x6194#16).run s = .ok iCldIdx s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_imLui80 (s : SailMachine) (b : BareMachine s) :
    (ext_decode 0x000808b7#32).run s = .ok imLui80 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_inClui1 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x6885#16).run s = .ok inClui1 s := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok s b, Sail.BitVec.extractLsb, BitVec.extractLsb, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iAddi140 (s : SailMachine) (b : BareMachine s) :
    (ext_decode 0x14088893#32).run s = .ok iAddi140 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iAddi138 (s : SailMachine) (b : BareMachine s) :
    (ext_decode 0x13888893#32).run s = .ok iAddi138 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_iCaddA7 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x98aa#16).run s = .ok iCaddA7 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok s b,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iLdCnt (s : SailMachine) (b : BareMachine s) :
    (ext_decode 0x0008b783#32).run s = .ok iLdCnt s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_iLdOff (s : SailMachine) (b : BareMachine s) :
    (ext_decode 0x0008b703#32).run s = .ok iLdOff s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_it0 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x972a#16).run s = .ok it0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok s b,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_it1 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x068e#16).run s = .ok it1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it2 (s : SailMachine) (b : BareMachine s) :
    (ext_decode 0x00d70533#32).run s = .ok it2 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_it3 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x85b2#16).run s = .ok it3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok s b,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_it4 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x862a#16).run s = .ok it4 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok s b,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it5 (s : SailMachine) (b : BareMachine s) (hi20 : BitVec 20) :
    (ext_decode (auipcWord hi20)).run s = .ok (it5 hi20) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b, run_encdec_reg_ok,
    show ∀ st, (encdec_uop_backwards 23#7).run st = .ok .AUIPC st from fun _ => rfl,
    auipc_ne_24595, auipc_ne_ntl, auipc_ne_32, auipc_ne_11_0,
    auipc_reg1, auipc_op, auipc_extract_31_12,
    Bool.and_false, ite_false, ite_true]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it6 (s : SailMachine) (b : BareMachine s) (lo12 : BitVec 12) :
    (ext_decode (jalrWord lo12)).run s = .ok (it6 lo12) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b, run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_19_0, jalr_ne_pause, jalr_ne_lpad,
    jalr_rs1, jalr_funct3, jalr_rd, jalr_op, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]

private theorem dec_it7 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x6082#16).run s = .ok it7 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

private theorem dec_it8 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x0141#16).run s = .ok it8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

private theorem dec_it9 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x8082#16).run s = .ok it9 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

-- Callee instruction decoders (`lantern_saturating_sub`)
private theorem dec_c0 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x6114#16).run s = .ok cInst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

private theorem dec_c1 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x6198#16).run s = .ok cInst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

private theorem dec_c2 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x4781#16).run s = .ok cInst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok s b, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_c3 (s : SailMachine) (b : BareMachine s) :
    (ext_decode 0x00d77463#32).run s = .ok cInst3 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_c4 (s : SailMachine) (b : BareMachine s) :
    (ext_decode 0x40e687b3#32).run s = .ok cInst4 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_c5 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0xe21c#16).run s = .ok cInst5 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

private theorem dec_c6 (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x4501#16).run s = .ok cInst6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok s b, Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ## Generic `CodePlaced` & Opaque Per-Instruction Step Lemmas -/

private def CodePlaced (len : Nat) (byteAt : Nat → BitVec 8) (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base len ∧ base.toNat % 4 = 0 ∧
  ∀ i < len, mem (base + BitVec.ofNat 64 i) = byteAt i

private theorem code_readValue_2 {len : Nat} {byteAt : Nat → BitVec 8} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced len byteAt base mem) {off : Nat} (hoff : off + 2 ≤ len) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = byteAt (off + 1) +++ byteAt off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]; rfl

private theorem code_readValue_4 {len : Nat} {byteAt : Nat → BitVec 8} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced len byteAt base mem) {off : Nat} (hoff : off + 4 ≤ len) :
    readValue mem (base + BitVec.ofNat 64 off) 4 =
      ((byteAt (off + 3) +++ byteAt (off + 2)) +++ byteAt (off + 1)) +++ byteAt off := by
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
  rw [ha1, ha2, ha3, h0, h1, h2, h3]; rfl

private theorem code_canReadSpan {canRead : Addr → Nat → Bool} {len : Nat}
    {base : Addr} {off d : Nat}
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hwin : RAMWindow base len) (hle : off + d ≤ len) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) d = true := by
  apply canReadSpan_of
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply him
  have hno := hwin.noWrap
  have hsum : base.toNat + (off + j) < 2 ^ 64 := by omega
  have h64 : off + j < 2 ^ 64 := by omega
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_mod2_zero {base : Addr} {off len : Nat}
    (hb4 : base.toNat % 4 = 0) (hoff : off % 2 = 0)
    (hwin : RAMWindow base len) (hlt : off < len) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_align4_false {base : Addr} {off len : Nat}
    (hb4 : base.toNat % 4 = 0) (hoff : off % 4 = 2)
    (hwin : RAMWindow base len) (hlt : off < len) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = false := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
  rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, hnat]
  have hm : (base.toNat + off) % 4 ≠ 0 := by omega
  exact decide_eq_false (by omega)

private theorem word32_bytes_roundtrip (w : BitVec 32) :
    (((w.extractLsb' 24 8 +++ w.extractLsb' 16 8) +++ w.extractLsb' 8 8) +++ w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have h : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) := by omega
  rcases h with h | h | h | h
  · simp [show k < 8 by omega]
  · simp [show ¬(k < 8) by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show k - 8 - 8 < 8 by omega, show 16 + (k - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show ¬(k - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 < 8 by omega,
      show 24 + (k - 8 - 8 - 8) = k by omega]

private theorem lo16_of_bytes32 {b3 b2 b1 b0 : BitVec 8} {w : BitVec 32}
    (h : ((b3 +++ b2) +++ b1) +++ b0 = w) : b1 +++ b0 = w.extractLsb' 0 16 := by
  subst h
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show k < 16 by omega]
  by_cases h8 : k < 8
  · simp [h8]
  · simp [h8, show k - 8 < 8 by omega]

private theorem byte0_of_bytes32 {b3 b2 b1 b0 : BitVec 8} {w : BitVec 32}
    (h : ((b3 +++ b2) +++ b1) +++ b0 = w) : b0 = w.extractLsb' 0 8 := by
  subst h
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show k < 8 by omega]
  split
  · simp
  · omega

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src baseReg : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg baseReg + imm.signExtend 64) 8)
    (aligned : (s.reg baseReg + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx baseReg, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg baseReg + imm.signExtend 64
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
    execute_STORE8_RAM next s src baseReg imm boardNext regsNext ramNext win aligned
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
  have hregsNT : RegistersAgree (setNextPC next target) s := hregsNext.next target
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
      dsimp only [written, next, setPC, setNextPC, writeGpr]; split <;> rfl
    exact agree.ram.of_mem_eq hmem

private theorem step_c_addi16sp {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half)
    (hrvc : isRVC half = true) (nzimm : BitVec 6)
    (hse12 : (nzimm.signExtend 12 : BitVec 12).signExtend 64 = nzimm.signExtend 64)
    (inst : instruction) (hinst : inst = .Make_instruction_C (.C_ADDI (nzimm, .Regidx 2#5)))
    (hdec : (ext_decode_compressed half).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → offPC + 4 ≤ len) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + nzimm.signExtend 64)) := by
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoff2
  have hwin4' : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4 hal)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4 hal)
  let exp : instruction := .Make_instruction_I (.ITYPE (nzimm.signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by
    subst hinst; dsimp only [executeSupported, executeScalar, exp]; rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 2#5 (s.reg 2#5 + nzimm.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (nzimm.signExtend 12) 2#5 2#5 .ADDI
    simpa [exp, hse12] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp 2#5 (s.reg 2#5 + nzimm.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    half hread2 hrvc inst hdec hret, hb', hag'⟩

private theorem step_c_sdsp {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half)
    (hrvc : isRVC half = true)
    (hdec : (ext_decode_compressed half).run m = .ok iCsdspRa m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → offPC + 4 ≤ len)
    (hwinSp : RAMWindow (s.reg 2#5) 8) (halSp : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iCsdspRa) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCsdspRa) := by
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoff2
  have hwin4' : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4 hal)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4 hal)
  have hexpand : (executeSupported iCsdspRa).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 1#5, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, iCsdspRa]
    rw [show (zero_extend (0#6 +++ 0#3 : BitVec 9) : BitVec 12) = 0#12 from by decide]
    rfl
  have hwin' : RAMWindow (s.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hwinSp
  have hal' : (s.reg 2#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using halSp
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_store_8_expanded m s hagree hboard 2 iCsdspRa 1#5 2#5 0#12 hwin' hal' hexpand
  have ha0 : s.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 2#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hag'' : StateAgrees canRead m' (cpuStep s iCsdspRa) := by
    refine ⟨⟨hag'.regs.pc, hag'.regs.gprs⟩, ?_⟩
    intro p hp
    rw [hag'.ram p hp]
    dsimp only [cpuStep, store64Mem]
    rw [ha0]
    rfl
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    half hread2 hrvc iCsdspRa hdec hret, hb', hag''⟩

private theorem step_c_ldsp {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half)
    (hrvc : isRVC half = true)
    (hdec : (ext_decode_compressed half).run m = .ok it7 m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → offPC + 4 ≤ len)
    (hwinSp : RAMWindow (s.reg 2#5) 8) (halSp : (s.reg 2#5).toNat % 8 = 0)
    (hspanSp : canReadSpan canRead (s.reg 2#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some it7) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it7) := by
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoff2
  have hwin4' : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4 hal)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4 hal)
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 2#5, .Regidx 1#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported it7).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, it7, exp]
    rw [show (zero_extend (0#6 +++ 0#3 : BitVec 9) : BitVec 12) = 0#12 from by decide]
    rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 1#5 (read64Mem s.mem (s.reg 2#5))) := by
    have hadd : s.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 2#5 := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    rw [← hadd]
    exact execute_LOAD8_RAM next s 2#5 1#5 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (by rwa [hadd]) (by rwa [hadd]) (by rwa [hadd])
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 it7 exp 1#5 (read64Mem s.mem (s.reg 2#5)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    half hread2 hrvc it7 hdec hret, hb', hag'⟩

private theorem step_c_ld {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half)
    (hrvc : isRVC half = true)
    (srcC dstC : cregidx) (srcReg dstReg : Reg)
    (hsrc_eq : creg2reg_idx srcC = .Regidx srcReg)
    (hdst_eq : creg2reg_idx dstC = .Regidx dstReg)
    (targetNat : Nat) (inst : instruction)
    (hinst : inst = .Make_instruction_C (.C_LD (0#5, srcC, dstC)))
    (hdec : (ext_decode_compressed half).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → offPC + 4 ≤ len)
    (hs_src : s.reg srcReg = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8)
    (hspan_t : canReadSpan canRead (addr targetNat) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) dstReg (read64Mem s.mem (s.reg srcReg))) := by
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoff2
  have hwin4' : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4 hal)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4 hal)
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx srcReg, .Regidx dstReg, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by
    subst hinst
    simp only [executeSupported, executeScalar, hsrc_eq, hdst_eq, exp]
    have hz : (zero_extend (0#5 +++ 0#3 : BitVec 8) : BitVec 12) = 0#12 := by decide
    rw [hz]; rfl
  have hadd : s.reg srcReg + (0#12 : BitVec 12).signExtend 64 = s.reg srcReg := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hea : s.reg srcReg + (0#12 : BitVec 12).signExtend 64 = addr targetNat := by rw [hadd, hs_src]
  have hal_a : (s.reg srcReg + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next dstReg (read64Mem s.mem (s.reg srcReg))) := by
    rw [← hadd]
    exact execute_LOAD8_RAM next s srcReg dstReg 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (by rw [hea]; exact hwin_t) hal_a (by rw [hea]; exact hspan_t)
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp dstReg (read64Mem s.mem (s.reg srcReg)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    half hread2 hrvc inst hdec hret, hb', hag'⟩

private theorem step_c_sd {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half)
    (hrvc : isRVC half = true)
    (hdec : (ext_decode_compressed half).run m = .ok cInst5 m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → offPC + 4 ≤ len)
    (hwinT : RAMWindow (s.reg 12#5) 8) (halT : (s.reg 12#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some cInst5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s cInst5) := by
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoff2
  have hwin4' : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4 hal)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4 hal)
  have hexpand : (executeSupported cInst5).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 15#5, .Regidx 12#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, cInst5]
    rw [show (zero_extend (0#5 +++ 0#3 : BitVec 8) : BitVec 12) = 0#12 from by decide]
    rfl
  have hwin' : RAMWindow (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hwinT
  have hal' : (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using halT
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_store_8_expanded m s hagree hboard 2 cInst5 15#5 12#5 0#12 hwin' hal' hexpand
  have ha0 : s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 12#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hag'' : StateAgrees canRead m' (cpuStep s cInst5) := by
    refine ⟨⟨hag'.regs.pc, hag'.regs.gprs⟩, ?_⟩
    intro p hp
    rw [hag'.ram p hp]
    dsimp only [cpuStep, store64Mem]
    rw [ha0]
    rfl
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    half hread2 hrvc cInst5 hdec hret, hb', hag''⟩

private theorem step_c_add {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half)
    (hrvc : isRVC half = true)
    (dst rs2 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_C (.C_ADD (.Regidx dst, .Regidx rs2)))
    (hdec : (ext_decode_compressed half).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → offPC + 4 ≤ len) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) dst (s.reg dst + s.reg rs2)) := by
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoff2
  have hwin4' : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4 hal)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4 hal)
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx dst, .Regidx dst, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by subst hinst; rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next dst (s.reg dst + s.reg rs2)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') rs2 dst dst .ADD
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp dst (s.reg dst + s.reg rs2) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    half hread2 hrvc inst hdec hret, hb', hag'⟩

private theorem step_c_mv {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half)
    (hrvc : isRVC half = true)
    (dst rs2 : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_C (.C_MV (.Regidx dst, .Regidx rs2)))
    (hdec : (ext_decode_compressed half).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → offPC + 4 ≤ len) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) dst (s.reg rs2)) := by
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoff2
  have hwin4' : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4 hal)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4 hal)
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx 0#5, .Regidx dst, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by
    subst hinst; rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next dst (s.reg rs2)) := by
    have he := exec_RTYPE next s (hagree.regs.next pc') rs2 0#5 dst .ADD
    simpa [exp, CPU.reg] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp dst (s.reg rs2) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    half hread2 hrvc inst hdec hret, hb', hag'⟩

private theorem step_c_li {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half)
    (hrvc : isRVC half = true) (dst : Reg) (inst : instruction)
    (hinst : inst = .Make_instruction_C (.C_LI (0#6, .Regidx dst)))
    (hdec : (ext_decode_compressed half).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → offPC + 4 ≤ len) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) dst 0#64) := by
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoff2
  have hwin4' : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4 hal)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4 hal)
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, .Regidx 0#5, .Regidx dst, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by subst hinst; rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next dst 0#64) := by
    simpa [exp, CPU.reg] using exec_ITYPE next s (hagree.regs.next pc') ((0#6).signExtend 12) 0#5 dst .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 inst exp dst 0#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    half hread2 hrvc inst hdec hret, hb', hag'⟩

private theorem step_c_slli3 {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hmod : offPC % 2 = 0)
    (hh : byteAt (offPC + 1) +++ byteAt offPC = 0x068e#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → offPC + 4 ≤ len) :
    ∃ m', stepScalar.run m = .ok (some it1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it1) := by
  have hread2 : readValue s.mem s.pc 2 = 0x068e#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoff2
  have hwin4' : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4 hal)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4 hal)
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (0x03#6, .Regidx 13#5, .Regidx 13#5, .SLLI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported it1).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 <<< 3)) := by
    simpa [exp] using exec_SHIFTIOP next s (hagree.regs.next pc') 0x03#6 13#5 13#5 .SLLI
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 it1 exp 13#5 (s.reg 13#5 <<< 3) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    0x068e#16 hread2 (by decide) it1 (dec_it1 m hboard.bare) hret, hb', hag'⟩

private theorem step_c_jr {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hmod : offPC % 2 = 0)
    (hh : byteAt (offPC + 1) +++ byteAt offPC = 0x8082#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → offPC + 4 ≤ len)
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some it9) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it9) := by
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoff2
  have hwin4' : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4 hal)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4 hal)
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hexp : (executeSupported it9).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra_even
  have hexec : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 it9
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
    (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    0x8082#16 hread2 (by decide) it9 (dec_it9 m hboard.bare) hret, hb', hag'⟩

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem step_c_lui1 {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hmod : offPC % 2 = 0)
    (hh : byteAt (offPC + 1) +++ byteAt offPC = 0x6885#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → offPC + 4 ≤ len) :
    ∃ m', stepScalar.run m = .ok (some inClui1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inClui1) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6885#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset hoff2
  have hwin4' : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal =>
    hpc ▸ hpl.1.offset (hwin4 hal)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff2
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal =>
    hpc ▸ code_canReadSpan him hpl.1 (hwin4 hal)
  let exp : instruction := .Make_instruction_U (.UTYPE ((1#6).signExtend 20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported inClui1).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x1000#64) := by
    simpa [exp, show (((1#6 : BitVec 6).signExtend 20 +++ 0#12 : BitVec 32).signExtend 64) = 0x1000#64 from rfl] using
      exec_UTYPE_LUI next ((1#6).signExtend 20) 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 inClui1 exp 17#5 0x1000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    0x6885#16 hread2 (by decide) inClui1 (dec_inClui1 m hboard.bare) hret, hb', hag'⟩

private theorem step_lui80 {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hmod : offPC % 2 = 0)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = 0x000808b7#32)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some imLui80) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s imLui80) := by
  have hread4 : readValue s.mem s.pc 4 = 0x000808b7#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hw]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoff4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported imLui80).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x80000#64) := by
    simpa [imLui80, show ((0x00080#20 : BitVec 20) +++ 0#12 : BitVec 32).signExtend 64 = 0x80000#64 from rfl] using
      exec_UTYPE_LUI next 0x00080#20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 imLui80 17#5 0x80000#64 hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x000808b7#32 hread4 hnrvc imLui80 (dec_imLui80 m hboard.bare) hret, hb', hag'⟩

private theorem step_addi17 {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hmod : offPC % 2 = 0)
    (word : BitVec 32)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (imm64 : Addr) (himm : imm.signExtend 64 = imm64)
    (inst : instruction) (hinst : inst = .Make_instruction_I (.ITYPE (imm, .Regidx 17#5, .Regidx 17#5, .ADDI)))
    (hdec : (ext_decode word).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + imm64)) := by
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hw]; exact hnrvc_w
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoff4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported inst).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 (s.reg 17#5 + imm64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') imm 17#5 17#5 .ADDI
    simpa [hinst, himm] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 inst 17#5 (s.reg 17#5 + imm64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc inst hdec hret, hb', hag'⟩

private theorem step_load_base {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hmod : offPC % 2 = 0)
    (word : BitVec 32)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (baseReg dst : Reg) (targetNat : Nat)
    (inst : instruction) (hinst : inst = .Make_instruction_L (.LOAD (0#12, .Regidx baseReg, .Regidx dst, false, 8)))
    (hdec : (ext_decode word).run m = .ok inst m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (htarg : s.reg baseReg = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8)
    (hspan_t : canReadSpan canRead (addr targetNat) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg baseReg))) := by
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hw]; exact hnrvc_w
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoff4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hadd : s.reg baseReg + (0#12 : BitVec 12).signExtend 64 = s.reg baseReg := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hea : s.reg baseReg + (0#12 : BitVec 12).signExtend 64 = addr targetNat := by rw [hadd, htarg]
  have hal_a : (s.reg baseReg + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  have hexec : (executeSupported inst).run next =
      .ok (.Retire_Success ()) (writeGpr next dst (read64Mem s.mem (s.reg baseReg))) := by
    subst hinst; rw [← hadd]
    exact execute_LOAD8_RAM next s baseReg dst 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (by rw [hea]; exact hwin_t) hal_a (by rw [hea]; exact hspan_t)
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 inst dst (read64Mem s.mem (s.reg baseReg)) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc inst hdec hret, hb', hag'⟩

private theorem step_rtype_add {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hmod : offPC % 2 = 0)
    (hh : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = 0x00d70533#32)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some it2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it2) := by
  have hread4 : readValue s.mem s.pc 4 = 0x00d70533#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hh
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hh]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoff4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported it2).run next =
      .ok (.Retire_Success ()) (writeGpr next 10#5 (s.reg 14#5 + s.reg 13#5)) := by
    simpa [it2] using exec_RTYPE next s (hagree.regs.next pc') 13#5 14#5 10#5 .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 it2 10#5 (s.reg 14#5 + s.reg 13#5) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00d70533#32 hread4 hnrvc it2 (dec_it2 m hboard.bare) hret, hb', hag'⟩

private theorem step_rtype_sub {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hmod : offPC % 2 = 0)
    (hh : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = 0x40e687b3#32)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some cInst4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s cInst4) := by
  have hread4 : readValue s.mem s.pc 4 = 0x40e687b3#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hh
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hh]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoff4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported cInst4).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (s.reg 13#5 - s.reg 14#5)) := by
    simpa [cInst4] using exec_RTYPE next s (hagree.regs.next pc') 14#5 13#5 15#5 .SUB
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 cInst4 15#5 (s.reg 13#5 - s.reg 14#5) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x40e687b3#32 hread4 hnrvc cInst4 (dec_c4 m hboard.bare) hret, hb', hag'⟩

private theorem step_bgeu8 {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hmod : offPC % 2 = 0)
    (hh : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = 0x00d77463#32)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some cInst3) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s cInst3) := by
  have hread4 : readValue s.mem s.pc 4 = 0x00d77463#32 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hh
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hh]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoff4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  let cond : Bool := decide ((s.reg 13#5).toNat ≤ (s.reg 14#5).toNat)
  have hse8 : (8#13 : BitVec 13).signExtend 64 = 8#64 := by decide
  have hm2_8 : ((8#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by rw [hse8]; decide
  have hexec0 := run_BTYPE_BGEU next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 14#5 13#5 8#13 hm2_8 hmod2
  have hexec : (executeSupported cInst3).run next =
      .ok (.Retire_Success ())
        (if cond then setNextPC next (s.pc + 8#64) else next) := by
    simpa [cInst3, cond, hse8] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 cInst3 cond (s.pc + 8#64) hexec
  have hcond_eq : (cond = true) ↔ (s.reg 14#5 ≥ s.reg 13#5) := by
    simp only [cond, decide_eq_true_eq, ge_iff_le, BitVec.le_def]
  have hstep_eq : { s with pc := if cond then s.pc + 8#64 else fall } = cpuStep s cInst3 := by
    simp only [cpuStep, fall, cpuAdvance, hcond_eq]
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00d77463#32 hread4 hnrvc cInst3 (dec_c3 m hboard.bare) hret, hb', hstep_eq ▸ hag'⟩

private theorem step_auipc_ra {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hmod : offPC % 2 = 0)
    (hi20 : BitVec 20)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = auipcWord hi20)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some (it5 hi20)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (it5 hi20)) := by
  have hread4 : readValue s.mem s.pc 4 = auipcWord hi20 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]
    exact isRVC_of_low3 _ _ (by rw [byte0_of_bytes32 hw]; exact auipc_low_mod4 hi20)
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoff4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec := run_UTYPE_AUIPC next s (hagree.regs.next pc') 1#5 hi20
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 (it5 hi20) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64) hexec
  have hag'' : StateAgrees canRead m' (cpuStep s (it5 hi20)) := by
    simpa only [cpuStep] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    (auipcWord hi20) hread4 hnrvc (it5 hi20) (dec_it5 m hboard.bare hi20) hret, hb', hag''⟩

private theorem step_jalr_call {canRead : Addr → Nat → Bool} {len : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hmod : offPC % 2 = 0)
    (lo12 : BitVec 12)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = jalrWord lo12)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len byteAt base s.mem)
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hTargetMod : (s.reg 1#5 + lo12.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (it6 lo12)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (it6 lo12)) := by
  have hread4 : readValue s.mem s.pc 4 = jalrWord lo12 := by
    rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]
    exact isRVC_of_low3 _ _ (by rw [byte0_of_bytes32 hw]; exact jalr_low_mod4 lo12)
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset hoff4
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 hoff4
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by omega)
  obtain ⟨m', hret, hb', hag'⟩ := retire_jalr m s hagree hboard 4 lo12 1#5 1#5 hTargetMod
  have hMask : Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1 = s.reg 1#5 + lo12.signExtend 64 :=
    sail_update_even _ hTargetMod
  have hag'' : StateAgrees canRead m' (cpuStep s (it6 lo12)) := by
    simpa [cpuStep, hMask] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    (jalrWord lo12) hread4 hnrvc (it6 lo12) (dec_it6 m hboard.bare lo12) hret, hb', hag''⟩

/-! ## Part 3: Concrete Byte Helpers, Prefix/Tail/Callee Execution -/

private theorem linked_byte_pre (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) (i : Nat)
    (hi : i < relocOff p) :
    linkedByte p hi20 lo12 i = BitVec.ofNat 8 ((presetBytes p)[i]!.toNat) := by
  unfold linkedByte
  have h0 : i ≠ relocOff p := by omega
  have h1 : i ≠ relocOff p + 1 := by omega
  have h2 : i ≠ relocOff p + 2 := by omega
  have h3 : i ≠ relocOff p + 3 := by omega
  have h4 : i ≠ relocOff p + 4 := by omega
  have h5 : i ≠ relocOff p + 5 := by omega
  have h6 : i ≠ relocOff p + 6 := by omega
  have h7 : i ≠ relocOff p + 7 := by omega
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem linked_byte_post (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) (i : Nat)
    (hi : relocOff p + 8 ≤ i) :
    linkedByte p hi20 lo12 i = BitVec.ofNat 8 ((presetBytes p)[i]!.toNat) := by
  unfold linkedByte
  have h0 : i ≠ relocOff p := by omega
  have h1 : i ≠ relocOff p + 1 := by omega
  have h2 : i ≠ relocOff p + 2 := by omega
  have h3 : i ≠ relocOff p + 3 := by omega
  have h4 : i ≠ relocOff p + 4 := by omega
  have h5 : i ≠ relocOff p + 5 := by omega
  have h6 : i ≠ relocOff p + 6 := by omega
  have h7 : i ≠ relocOff p + 7 := by omega
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem half_linked_pre (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) (off : Nat)
    (hoff : off + 1 < relocOff p) :
    linkedByte p hi20 lo12 (off + 1) +++ linkedByte p hi20 lo12 off =
      BitVec.ofNat 8 ((presetBytes p)[off + 1]!.toNat) +++ BitVec.ofNat 8 ((presetBytes p)[off]!.toNat) := by
  rw [linked_byte_pre p hi20 lo12 (off + 1) (by omega), linked_byte_pre p hi20 lo12 off (by omega)]

private theorem word_linked_pre (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) (off : Nat)
    (hoff : off + 3 < relocOff p) :
    ((linkedByte p hi20 lo12 (off + 3) +++ linkedByte p hi20 lo12 (off + 2)) +++
      linkedByte p hi20 lo12 (off + 1)) +++ linkedByte p hi20 lo12 off =
      ((BitVec.ofNat 8 ((presetBytes p)[off + 3]!.toNat) +++
        BitVec.ofNat 8 ((presetBytes p)[off + 2]!.toNat)) +++
        BitVec.ofNat 8 ((presetBytes p)[off + 1]!.toNat)) +++
        BitVec.ofNat 8 ((presetBytes p)[off]!.toNat) := by
  rw [linked_byte_pre p hi20 lo12 (off + 3) (by omega),
      linked_byte_pre p hi20 lo12 (off + 2) (by omega),
      linked_byte_pre p hi20 lo12 (off + 1) (by omega),
      linked_byte_pre p hi20 lo12 off (by omega)]

private theorem half_linked_post (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) (off : Nat)
    (hoff : relocOff p + 8 ≤ off) :
    linkedByte p hi20 lo12 (off + 1) +++ linkedByte p hi20 lo12 off =
      BitVec.ofNat 8 ((presetBytes p)[off + 1]!.toNat) +++ BitVec.ofNat 8 ((presetBytes p)[off]!.toNat) := by
  rw [linked_byte_post p hi20 lo12 (off + 1) (by omega), linked_byte_post p hi20 lo12 off (by omega)]

private theorem word_auipc_linked (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) :
    ((linkedByte p hi20 lo12 (relocOff p + 3) +++ linkedByte p hi20 lo12 (relocOff p + 2)) +++
      linkedByte p hi20 lo12 (relocOff p + 1)) +++ linkedByte p hi20 lo12 (relocOff p) =
      auipcWord hi20 := by
  have h0 : linkedByte p hi20 lo12 (relocOff p) = (auipcWord hi20).extractLsb' 0 8 := by
    simp [linkedByte]
  have h1 : linkedByte p hi20 lo12 (relocOff p + 1) = (auipcWord hi20).extractLsb' 8 8 := by
    simp [linkedByte]
  have h2 : linkedByte p hi20 lo12 (relocOff p + 2) = (auipcWord hi20).extractLsb' 16 8 := by
    simp [linkedByte]
  have h3 : linkedByte p hi20 lo12 (relocOff p + 3) = (auipcWord hi20).extractLsb' 24 8 := by
    simp [linkedByte]
  rw [h0, h1, h2, h3]
  exact word32_bytes_roundtrip (auipcWord hi20)

private theorem word_jalr_linked (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) :
    ((linkedByte p hi20 lo12 (relocOff p + 7) +++ linkedByte p hi20 lo12 (relocOff p + 6)) +++
      linkedByte p hi20 lo12 (relocOff p + 5)) +++ linkedByte p hi20 lo12 (relocOff p + 4) =
      jalrWord lo12 := by
  have h4 : linkedByte p hi20 lo12 (relocOff p + 4) = (jalrWord lo12).extractLsb' 0 8 := by
    simp [linkedByte]
  have h5 : linkedByte p hi20 lo12 (relocOff p + 5) = (jalrWord lo12).extractLsb' 8 8 := by
    simp [linkedByte]
  have h6 : linkedByte p hi20 lo12 (relocOff p + 6) = (jalrWord lo12).extractLsb' 16 8 := by
    simp [linkedByte]
  have h7 : linkedByte p hi20 lo12 (relocOff p + 7) = (jalrWord lo12).extractLsb' 24 8 := by
    simp [linkedByte]
  rw [h4, h5, h6, h7]
  exact word32_bytes_roundtrip (jalrWord lo12)

private theorem callee_h0  : calleeByte 1 +++ calleeByte 0   = 0x6114#16 := by
  simp [calleeByte, Lantern.RISCV64.lantern_saturating_sub.linkedByte]; decide
private theorem callee_h2  : calleeByte 3 +++ calleeByte 2   = 0x6198#16 := by
  simp [calleeByte, Lantern.RISCV64.lantern_saturating_sub.linkedByte]; decide
private theorem callee_h4  : calleeByte 5 +++ calleeByte 4   = 0x4781#16 := by
  simp [calleeByte, Lantern.RISCV64.lantern_saturating_sub.linkedByte]; decide
private theorem callee_w6  : ((calleeByte 9 +++ calleeByte 8) +++ calleeByte 7) +++ calleeByte 6 = 0x00d77463#32 := by
  simp [calleeByte, Lantern.RISCV64.lantern_saturating_sub.linkedByte]; decide
private theorem callee_w10 : ((calleeByte 13 +++ calleeByte 12) +++ calleeByte 11) +++ calleeByte 10 = 0x40e687b3#32 := by
  simp [calleeByte, Lantern.RISCV64.lantern_saturating_sub.linkedByte]; decide
private theorem callee_h14 : calleeByte 15 +++ calleeByte 14 = 0xe21c#16 := by
  simp [calleeByte, Lantern.RISCV64.lantern_saturating_sub.linkedByte]; decide
private theorem callee_h16 : calleeByte 17 +++ calleeByte 16 = 0x4501#16 := by
  simp [calleeByte, Lantern.RISCV64.lantern_saturating_sub.linkedByte]; decide
private theorem callee_h18 : calleeByte 19 +++ calleeByte 18 = 0x8082#16 := by
  simp [calleeByte, Lantern.RISCV64.lantern_saturating_sub.linkedByte]; decide

/-! ### Arithmetic, Stack, and Public-Filter Helpers -/

private theorem addr_toNat_eq_of_fits {a n : Nat} (hn : 0 < n) (h : Fits a n) : (addr a).toNat = a := by
  unfold Fits at h
  simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]

private theorem within_base_add {b : Addr} {len i : Nat} (hno : b.toNat + len ≤ 2 ^ 64) (hi : i < len) :
    Within b.toNat len (b + BitVec.ofNat 64 i) := by
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat + i < 2 ^ 64)]
  omega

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
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base + 7 < 2 ^ 64)]
  have hbnat : (addr base).toNat = base := addr_toNat_eq_of_fits (by decide) hfit
  unfold RAMWindow at h0 h7 ⊢
  rw [h7nat] at h7
  exact ⟨h0.1, by rw [hbnat]; omega⟩

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem sp_sub_16_mod8 {sp : Addr} (h16 : sp.toNat % 16 = 0) (hge : 16 ≤ sp.toNat) :
    (sp - 16#64).toNat % 8 = 0 := by
  have hle : (16#64 : Addr) ≤ sp := BitVec.le_def.mpr (by simpa using hge)
  rw [BitVec.toNat_sub_of_le hle, show (16#64 : Addr).toNat = 16 from rfl]
  omega

private theorem sp_sub_16_within {sp : Addr} (hram : 0x80000000 + 16 ≤ sp.toNat ∧ sp.toNat ≤ 0x100000000)
    {j : Nat} (hj : j < 8) :
    Within (sp.toNat - 16) 16 (sp - 16#64 + BitVec.ofNat 64 j) := by
  have hle : (16#64 : Addr) ≤ sp := BitVec.le_def.mpr (by simpa using show 16 ≤ sp.toNat by omega)
  have hsub : (sp - 16#64).toNat = sp.toNat - 16 := by
    rw [BitVec.toNat_sub_of_le hle]; rfl
  have hsum : (sp - 16#64).toNat + j < 2 ^ 64 := by rw [hsub]; omega
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    hsub, Nat.mod_eq_of_lt (by omega : sp.toNat - 16 + j < 2 ^ 64)]
  omega

private theorem sp_sub_16_toNat {sp : Addr} (hge : 16 ≤ sp.toNat) :
    (sp - 16#64).toNat = sp.toNat - 16 := by
  have hle : (16#64 : Addr) ≤ sp := BitVec.le_def.mpr (by simpa using hge)
  rw [BitVec.toNat_sub_of_le hle]; rfl

private theorem sp_sub_16_add_16 (sp : Addr) : (sp - 16#64) + 16#64 = sp := by
  rw [BitVec.sub_add_cancel]

private theorem sp_sub_sub_16 (sp : Addr) : sp - (sp - 16#64) = 16#64 := by
  rw [show sp - (sp - 16#64) = (16#64 + (sp - 16#64)) - (sp - 16#64) by
    rw [BitVec.add_comm, BitVec.sub_add_cancel], BitVec.add_sub_cancel]

private theorem lp64d_preserved_ne_2 {r : Nat} (hr : r ∈ lp64dPreservedRegs) (hr2 : r ≠ 2) :
    BitVec.ofNat 5 r ≠ 2#5 := by
  have hlt : r < 32 := by
    rcases (by simpa [lp64dPreservedRegs] using hr :
      r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
      r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  exact hr2 (by simpa using this)

private theorem lp64d_preserved_ne_1 {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 1#5 := by
  rcases (by simpa [lp64dPreservedRegs] using hr :
    r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
    r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem foldl_max_le (l : List Nat) (hl : ∀ x ∈ l, x = 0 ∨ x = 16) (acc : Nat) (hacc : acc ≤ 16) :
    l.foldl max acc ≤ 16 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    apply ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rcases hl hd List.mem_cons_self with rfl | rfl <;> omega

private theorem foldl_max_ge (l : List Nat) (acc : Nat) : acc ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl _
  | cons hd tl ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_mem (l : List Nat) {x : Nat} (hx : x ∈ l) (acc : Nat) : x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge tl _)
    · exact ih htl _

private theorem foldl_max_zero_16 (l : List Nat) (hl : ∀ x ∈ l, x = 0 ∨ x = 16) (h16 : 16 ∈ l) :
    l.foldl max 0 = 16 :=
  Nat.le_antisymm (foldl_max_le l hl 0 (by omega)) (foldl_max_mem l h16 0)

private def expectedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  let f := pubFilter e
  (DataAccess.addresses ⟨false, addr a.index, 8⟩).filter f ++
  (DataAccess.addresses ⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩).filter f ++
  (DataAccess.addresses ⟨false, addr (a.state + balancesOffset a.preset), 8⟩).filter f ++
  (DataAccess.addresses ⟨false, addr (targetBalanceAddr m a), 8⟩).filter f ++
  (DataAccess.addresses ⟨false, addr a.delta, 8⟩).filter f

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  (DataAccess.addresses ⟨true, addr (targetBalanceAddr m a), 8⟩).filter (pubFilter e)

/-! ### Prefix Execution (`0x00` -> `tailOff a.preset`, 11 instructions) -/

private theorem eval_prefix_mainnet (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hp : a.preset = .mainnet) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hEnt : entry m a)
    (hCR : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hBoard : ScalarBoard e.sail) (hAgree : StateAgrees e.canRead e.sail e.cpu)
    (hImgRead : ∀ q, Within e.base.toNat (presetTextBytes a.preset) q → e.canRead q 1 = true)
    (hPlaced : CodePlaced (presetTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base e.cpu.mem)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hText : e.textBytes = presetTextBytes a.preset)
    (hEntryOff : e.entryOffset = 0) :
    ∃ m11 s11 evsP,
      ScalarBoard m11 ∧ StateAgrees e.canRead m11 s11 ∧
      s11.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) ∧
      s11.reg 1#5 = e.cpu.reg 1#5 ∧
      s11.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      s11.reg 10#5 = addr a.state ∧
      s11.reg 12#5 = addr a.delta ∧
      s11.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) ∧
      s11.reg 14#5 = BitVec.ofNat 64 (balancesPartOffset m a) ∧
      s11.reg 15#5 = BitVec.ofNat 64 (balancesCount m a) ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      s11.mem = store64Mem m (e.cpu.reg 2#5 - 16#64) (e.cpu.reg 1#5) ∧
      (∀ ev ∈ evsP, ev.sp = e.cpu.reg 2#5 ∨ ev.sp = e.cpu.reg 2#5 - 16#64) ∧
      (∀ ev ∈ evsP, ev.target = none) ∧
      dataBytes e false evsP =
        (DataAccess.addresses ⟨false, addr a.index, 8⟩).filter (pubFilter e) ++
        (DataAccess.addresses ⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩).filter (pubFilter e) ++
        (DataAccess.addresses ⟨false, addr (a.state + balancesOffset a.preset), 8⟩).filter (pubFilter e) ∧
      dataBytes e true evsP = [] ∧
      evsP.length = 11 ∧
      ∀ {mEnd sEnd evTail},
        SailDWalk e.canRead 0 m11 s11 mEnd sEnd evTail →
        SailDWalk e.canRead 0 e.sail e.cpu mEnd sEnd (evsP ++ evTail) := by
  have hImgRead' : ∀ q, Within e.base.toNat 60 q → e.canRead q 1 = true := by
    simpa [hp, presetTextBytes] using hImgRead
  have hPlaced' : CodePlaced 60 (linkedByte .mainnet hi20 lo12) e.base e.cpu.mem := by
    simpa [hp, presetTextBytes] using hPlaced
  have hText' : e.textBytes = 60 := by
    simpa [hp, presetTextBytes] using hText
  have hMem := hAdm.memory
  have hPc : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hEntryOff]
  have hA0 : e.cpu.reg 10#5 = addr a.state :=
    hAdm.argRegs 0 (by simp [show (argsList a).length = 3 from rfl])
  have hA1 : e.cpu.reg 11#5 = addr a.index :=
    hAdm.argRegs 1 (by simp [show (argsList a).length = 3 from rfl])
  have hA2 : e.cpu.reg 12#5 = addr a.delta :=
    hAdm.argRegs 2 (by simp [show (argsList a).length = 3 from rfl])
  have hSp16 := hAdm.spAligned
  have hBound : e.bound = 16 := hAdm.stackBound
  have hSpRam := hAdm.stackRAM
  have hSpRam' : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := hSpRam
  have hSpSub_al := sp_sub_16_mod8 hSp16 (by omega)
  have hSpSub_nat := sp_sub_16_toNat (sp := e.cpu.reg 2#5) (by omega)
  have hSpSub_fit8 : (e.cpu.reg 2#5 - 16#64).toNat + 8 ≤ 2 ^ 64 := by rw [hSpSub_nat]; omega
  have hSpSub_win : RAMWindow (e.cpu.reg 2#5 - 16#64) 8 := by
    have h0 := hCR _ (hAdm.stackPerm (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 0) (by
      unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]
      have hw := sp_sub_16_within hSpRam' (j := 0) (by omega)
      unfold Within at hw; omega)).1
    have h7 := hCR _ (hAdm.stackPerm (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 7) (by
      unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]
      have hw := sp_sub_16_within hSpRam' (j := 7) (by omega)
      unfold Within at hw; omega)).1
    have h7nat : (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 7).toNat = (e.cpu.reg 2#5).toNat - 16 + 7 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hSpSub_nat, Nat.mod_eq_of_lt (by omega)]
    have h0' : RAMWindow (e.cpu.reg 2#5 - 16#64) 1 := by simpa using h0
    unfold RAMWindow at h0' h7 ⊢
    rw [h7nat] at h7
    exact ⟨h0'.1, by rw [hSpSub_nat]; omega⟩
  have hIdxFit := hEnt.2.2.2.2.2.2.1
  have hIdxAl := hEnt.2.2.2.2.2.1
  have hIdxPerm : ∀ j < 8, e.canRead (addr a.index + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hAdm.readPerm _ (Or.inr (Or.inr (Or.inl (within_of_add hIdxFit hj))))
  have hIdxWin := ramWindow_of_canRead8 e.canRead hCR hIdxFit hIdxPerm
  have hIdxSpan := canReadSpan_of hIdxPerm
  have hStateFit := hEnt.2.1
  have hbo : balancesOffset .mainnet = 0x80138 := rfl
  have hbm : beaconStateMinBytes .mainnet = 0x2901e8 := rfl
  have hbm' : beaconStateMinBytes a.preset = 0x2901e8 := by rw [hp]; rfl
  have hOffFits := balancesOffset_fits .mainnet
  have hCntFit : Fits (a.state + balancesOffset .mainnet + 8) 8 := by unfold Fits at hStateFit ⊢; rw [hbm'] at hStateFit; rw [hbo]; omega
  have hCntAl : (a.state + balancesOffset .mainnet + 8) % 8 = 0 := by
    have := hEnt.1; rw [hbo]; omega
  have hCntPerm : ∀ j < 8, e.canRead (addr (a.state + balancesOffset .mainnet + 8) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.readPerm _ (Or.inl (hp ▸ within_of_le_add (by omega) (by rw [hp, hbo, hbm]; omega) hStateFit hj))
  have hCntWin := ramWindow_of_canRead8 e.canRead hCR hCntFit hCntPerm
  have hCntSpan := canReadSpan_of hCntPerm
  have hBoFit : Fits (a.state + balancesOffset .mainnet) 8 := by unfold Fits at hStateFit ⊢; rw [hbm'] at hStateFit; rw [hbo]; omega
  have hBoAl : (a.state + balancesOffset .mainnet) % 8 = 0 := by
    have := hEnt.1; rw [hbo]; omega
  have hBoPerm : ∀ j < 8, e.canRead (addr (a.state + balancesOffset .mainnet) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.readPerm _ (Or.inl (hp ▸ within_of_le_add (by omega) (by rw [hp, hbo, hbm]; omega) hStateFit hj))
  have hBoWin := ramWindow_of_canRead8 e.canRead hCR hBoFit hBoPerm
  have hBoSpan := canReadSpan_of hBoPerm
  -- Step 0 (0x00): c.addi16sp sp, -16
  obtain ⟨m1, hs0, hb1, hv1⟩ := step_c_addi16sp e.sail e.cpu e.base 0 (by decide) (by decide)
    0x1141#16 ((half_linked_pre .mainnet hi20 lo12 0 (by decide)).trans (by decide)) (by decide)
    0x30#6 (by decide) iCaddi16spNeg rfl (dec_iCaddi16spNeg e.sail hBoard.bare)
    hBoard hAgree hPlaced' hImgRead' hPc (fun _ => by decide)
  let s1 := cpuStep e.cpu iCaddi16spNeg
  have hs1_eq : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) := rfl
  have hv1' : StateAgrees e.canRead m1 s1 := hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    simp [s1, cpuStep, cpuPut, cpuAdvance, hPc]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs1_eq, cpuPut_reg_eq]; rotate_left; { decide }
    rw [BitVec.sub_eq_add_neg]; rfl
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuPut_reg_ne, cpuAdvance_reg] <;> decide
  have hs1_10 : s1.reg 10#5 = addr a.state := by
    rw [hs1_eq, cpuPut_reg_ne, cpuAdvance_reg, hA0] <;> decide
  have hs1_11 : s1.reg 11#5 = addr a.index := by
    rw [hs1_eq, cpuPut_reg_ne, cpuAdvance_reg, hA1] <;> decide
  have hs1_12 : s1.reg 12#5 = addr a.delta := by
    rw [hs1_eq, cpuPut_reg_ne, cpuAdvance_reg, hA2] <;> decide
  have hs1_mem : s1.mem = m := funext hMem
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have hne2 := lp64d_preserved_ne_2 hr hr2
    have ⟨h0, _, _, _, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs1_eq, cpuPut_reg_ne _ h0 hne2]; rfl
  -- Step 1 (0x02): c.sdsp ra, 0(sp)
  obtain ⟨m2, hs1, hb2, hv2⟩ := step_c_sdsp m1 s1 e.base 2 (by decide) (by decide)
    0xe006#16 ((half_linked_pre .mainnet hi20 lo12 2 (by decide)).trans (by decide)) (by decide)
    (dec_iCsdspRa m1 hb1.bare) hb1 hv1' hPlaced' hImgRead' hs1_pc
    (fun hal => absurd hal (by rw [hs1_pc, pc_align4_false hPlaced'.2.1 (by decide) hPlaced'.1 (by decide)]; decide))
    (hs1_2 ▸ hSpSub_win) (hs1_2 ▸ hSpSub_al)
  let s2 := cpuStep s1 iCsdspRa
  have hs2_eq : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5) (s1.reg 1#5) } := rfl
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
    simp [s2, cpuStep, cpuAdvance, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = store64Mem m (e.cpu.reg 2#5 - 16#64) (e.cpu.reg 1#5) := by
    rw [hs2_eq]; dsimp only [cpuAdvance]; rw [hs1_mem, hs1_2, hs1_1]
  have hs2_pl : CodePlaced 60 (linkedByte .mainnet hi20 lo12) e.base s2.mem := by
    refine ⟨hPlaced'.1, hPlaced'.2.1, fun i hi => ?_⟩
    rw [hs2_mem]
    have hnw : ¬Within (e.cpu.reg 2#5 - 16#64).toNat 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      have hs : Contract.stack e (e.base + BitVec.ofNat 64 i) := by
        unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]; unfold Within at hw; rw [hSpSub_nat] at hw; omega
      exact (hAdm.stackApart _ hs).1 (by
        change Within e.base.toNat e.textBytes _; rw [hText']; exact within_base_add hPlaced'.1.noWrap hi)
    rw [store64Mem_outside_addr m _ _ hSpSub_fit8 _ hnw, ← hMem]; exact hPlaced'.2.2 i hi
  have hs2_not_stk_mem : ∀ p, ¬Contract.stack e p → s2.mem p = m p := by
    intro p hns
    rw [hs2_mem]
    apply store64Mem_outside_addr m _ _ hSpSub_fit8
    intro hw; apply hns; unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]; unfold Within at hw; rw [hSpSub_nat] at hw; omega
  have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := hs1_1
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 - 16#64 := hs1_2
  have hs2_10 : s2.reg 10#5 = addr a.state := hs1_10
  have hs2_11 : s2.reg 11#5 = addr a.index := hs1_11
  have hs2_12 : s2.reg 12#5 = addr a.delta := hs1_12
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := hs1_pr
  -- Step 2 (0x04): c.ld a3, 0(a1)
  obtain ⟨m3, hs2, hb3, hv3⟩ := step_c_ld m2 s2 e.base 4 (by decide) (by decide)
    0x6194#16 ((half_linked_pre .mainnet hi20 lo12 4 (by decide)).trans (by decide)) (by decide)
    (.Cregidx 3#3) (.Cregidx 5#3) 11#5 13#5 rfl rfl a.index iCldIdx rfl
    (dec_iCldIdx m2 hb2.bare) hb2 hv2 hs2_pl hImgRead' hs2_pc (fun _ => by decide)
    hs2_11 hIdxFit hIdxAl hIdxWin hIdxSpan
  let s3 := cpuPut (cpuAdvance s2 2) 13#5 (read64Mem s2.mem (s2.reg 11#5))
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by
    simp [s3, cpuPut, cpuAdvance, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s3]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs2_11, read64Mem_eq_ofNat_u64At s2.mem a.index hIdxFit,
      u64At_eq_of_agree s2.mem m a.index (fun j hj => hs2_not_stk_mem _ (fun hs => (hAdm.stackApart _ hs).2.1 (Or.inr (Or.inr (Or.inl (within_of_add hIdxFit hj))))))]
  have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s3]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs2_1] <;> decide
  have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s3]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs2_2] <;> decide
  have hs3_10 : s3.reg 10#5 = addr a.state := by
    dsimp only [s3]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs2_10] <;> decide
  have hs3_12 : s3.reg 12#5 = addr a.delta := by
    dsimp only [s3]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs2_12] <;> decide
  have hs3_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
    dsimp only [s3]; rw [cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs2_pr r hr hr2
  -- Step 3 (0x06): lui a7, 0x80
  obtain ⟨m4, hs3, hb4, hv4⟩ := step_lui80 m3 s3 e.base 6 (by decide) (by decide)
    ((word_linked_pre .mainnet hi20 lo12 6 (by decide)).trans (by decide))
    hb3 hv3 hs2_pl hImgRead' hs3_pc
  let s4 := cpuStep s3 imLui80
  have hs4_eq : s4 = cpuPut (cpuAdvance s3 4) 17#5 0x80000#64 := rfl
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 10 := by
    simp [s4, cpuStep, cpuPut, cpuAdvance, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_17 : s4.reg 17#5 = 0x80000#64 := by rw [hs4_eq, cpuPut_reg_eq]; decide
  have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_eq, cpuPut_reg_ne, cpuAdvance_reg, hs3_1] <;> decide
  have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs4_eq, cpuPut_reg_ne, cpuAdvance_reg, hs3_2] <;> decide
  have hs4_10 : s4.reg 10#5 = addr a.state := by
    rw [hs4_eq, cpuPut_reg_ne, cpuAdvance_reg, hs3_10] <;> decide
  have hs4_12 : s4.reg 12#5 = addr a.delta := by
    rw [hs4_eq, cpuPut_reg_ne, cpuAdvance_reg, hs3_12] <;> decide
  have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs4_eq, cpuPut_reg_ne, cpuAdvance_reg, hs3_13] <;> decide
  have hs4_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    rw [hs4_eq, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs3_pr r hr hr2
  -- Step 4 (0x0a): addi a7, a7, 0x140
  obtain ⟨m5, hs4, hb5, hv5⟩ := step_addi17 m4 s4 e.base 10 (by decide) (by decide)
    0x14088893#32 ((word_linked_pre .mainnet hi20 lo12 10 (by decide)).trans (by decide)) (by decide)
    0x140#12 0x140#64 rfl iAddi140 rfl (dec_iAddi140 m4 hb4.bare) hb4 hv4 hs2_pl hImgRead' hs4_pc
  let s5 := cpuPut (cpuAdvance s4 4) 17#5 (s4.reg 17#5 + 0x140#64)
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 14 := by
    simp [s5, cpuPut, cpuAdvance, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5_17 : s5.reg 17#5 = BitVec.ofNat 64 (balancesOffset .mainnet + 8) := by
    dsimp only [s5]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs4_17]; simp [balancesOffset]
  have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s5]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs4_1] <;> decide
  have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s5]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs4_2] <;> decide
  have hs5_10 : s5.reg 10#5 = addr a.state := by
    dsimp only [s5]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs4_10] <;> decide
  have hs5_12 : s5.reg 12#5 = addr a.delta := by
    dsimp only [s5]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs4_12] <;> decide
  have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s5]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs4_13] <;> decide
  have hs5_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    dsimp only [s5]; rw [cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs4_pr r hr hr2
  -- Step 5 (0x0e): c.add a7, a0
  obtain ⟨m6, hs5, hb6, hv6⟩ := step_c_add m5 s5 e.base 14 (by decide) (by decide)
    0x98aa#16 ((half_linked_pre .mainnet hi20 lo12 14 (by decide)).trans (by decide)) (by decide)
    17#5 10#5 iCaddA7 rfl (dec_iCaddA7 m5 hb5.bare) hb5 hv5 hs2_pl hImgRead' hs5_pc
    (fun hal => absurd hal (by rw [hs5_pc, pc_align4_false hPlaced'.2.1 (by decide) hPlaced'.1 (by decide)]; decide))
  let s6 := cpuPut (cpuAdvance s5 2) 17#5 (s5.reg 17#5 + s5.reg 10#5)
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 16 := by
    simp [s6, cpuPut, cpuAdvance, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs6_17 : s6.reg 17#5 = addr (a.state + balancesOffset .mainnet + 8) := by
    dsimp only [s6]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs5_17, hs5_10]
    simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add]; congr 1; omega
  have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s6]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs5_1] <;> decide
  have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s6]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs5_2] <;> decide
  have hs6_10 : s6.reg 10#5 = addr a.state := by
    dsimp only [s6]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs5_10] <;> decide
  have hs6_12 : s6.reg 12#5 = addr a.delta := by
    dsimp only [s6]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs5_12] <;> decide
  have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s6]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs5_13] <;> decide
  have hs6_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    dsimp only [s6]; rw [cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs5_pr r hr hr2
  -- Step 6 (0x10): ld a5, 0(a7)
  obtain ⟨m7, hs6, hb7, hv7⟩ := step_load_base m6 s6 e.base 16 (by decide) (by decide)
    0x0008b783#32 ((word_linked_pre .mainnet hi20 lo12 16 (by decide)).trans (by decide)) (by decide)
    17#5 15#5 (a.state + balancesOffset .mainnet + 8) iLdCnt rfl (dec_iLdCnt m6 hb6.bare)
    hb6 hv6 hs2_pl hImgRead' hs6_pc hs6_17 hCntFit hCntAl hCntWin hCntSpan
  let s7 := cpuPut (cpuAdvance s6 4) 15#5 (read64Mem s6.mem (s6.reg 17#5))
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 20 := by
    simp [s7, cpuPut, cpuAdvance, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_mem : s3.mem = s2.mem := by simp [s3, cpuPut, cpuAdvance]
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; simp [cpuPut, cpuAdvance]
  have hs5_mem : s5.mem = s4.mem := by simp [s5, cpuPut, cpuAdvance]
  have hs6_mem : s6.mem = s2.mem := by simp [s6, cpuPut, cpuAdvance]; rw [hs5_mem, hs4_mem, hs3_mem]
  have hs7_15 : s7.reg 15#5 = BitVec.ofNat 64 (balancesCount m a) := by
    dsimp only [s7]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs6_17,
      read64Mem_eq_ofNat_u64At s6.mem (a.state + balancesOffset .mainnet + 8) hCntFit]
    unfold balancesCount; rw [hp, hs6_mem]
    rw [u64At_eq_of_agree s2.mem m (a.state + balancesOffset .mainnet + 8) (fun j hj =>
      hs2_not_stk_mem _ (fun hs => (hAdm.stackApart _ hs).2.1 (Or.inl (hp ▸ within_of_le_add (by omega) (by rw [hp, hbo, hbm]; omega) hStateFit hj))))]
  have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s7]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs6_1] <;> decide
  have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s7]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs6_2] <;> decide
  have hs7_10 : s7.reg 10#5 = addr a.state := by
    dsimp only [s7]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs6_10] <;> decide
  have hs7_12 : s7.reg 12#5 = addr a.delta := by
    dsimp only [s7]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs6_12] <;> decide
  have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s7]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs6_13] <;> decide
  have hs7_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, hne15, _⟩ := lp64d_preserved_ne hr
    dsimp only [s7]; rw [cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs6_pr r hr hr2
  -- Step 7 (0x14): lui a7, 0x80
  obtain ⟨m8, hs7, hb8, hv8⟩ := step_lui80 m7 s7 e.base 20 (by decide) (by decide)
    ((word_linked_pre .mainnet hi20 lo12 20 (by decide)).trans (by decide))
    hb7 hv7 hs2_pl hImgRead' hs7_pc
  let s8 := cpuStep s7 imLui80
  have hs8_eq : s8 = cpuPut (cpuAdvance s7 4) 17#5 0x80000#64 := rfl
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 24 := by
    simp [s8, cpuStep, cpuPut, cpuAdvance, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs8_17 : s8.reg 17#5 = 0x80000#64 := by rw [hs8_eq, cpuPut_reg_eq]; decide
  have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs8_eq, cpuPut_reg_ne, cpuAdvance_reg, hs7_1] <;> decide
  have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs8_eq, cpuPut_reg_ne, cpuAdvance_reg, hs7_2] <;> decide
  have hs8_10 : s8.reg 10#5 = addr a.state := by
    rw [hs8_eq, cpuPut_reg_ne, cpuAdvance_reg, hs7_10] <;> decide
  have hs8_12 : s8.reg 12#5 = addr a.delta := by
    rw [hs8_eq, cpuPut_reg_ne, cpuAdvance_reg, hs7_12] <;> decide
  have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs8_eq, cpuPut_reg_ne, cpuAdvance_reg, hs7_13] <;> decide
  have hs8_15 : s8.reg 15#5 = BitVec.ofNat 64 (balancesCount m a) := by
    rw [hs8_eq, cpuPut_reg_ne, cpuAdvance_reg, hs7_15] <;> decide
  have hs8_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    rw [hs8_eq, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs7_pr r hr hr2
  -- Step 8 (0x18): addi a7, a7, 0x138
  obtain ⟨m9, hs8, hb9, hv9⟩ := step_addi17 m8 s8 e.base 24 (by decide) (by decide)
    0x13888893#32 ((word_linked_pre .mainnet hi20 lo12 24 (by decide)).trans (by decide)) (by decide)
    0x138#12 0x138#64 rfl iAddi138 rfl (dec_iAddi138 m8 hb8.bare) hb8 hv8 hs2_pl hImgRead' hs8_pc
  let s9 := cpuPut (cpuAdvance s8 4) 17#5 (s8.reg 17#5 + 0x138#64)
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 28 := by
    simp [s9, cpuPut, cpuAdvance, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs9_17 : s9.reg 17#5 = BitVec.ofNat 64 (balancesOffset .mainnet) := by
    dsimp only [s9]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs8_17]; simp [balancesOffset]
  have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s9]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs8_1] <;> decide
  have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s9]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs8_2] <;> decide
  have hs9_10 : s9.reg 10#5 = addr a.state := by
    dsimp only [s9]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs8_10] <;> decide
  have hs9_12 : s9.reg 12#5 = addr a.delta := by
    dsimp only [s9]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs8_12] <;> decide
  have hs9_13 : s9.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s9]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs8_13] <;> decide
  have hs9_15 : s9.reg 15#5 = BitVec.ofNat 64 (balancesCount m a) := by
    dsimp only [s9]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs8_15] <;> decide
  have hs9_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    dsimp only [s9]; rw [cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs8_pr r hr hr2
  -- Step 9 (0x1c): c.add a7, a0
  obtain ⟨m10, hs9, hb10, hv10⟩ := step_c_add m9 s9 e.base 28 (by decide) (by decide)
    0x98aa#16 ((half_linked_pre .mainnet hi20 lo12 28 (by decide)).trans (by decide)) (by decide)
    17#5 10#5 iCaddA7 rfl (dec_iCaddA7 m9 hb9.bare) hb9 hv9 hs2_pl hImgRead' hs9_pc (fun _ => by decide)
  let s10 := cpuPut (cpuAdvance s9 2) 17#5 (s9.reg 17#5 + s9.reg 10#5)
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 30 := by
    simp [s10, cpuPut, cpuAdvance, hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs10_17 : s10.reg 17#5 = addr (a.state + balancesOffset .mainnet) := by
    dsimp only [s10]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs9_17, hs9_10]
    simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add]; congr 1; omega
  have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s10]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs9_1] <;> decide
  have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s10]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs9_2] <;> decide
  have hs10_10 : s10.reg 10#5 = addr a.state := by
    dsimp only [s10]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs9_10] <;> decide
  have hs10_12 : s10.reg 12#5 = addr a.delta := by
    dsimp only [s10]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs9_12] <;> decide
  have hs10_13 : s10.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s10]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs9_13] <;> decide
  have hs10_15 : s10.reg 15#5 = BitVec.ofNat 64 (balancesCount m a) := by
    dsimp only [s10]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs9_15] <;> decide
  have hs10_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    dsimp only [s10]; rw [cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs9_pr r hr hr2
  -- Step 10 (0x1e): ld a4, 0(a7)
  obtain ⟨m11, hs10, hb11, hv11⟩ := step_load_base m10 s10 e.base 30 (by decide) (by decide)
    0x0008b703#32 ((word_linked_pre .mainnet hi20 lo12 30 (by decide)).trans (by decide)) (by decide)
    17#5 14#5 (a.state + balancesOffset .mainnet) iLdOff rfl (dec_iLdOff m10 hb10.bare)
    hb10 hv10 hs2_pl hImgRead' hs10_pc hs10_17 hBoFit hBoAl hBoWin hBoSpan
  let s11 := cpuPut (cpuAdvance s10 4) 14#5 (read64Mem s10.mem (s10.reg 17#5))
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
    rw [hp]; simp [s11, cpuPut, cpuAdvance, hs10_pc, tailOff, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs7_mem : s7.mem = s6.mem := by simp [s7, cpuPut, cpuAdvance]
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq]; simp [cpuPut, cpuAdvance]
  have hs9_mem : s9.mem = s8.mem := by simp [s9, cpuPut, cpuAdvance]
  have hs10_mem : s10.mem = s2.mem := by simp [s10, cpuPut, cpuAdvance]; rw [hs9_mem, hs8_mem, hs7_mem, hs6_mem]
  have hs11_14 : s11.reg 14#5 = BitVec.ofNat 64 (balancesPartOffset m a) := by
    dsimp only [s11]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs10_17,
      read64Mem_eq_ofNat_u64At s10.mem (a.state + balancesOffset .mainnet) hBoFit]
    unfold balancesPartOffset; rw [hp, hs10_mem]
    rw [u64At_eq_of_agree s2.mem m (a.state + balancesOffset .mainnet) (fun j hj =>
      hs2_not_stk_mem _ (fun hs => (hAdm.stackApart _ hs).2.1 (Or.inl (hp ▸ within_of_le_add (by omega) (by rw [hp, hbo, hbm]; omega) hStateFit hj))))]
  have hs11_1 : s11.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s11]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs10_1] <;> decide
  have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s11]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs10_2] <;> decide
  have hs11_10 : s11.reg 10#5 = addr a.state := by
    dsimp only [s11]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs10_10] <;> decide
  have hs11_12 : s11.reg 12#5 = addr a.delta := by
    dsimp only [s11]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs10_12] <;> decide
  have hs11_13 : s11.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s11]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs10_13] <;> decide
  have hs11_15 : s11.reg 15#5 = BitVec.ofNat 64 (balancesCount m a) := by
    dsimp only [s11]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs10_15] <;> decide
  have hs11_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
    dsimp only [s11]; rw [cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs10_pr r hr hr2
  have hs11_mem : s11.mem = store64Mem m (e.cpu.reg 2#5 - 16#64) (e.cpu.reg 1#5) := hs2_mem
  let evsP : List Event :=
    [mkEvent e.cpu iCaddi16spNeg, mkEvent s1 iCsdspRa, mkEvent s2 iCldIdx,
     mkEvent s3 imLui80, mkEvent s4 iAddi140, mkEvent s5 iCaddA7,
     mkEvent s6 iLdCnt, mkEvent s7 imLui80, mkEvent s8 iAddi138,
     mkEvent s9 iCaddA7, mkEvent s10 iLdOff]
  have hda1 : dataAccessesAt s1 iCsdspRa = [⟨true, e.cpu.reg 2#5 - 16#64, 8⟩] := by
    simp [dataAccessesAt, hs1_2]
  have hda2 : dataAccessesAt s2 iCldIdx = [⟨false, addr a.index, 8⟩] := by
    simp [dataAccessesAt, hs2_11]
  have hda6 : dataAccessesAt s6 iLdCnt = [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩] := by
    rw [hp]; simp [dataAccessesAt, hs6_17]
  have hda10 : dataAccessesAt s10 iLdOff = [⟨false, addr (a.state + balancesOffset a.preset), 8⟩] := by
    rw [hp]; simp [dataAccessesAt, hs10_17]
  have hSpFilt :
      (DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 16#64, 8⟩).filter (pubFilter e) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hs : Contract.stack e (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) := by
      unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]; have hw := sp_sub_16_within hSpRam' hj; unfold Within at hw; omega
    simp [pubFilter, hs]
  refine ⟨m11, s11, evsP, hb11, hv11, hs11_pc, hs11_1, hs11_2, hs11_10, hs11_12, hs11_13,
    hs11_14, hs11_15, hs11_pr, hs11_mem, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro ev hev
    simp only [evsP, mkEvent, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; rfl
    · right; exact hs1_2
    · right; exact hs2_2
    · right; exact hs3_2
    · right; exact hs4_2
    · right; exact hs5_2
    · right; exact hs6_2
    · right; exact hs7_2
    · right; exact hs8_2
    · right; exact hs9_2
    · right; exact hs10_2
  · intro ev hev
    simp only [evsP, mkEvent, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [evsP, dataBytes_eq_filter, mkEvent, dataAccessesAt, hs1_2, hs2_11, hs6_17, hs10_17, hp,
      List.filter_append, List.append_assoc]; rfl
  · have hSpFilt' :
      (DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 16#64, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) = [] := hSpFilt
    simp [evsP, dataBytes_eq_filter, mkEvent, dataAccessesAt, hs1_2, hSpFilt']
  · intro mEnd sEnd evTail hTail
    dsimp only [evsP]; simp only [List.cons_append, List.nil_append]
    exact
      .step (s1 := s1) rfl rfl hs0 rfl hv1'
      (.step (s1 := s2) rfl rfl hs1 rfl hv2
      (.step (s1 := s3) rfl rfl hs2 rfl hv3
      (.step (s1 := s4) rfl rfl hs3 rfl hv4
      (.step (s1 := s5) rfl rfl hs4 rfl hv5
      (.step (s1 := s6) rfl rfl hs5 rfl hv6
      (.step (s1 := s7) rfl rfl hs6 rfl hv7
      (.step (s1 := s8) rfl rfl hs7 rfl hv8
      (.step (s1 := s9) rfl rfl hs8 rfl hv9
      (.step (s1 := s10) rfl rfl hs9 rfl hv10
      (.step (s1 := s11) rfl rfl hs10 rfl hv11 hTail))))))))))

private theorem eval_prefix_minimal (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hp : a.preset = .minimal) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hEnt : entry m a)
    (hCR : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hBoard : ScalarBoard e.sail) (hAgree : StateAgrees e.canRead e.sail e.cpu)
    (hImgRead : ∀ q, Within e.base.toNat (presetTextBytes a.preset) q → e.canRead q 1 = true)
    (hPlaced : CodePlaced (presetTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base e.cpu.mem)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hText : e.textBytes = presetTextBytes a.preset)
    (hEntryOff : e.entryOffset = 0) :
    ∃ m11 s11 evsP,
      ScalarBoard m11 ∧ StateAgrees e.canRead m11 s11 ∧
      s11.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) ∧
      s11.reg 1#5 = e.cpu.reg 1#5 ∧
      s11.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      s11.reg 10#5 = addr a.state ∧
      s11.reg 12#5 = addr a.delta ∧
      s11.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) ∧
      s11.reg 14#5 = BitVec.ofNat 64 (balancesPartOffset m a) ∧
      s11.reg 15#5 = BitVec.ofNat 64 (balancesCount m a) ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      s11.mem = store64Mem m (e.cpu.reg 2#5 - 16#64) (e.cpu.reg 1#5) ∧
      (∀ ev ∈ evsP, ev.sp = e.cpu.reg 2#5 ∨ ev.sp = e.cpu.reg 2#5 - 16#64) ∧
      (∀ ev ∈ evsP, ev.target = none) ∧
      dataBytes e false evsP =
        (DataAccess.addresses ⟨false, addr a.index, 8⟩).filter (pubFilter e) ++
        (DataAccess.addresses ⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩).filter (pubFilter e) ++
        (DataAccess.addresses ⟨false, addr (a.state + balancesOffset a.preset), 8⟩).filter (pubFilter e) ∧
      dataBytes e true evsP = [] ∧
      evsP.length = 11 ∧
      ∀ {mEnd sEnd evTail},
        SailDWalk e.canRead 0 m11 s11 mEnd sEnd evTail →
        SailDWalk e.canRead 0 e.sail e.cpu mEnd sEnd (evsP ++ evTail) := by
  have hImgRead' : ∀ q, Within e.base.toNat 56 q → e.canRead q 1 = true := by
    simpa [hp, presetTextBytes] using hImgRead
  have hPlaced' : CodePlaced 56 (linkedByte .minimal hi20 lo12) e.base e.cpu.mem := by
    simpa [hp, presetTextBytes] using hPlaced
  have hText' : e.textBytes = 56 := by
    simpa [hp, presetTextBytes] using hText
  have hMem := hAdm.memory
  have hPc : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hEntryOff]
  have hA0 : e.cpu.reg 10#5 = addr a.state :=
    hAdm.argRegs 0 (by simp [show (argsList a).length = 3 from rfl])
  have hA1 : e.cpu.reg 11#5 = addr a.index :=
    hAdm.argRegs 1 (by simp [show (argsList a).length = 3 from rfl])
  have hA2 : e.cpu.reg 12#5 = addr a.delta :=
    hAdm.argRegs 2 (by simp [show (argsList a).length = 3 from rfl])
  have hSp16 := hAdm.spAligned
  have hBound : e.bound = 16 := hAdm.stackBound
  have hSpRam := hAdm.stackRAM
  have hSpRam' : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := hSpRam
  have hSpSub_al := sp_sub_16_mod8 hSp16 (by omega)
  have hSpSub_nat := sp_sub_16_toNat (sp := e.cpu.reg 2#5) (by omega)
  have hSpSub_fit8 : (e.cpu.reg 2#5 - 16#64).toNat + 8 ≤ 2 ^ 64 := by rw [hSpSub_nat]; omega
  have hSpSub_win : RAMWindow (e.cpu.reg 2#5 - 16#64) 8 := by
    have h0 := hCR _ (hAdm.stackPerm (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 0) (by
      unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]
      have hw := sp_sub_16_within hSpRam' (j := 0) (by omega)
      unfold Within at hw; omega)).1
    have h7 := hCR _ (hAdm.stackPerm (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 7) (by
      unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]
      have hw := sp_sub_16_within hSpRam' (j := 7) (by omega)
      unfold Within at hw; omega)).1
    have h7nat : (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 7).toNat = (e.cpu.reg 2#5).toNat - 16 + 7 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hSpSub_nat, Nat.mod_eq_of_lt (by omega)]
    have h0' : RAMWindow (e.cpu.reg 2#5 - 16#64) 1 := by simpa using h0
    unfold RAMWindow at h0' h7 ⊢
    rw [h7nat] at h7
    exact ⟨h0'.1, by rw [hSpSub_nat]; omega⟩
  have hIdxFit := hEnt.2.2.2.2.2.2.1
  have hIdxAl := hEnt.2.2.2.2.2.1
  have hIdxPerm : ∀ j < 8, e.canRead (addr a.index + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hAdm.readPerm _ (Or.inr (Or.inr (Or.inl (within_of_add hIdxFit hj))))
  have hIdxWin := ramWindow_of_canRead8 e.canRead hCR hIdxFit hIdxPerm
  have hIdxSpan := canReadSpan_of hIdxPerm
  have hStateFit := hEnt.2.1
  have hbo : balancesOffset .minimal = 0x1138 := rfl
  have hbm : beaconStateMinBytes .minimal = 0x1be8 := rfl
  have hbm' : beaconStateMinBytes a.preset = 0x1be8 := by rw [hp]; rfl
  have hOffFits := balancesOffset_fits .minimal
  have hCntFit : Fits (a.state + balancesOffset .minimal + 8) 8 := by unfold Fits at hStateFit ⊢; rw [hbm'] at hStateFit; rw [hbo]; omega
  have hCntAl : (a.state + balancesOffset .minimal + 8) % 8 = 0 := by
    have := hEnt.1; rw [hbo]; omega
  have hCntPerm : ∀ j < 8, e.canRead (addr (a.state + balancesOffset .minimal + 8) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.readPerm _ (Or.inl (hp ▸ within_of_le_add (by omega) (by rw [hp, hbo, hbm]; omega) hStateFit hj))
  have hCntWin := ramWindow_of_canRead8 e.canRead hCR hCntFit hCntPerm
  have hCntSpan := canReadSpan_of hCntPerm
  have hBoFit : Fits (a.state + balancesOffset .minimal) 8 := by unfold Fits at hStateFit ⊢; rw [hbm'] at hStateFit; rw [hbo]; omega
  have hBoAl : (a.state + balancesOffset .minimal) % 8 = 0 := by
    have := hEnt.1; rw [hbo]; omega
  have hBoPerm : ∀ j < 8, e.canRead (addr (a.state + balancesOffset .minimal) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.readPerm _ (Or.inl (hp ▸ within_of_le_add (by omega) (by rw [hp, hbo, hbm]; omega) hStateFit hj))
  have hBoWin := ramWindow_of_canRead8 e.canRead hCR hBoFit hBoPerm
  have hBoSpan := canReadSpan_of hBoPerm
  -- Step 0 (0x00): c.addi16sp sp, -16
  obtain ⟨m1, hs0, hb1, hv1⟩ := step_c_addi16sp e.sail e.cpu e.base 0 (by decide) (by decide)
    0x1141#16 ((half_linked_pre .minimal hi20 lo12 0 (by decide)).trans (by decide)) (by decide)
    0x30#6 (by decide) iCaddi16spNeg rfl (dec_iCaddi16spNeg e.sail hBoard.bare)
    hBoard hAgree hPlaced' hImgRead' hPc (fun _ => by decide)
  let s1 := cpuStep e.cpu iCaddi16spNeg
  have hs1_eq : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) := rfl
  have hv1' : StateAgrees e.canRead m1 s1 := hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    simp [s1, cpuStep, cpuPut, cpuAdvance, hPc]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs1_eq, cpuPut_reg_eq]; rotate_left; { decide }
    rw [BitVec.sub_eq_add_neg]; rfl
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuPut_reg_ne, cpuAdvance_reg] <;> decide
  have hs1_10 : s1.reg 10#5 = addr a.state := by
    rw [hs1_eq, cpuPut_reg_ne, cpuAdvance_reg, hA0] <;> decide
  have hs1_11 : s1.reg 11#5 = addr a.index := by
    rw [hs1_eq, cpuPut_reg_ne, cpuAdvance_reg, hA1] <;> decide
  have hs1_12 : s1.reg 12#5 = addr a.delta := by
    rw [hs1_eq, cpuPut_reg_ne, cpuAdvance_reg, hA2] <;> decide
  have hs1_mem : s1.mem = m := funext hMem
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have hne2 := lp64d_preserved_ne_2 hr hr2
    have ⟨h0, _, _, _, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs1_eq, cpuPut_reg_ne _ h0 hne2]; rfl
  -- Step 1 (0x02): c.sdsp ra, 0(sp)
  obtain ⟨m2, hs1, hb2, hv2⟩ := step_c_sdsp m1 s1 e.base 2 (by decide) (by decide)
    0xe006#16 ((half_linked_pre .minimal hi20 lo12 2 (by decide)).trans (by decide)) (by decide)
    (dec_iCsdspRa m1 hb1.bare) hb1 hv1' hPlaced' hImgRead' hs1_pc
    (fun hal => absurd hal (by rw [hs1_pc, pc_align4_false hPlaced'.2.1 (by decide) hPlaced'.1 (by decide)]; decide))
    (hs1_2 ▸ hSpSub_win) (hs1_2 ▸ hSpSub_al)
  let s2 := cpuStep s1 iCsdspRa
  have hs2_eq : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5) (s1.reg 1#5) } := rfl
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
    simp [s2, cpuStep, cpuAdvance, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = store64Mem m (e.cpu.reg 2#5 - 16#64) (e.cpu.reg 1#5) := by
    rw [hs2_eq]; dsimp only [cpuAdvance]; rw [hs1_mem, hs1_2, hs1_1]
  have hs2_pl : CodePlaced 56 (linkedByte .minimal hi20 lo12) e.base s2.mem := by
    refine ⟨hPlaced'.1, hPlaced'.2.1, fun i hi => ?_⟩
    rw [hs2_mem]
    have hnw : ¬Within (e.cpu.reg 2#5 - 16#64).toNat 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      have hs : Contract.stack e (e.base + BitVec.ofNat 64 i) := by
        unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]; unfold Within at hw; rw [hSpSub_nat] at hw; omega
      exact (hAdm.stackApart _ hs).1 (by
        change Within e.base.toNat e.textBytes _; rw [hText']; exact within_base_add hPlaced'.1.noWrap hi)
    rw [store64Mem_outside_addr m _ _ hSpSub_fit8 _ hnw, ← hMem]; exact hPlaced'.2.2 i hi
  have hs2_not_stk_mem : ∀ p, ¬Contract.stack e p → s2.mem p = m p := by
    intro p hns
    rw [hs2_mem]
    apply store64Mem_outside_addr m _ _ hSpSub_fit8
    intro hw; apply hns; unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]; unfold Within at hw; rw [hSpSub_nat] at hw; omega
  have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := hs1_1
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 - 16#64 := hs1_2
  have hs2_10 : s2.reg 10#5 = addr a.state := hs1_10
  have hs2_11 : s2.reg 11#5 = addr a.index := hs1_11
  have hs2_12 : s2.reg 12#5 = addr a.delta := hs1_12
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := hs1_pr
  -- Step 2 (0x04): c.ld a3, 0(a1)
  obtain ⟨m3, hs2, hb3, hv3⟩ := step_c_ld m2 s2 e.base 4 (by decide) (by decide)
    0x6194#16 ((half_linked_pre .minimal hi20 lo12 4 (by decide)).trans (by decide)) (by decide)
    (.Cregidx 3#3) (.Cregidx 5#3) 11#5 13#5 rfl rfl a.index iCldIdx rfl
    (dec_iCldIdx m2 hb2.bare) hb2 hv2 hs2_pl hImgRead' hs2_pc (fun _ => by decide)
    hs2_11 hIdxFit hIdxAl hIdxWin hIdxSpan
  let s3 := cpuPut (cpuAdvance s2 2) 13#5 (read64Mem s2.mem (s2.reg 11#5))
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by
    simp [s3, cpuPut, cpuAdvance, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s3]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs2_11, read64Mem_eq_ofNat_u64At s2.mem a.index hIdxFit,
      u64At_eq_of_agree s2.mem m a.index (fun j hj => hs2_not_stk_mem _ (fun hs => (hAdm.stackApart _ hs).2.1 (Or.inr (Or.inr (Or.inl (within_of_add hIdxFit hj))))))]
  have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s3]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs2_1] <;> decide
  have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s3]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs2_2] <;> decide
  have hs3_10 : s3.reg 10#5 = addr a.state := by
    dsimp only [s3]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs2_10] <;> decide
  have hs3_12 : s3.reg 12#5 = addr a.delta := by
    dsimp only [s3]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs2_12] <;> decide
  have hs3_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
    dsimp only [s3]; rw [cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs2_pr r hr hr2
  -- Step 3 (0x06): c.lui a7, 1
  obtain ⟨m4, hs3, hb4, hv4⟩ := step_c_lui1 m3 s3 e.base 6 (by decide) (by decide)
    ((half_linked_pre .minimal hi20 lo12 6 (by decide)).trans (by decide))
    hb3 hv3 hs2_pl hImgRead' hs3_pc
    (fun hal => absurd hal (by rw [hs3_pc, pc_align4_false hPlaced'.2.1 (by decide) hPlaced'.1 (by decide)]; decide))
  let s4 := cpuStep s3 inClui1
  have hs4_eq : s4 = cpuPut (cpuAdvance s3 2) 17#5 0x1000#64 := rfl
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 8 := by
    simp [s4, cpuStep, cpuPut, cpuAdvance, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_17 : s4.reg 17#5 = 0x1000#64 := by rw [hs4_eq, cpuPut_reg_eq]; decide
  have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_eq, cpuPut_reg_ne, cpuAdvance_reg, hs3_1] <;> decide
  have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs4_eq, cpuPut_reg_ne, cpuAdvance_reg, hs3_2] <;> decide
  have hs4_10 : s4.reg 10#5 = addr a.state := by
    rw [hs4_eq, cpuPut_reg_ne, cpuAdvance_reg, hs3_10] <;> decide
  have hs4_12 : s4.reg 12#5 = addr a.delta := by
    rw [hs4_eq, cpuPut_reg_ne, cpuAdvance_reg, hs3_12] <;> decide
  have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs4_eq, cpuPut_reg_ne, cpuAdvance_reg, hs3_13] <;> decide
  have hs4_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    rw [hs4_eq, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs3_pr r hr hr2
  -- Step 4 (0x08): addi a7, a7, 0x140
  obtain ⟨m5, hs4, hb5, hv5⟩ := step_addi17 m4 s4 e.base 8 (by decide) (by decide)
    0x14088893#32 ((word_linked_pre .minimal hi20 lo12 8 (by decide)).trans (by decide)) (by decide)
    0x140#12 0x140#64 rfl iAddi140 rfl (dec_iAddi140 m4 hb4.bare) hb4 hv4 hs2_pl hImgRead' hs4_pc
  let s5 := cpuPut (cpuAdvance s4 4) 17#5 (s4.reg 17#5 + 0x140#64)
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 12 := by
    simp [s5, cpuPut, cpuAdvance, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5_17 : s5.reg 17#5 = BitVec.ofNat 64 (balancesOffset .minimal + 8) := by
    dsimp only [s5]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs4_17]; simp [balancesOffset]
  have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s5]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs4_1] <;> decide
  have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s5]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs4_2] <;> decide
  have hs5_10 : s5.reg 10#5 = addr a.state := by
    dsimp only [s5]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs4_10] <;> decide
  have hs5_12 : s5.reg 12#5 = addr a.delta := by
    dsimp only [s5]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs4_12] <;> decide
  have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s5]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs4_13] <;> decide
  have hs5_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    dsimp only [s5]; rw [cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs4_pr r hr hr2
  -- Step 5 (0x0c): c.add a7, a0
  obtain ⟨m6, hs5, hb6, hv6⟩ := step_c_add m5 s5 e.base 12 (by decide) (by decide)
    0x98aa#16 ((half_linked_pre .minimal hi20 lo12 12 (by decide)).trans (by decide)) (by decide)
    17#5 10#5 iCaddA7 rfl (dec_iCaddA7 m5 hb5.bare) hb5 hv5 hs2_pl hImgRead' hs5_pc (fun _ => by decide)
  let s6 := cpuPut (cpuAdvance s5 2) 17#5 (s5.reg 17#5 + s5.reg 10#5)
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 14 := by
    simp [s6, cpuPut, cpuAdvance, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs6_17 : s6.reg 17#5 = addr (a.state + balancesOffset .minimal + 8) := by
    dsimp only [s6]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs5_17, hs5_10]
    simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add]; congr 1; omega
  have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s6]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs5_1] <;> decide
  have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s6]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs5_2] <;> decide
  have hs6_10 : s6.reg 10#5 = addr a.state := by
    dsimp only [s6]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs5_10] <;> decide
  have hs6_12 : s6.reg 12#5 = addr a.delta := by
    dsimp only [s6]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs5_12] <;> decide
  have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s6]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs5_13] <;> decide
  have hs6_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    dsimp only [s6]; rw [cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs5_pr r hr hr2
  -- Step 6 (0x0e): ld a5, 0(a7)
  obtain ⟨m7, hs6, hb7, hv7⟩ := step_load_base m6 s6 e.base 14 (by decide) (by decide)
    0x0008b783#32 ((word_linked_pre .minimal hi20 lo12 14 (by decide)).trans (by decide)) (by decide)
    17#5 15#5 (a.state + balancesOffset .minimal + 8) iLdCnt rfl (dec_iLdCnt m6 hb6.bare)
    hb6 hv6 hs2_pl hImgRead' hs6_pc hs6_17 hCntFit hCntAl hCntWin hCntSpan
  let s7 := cpuPut (cpuAdvance s6 4) 15#5 (read64Mem s6.mem (s6.reg 17#5))
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 18 := by
    simp [s7, cpuPut, cpuAdvance, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_mem : s3.mem = s2.mem := by simp [s3, cpuPut, cpuAdvance]
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; simp [cpuPut, cpuAdvance]
  have hs5_mem : s5.mem = s4.mem := by simp [s5, cpuPut, cpuAdvance]
  have hs6_mem : s6.mem = s2.mem := by simp [s6, cpuPut, cpuAdvance]; rw [hs5_mem, hs4_mem, hs3_mem]
  have hs7_15 : s7.reg 15#5 = BitVec.ofNat 64 (balancesCount m a) := by
    dsimp only [s7]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs6_17,
      read64Mem_eq_ofNat_u64At s6.mem (a.state + balancesOffset .minimal + 8) hCntFit]
    unfold balancesCount; rw [hp, hs6_mem]
    rw [u64At_eq_of_agree s2.mem m (a.state + balancesOffset .minimal + 8) (fun j hj =>
      hs2_not_stk_mem _ (fun hs => (hAdm.stackApart _ hs).2.1 (Or.inl (hp ▸ within_of_le_add (by omega) (by rw [hp, hbo, hbm]; omega) hStateFit hj))))]
  have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s7]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs6_1] <;> decide
  have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s7]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs6_2] <;> decide
  have hs7_10 : s7.reg 10#5 = addr a.state := by
    dsimp only [s7]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs6_10] <;> decide
  have hs7_12 : s7.reg 12#5 = addr a.delta := by
    dsimp only [s7]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs6_12] <;> decide
  have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s7]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs6_13] <;> decide
  have hs7_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, hne15, _⟩ := lp64d_preserved_ne hr
    dsimp only [s7]; rw [cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs6_pr r hr hr2
  -- Step 7 (0x12): c.lui a7, 1
  obtain ⟨m8, hs7, hb8, hv8⟩ := step_c_lui1 m7 s7 e.base 18 (by decide) (by decide)
    ((half_linked_pre .minimal hi20 lo12 18 (by decide)).trans (by decide))
    hb7 hv7 hs2_pl hImgRead' hs7_pc
    (fun hal => absurd hal (by rw [hs7_pc, pc_align4_false hPlaced'.2.1 (by decide) hPlaced'.1 (by decide)]; decide))
  let s8 := cpuStep s7 inClui1
  have hs8_eq : s8 = cpuPut (cpuAdvance s7 2) 17#5 0x1000#64 := rfl
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 20 := by
    simp [s8, cpuStep, cpuPut, cpuAdvance, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs8_17 : s8.reg 17#5 = 0x1000#64 := by rw [hs8_eq, cpuPut_reg_eq]; decide
  have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs8_eq, cpuPut_reg_ne, cpuAdvance_reg, hs7_1] <;> decide
  have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs8_eq, cpuPut_reg_ne, cpuAdvance_reg, hs7_2] <;> decide
  have hs8_10 : s8.reg 10#5 = addr a.state := by
    rw [hs8_eq, cpuPut_reg_ne, cpuAdvance_reg, hs7_10] <;> decide
  have hs8_12 : s8.reg 12#5 = addr a.delta := by
    rw [hs8_eq, cpuPut_reg_ne, cpuAdvance_reg, hs7_12] <;> decide
  have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs8_eq, cpuPut_reg_ne, cpuAdvance_reg, hs7_13] <;> decide
  have hs8_15 : s8.reg 15#5 = BitVec.ofNat 64 (balancesCount m a) := by
    rw [hs8_eq, cpuPut_reg_ne, cpuAdvance_reg, hs7_15] <;> decide
  have hs8_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    rw [hs8_eq, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs7_pr r hr hr2
  -- Step 8 (0x14): addi a7, a7, 0x138
  obtain ⟨m9, hs8, hb9, hv9⟩ := step_addi17 m8 s8 e.base 20 (by decide) (by decide)
    0x13888893#32 ((word_linked_pre .minimal hi20 lo12 20 (by decide)).trans (by decide)) (by decide)
    0x138#12 0x138#64 rfl iAddi138 rfl (dec_iAddi138 m8 hb8.bare) hb8 hv8 hs2_pl hImgRead' hs8_pc
  let s9 := cpuPut (cpuAdvance s8 4) 17#5 (s8.reg 17#5 + 0x138#64)
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 24 := by
    simp [s9, cpuPut, cpuAdvance, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs9_17 : s9.reg 17#5 = BitVec.ofNat 64 (balancesOffset .minimal) := by
    dsimp only [s9]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs8_17]; simp [balancesOffset]
  have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s9]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs8_1] <;> decide
  have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s9]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs8_2] <;> decide
  have hs9_10 : s9.reg 10#5 = addr a.state := by
    dsimp only [s9]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs8_10] <;> decide
  have hs9_12 : s9.reg 12#5 = addr a.delta := by
    dsimp only [s9]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs8_12] <;> decide
  have hs9_13 : s9.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s9]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs8_13] <;> decide
  have hs9_15 : s9.reg 15#5 = BitVec.ofNat 64 (balancesCount m a) := by
    dsimp only [s9]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs8_15] <;> decide
  have hs9_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    dsimp only [s9]; rw [cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs8_pr r hr hr2
  -- Step 9 (0x18): c.add a7, a0
  obtain ⟨m10, hs9, hb10, hv10⟩ := step_c_add m9 s9 e.base 24 (by decide) (by decide)
    0x98aa#16 ((half_linked_pre .minimal hi20 lo12 24 (by decide)).trans (by decide)) (by decide)
    17#5 10#5 iCaddA7 rfl (dec_iCaddA7 m9 hb9.bare) hb9 hv9 hs2_pl hImgRead' hs9_pc (fun _ => by decide)
  let s10 := cpuPut (cpuAdvance s9 2) 17#5 (s9.reg 17#5 + s9.reg 10#5)
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 26 := by
    simp [s10, cpuPut, cpuAdvance, hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs10_17 : s10.reg 17#5 = addr (a.state + balancesOffset .minimal) := by
    dsimp only [s10]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs9_17, hs9_10]
    simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add]; congr 1; omega
  have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s10]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs9_1] <;> decide
  have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s10]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs9_2] <;> decide
  have hs10_10 : s10.reg 10#5 = addr a.state := by
    dsimp only [s10]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs9_10] <;> decide
  have hs10_12 : s10.reg 12#5 = addr a.delta := by
    dsimp only [s10]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs9_12] <;> decide
  have hs10_13 : s10.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s10]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs9_13] <;> decide
  have hs10_15 : s10.reg 15#5 = BitVec.ofNat 64 (balancesCount m a) := by
    dsimp only [s10]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs9_15] <;> decide
  have hs10_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, _, _, hne17⟩ := lp64d_preserved_ne hr
    dsimp only [s10]; rw [cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]; exact hs9_pr r hr hr2
  -- Step 10 (0x1a): ld a4, 0(a7)
  obtain ⟨m11, hs10, hb11, hv11⟩ := step_load_base m10 s10 e.base 26 (by decide) (by decide)
    0x0008b703#32 ((word_linked_pre .minimal hi20 lo12 26 (by decide)).trans (by decide)) (by decide)
    17#5 14#5 (a.state + balancesOffset .minimal) iLdOff rfl (dec_iLdOff m10 hb10.bare)
    hb10 hv10 hs2_pl hImgRead' hs10_pc hs10_17 hBoFit hBoAl hBoWin hBoSpan
  let s11 := cpuPut (cpuAdvance s10 4) 14#5 (read64Mem s10.mem (s10.reg 17#5))
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
    rw [hp]; simp [s11, cpuPut, cpuAdvance, hs10_pc, tailOff, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs7_mem : s7.mem = s6.mem := by simp [s7, cpuPut, cpuAdvance]
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq]; simp [cpuPut, cpuAdvance]
  have hs9_mem : s9.mem = s8.mem := by simp [s9, cpuPut, cpuAdvance]
  have hs10_mem : s10.mem = s2.mem := by simp [s10, cpuPut, cpuAdvance]; rw [hs9_mem, hs8_mem, hs7_mem, hs6_mem]
  have hs11_14 : s11.reg 14#5 = BitVec.ofNat 64 (balancesPartOffset m a) := by
    dsimp only [s11]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs10_17,
      read64Mem_eq_ofNat_u64At s10.mem (a.state + balancesOffset .minimal) hBoFit]
    unfold balancesPartOffset; rw [hp, hs10_mem]
    rw [u64At_eq_of_agree s2.mem m (a.state + balancesOffset .minimal) (fun j hj =>
      hs2_not_stk_mem _ (fun hs => (hAdm.stackApart _ hs).2.1 (Or.inl (hp ▸ within_of_le_add (by omega) (by rw [hp, hbo, hbm]; omega) hStateFit hj))))]
  have hs11_1 : s11.reg 1#5 = e.cpu.reg 1#5 := by
    dsimp only [s11]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs10_1] <;> decide
  have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s11]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs10_2] <;> decide
  have hs11_10 : s11.reg 10#5 = addr a.state := by
    dsimp only [s11]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs10_10] <;> decide
  have hs11_12 : s11.reg 12#5 = addr a.delta := by
    dsimp only [s11]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs10_12] <;> decide
  have hs11_13 : s11.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s11]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs10_13] <;> decide
  have hs11_15 : s11.reg 15#5 = BitVec.ofNat 64 (balancesCount m a) := by
    dsimp only [s11]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs10_15] <;> decide
  have hs11_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
    dsimp only [s11]; rw [cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs10_pr r hr hr2
  have hs11_mem : s11.mem = store64Mem m (e.cpu.reg 2#5 - 16#64) (e.cpu.reg 1#5) := hs2_mem
  let evsP : List Event :=
    [mkEvent e.cpu iCaddi16spNeg, mkEvent s1 iCsdspRa, mkEvent s2 iCldIdx,
     mkEvent s3 inClui1, mkEvent s4 iAddi140, mkEvent s5 iCaddA7,
     mkEvent s6 iLdCnt, mkEvent s7 inClui1, mkEvent s8 iAddi138,
     mkEvent s9 iCaddA7, mkEvent s10 iLdOff]
  have hda1 : dataAccessesAt s1 iCsdspRa = [⟨true, e.cpu.reg 2#5 - 16#64, 8⟩] := by
    simp [dataAccessesAt, hs1_2]
  have hda2 : dataAccessesAt s2 iCldIdx = [⟨false, addr a.index, 8⟩] := by
    simp [dataAccessesAt, hs2_11]
  have hda6 : dataAccessesAt s6 iLdCnt = [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩] := by
    rw [hp]; simp [dataAccessesAt, hs6_17]
  have hda10 : dataAccessesAt s10 iLdOff = [⟨false, addr (a.state + balancesOffset a.preset), 8⟩] := by
    rw [hp]; simp [dataAccessesAt, hs10_17]
  have hSpFilt :
      (DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 16#64, 8⟩).filter (pubFilter e) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hs : Contract.stack e (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) := by
      unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]; have hw := sp_sub_16_within hSpRam' hj; unfold Within at hw; omega
    simp [pubFilter, hs]
  refine ⟨m11, s11, evsP, hb11, hv11, hs11_pc, hs11_1, hs11_2, hs11_10, hs11_12, hs11_13,
    hs11_14, hs11_15, hs11_pr, hs11_mem, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro ev hev
    simp only [evsP, mkEvent, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; rfl
    · right; exact hs1_2
    · right; exact hs2_2
    · right; exact hs3_2
    · right; exact hs4_2
    · right; exact hs5_2
    · right; exact hs6_2
    · right; exact hs7_2
    · right; exact hs8_2
    · right; exact hs9_2
    · right; exact hs10_2
  · intro ev hev
    simp only [evsP, mkEvent, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [evsP, dataBytes_eq_filter, mkEvent, dataAccessesAt, hs1_2, hs2_11, hs6_17, hs10_17, hp,
      List.filter_append, List.append_assoc]; rfl
  · have hSpFilt' :
      (DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 16#64, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) = [] := hSpFilt
    simp [evsP, dataBytes_eq_filter, mkEvent, dataAccessesAt, hs1_2, hSpFilt']
  · intro mEnd sEnd evTail hTail
    dsimp only [evsP]; simp only [List.cons_append, List.nil_append]
    exact
      .step (s1 := s1) rfl rfl hs0 rfl hv1'
      (.step (s1 := s2) rfl rfl hs1 rfl hv2
      (.step (s1 := s3) rfl rfl hs2 rfl hv3
      (.step (s1 := s4) rfl rfl hs3 rfl hv4
      (.step (s1 := s5) rfl rfl hs4 rfl hv5
      (.step (s1 := s6) rfl rfl hs5 rfl hv6
      (.step (s1 := s7) rfl rfl hs6 rfl hv7
      (.step (s1 := s8) rfl rfl hs7 rfl hv8
      (.step (s1 := s9) rfl rfl hs8 rfl hv9
      (.step (s1 := s10) rfl rfl hs9 rfl hv10
      (.step (s1 := s11) rfl rfl hs10 rfl hv11 hTail))))))))))

private theorem eval_caller_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hEnt : entry m a)
    (hCR : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hBoard : ScalarBoard e.sail) (hAgree : StateAgrees e.canRead e.sail e.cpu)
    (hImgRead : ∀ q, Within e.base.toNat (presetTextBytes a.preset) q → e.canRead q 1 = true)
    (hPlaced : CodePlaced (presetTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base e.cpu.mem)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hText : e.textBytes = presetTextBytes a.preset)
    (hEntryOff : e.entryOffset = 0) :
    ∃ m11 s11 evsP,
      ScalarBoard m11 ∧ StateAgrees e.canRead m11 s11 ∧
      s11.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) ∧
      s11.reg 1#5 = e.cpu.reg 1#5 ∧
      s11.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      s11.reg 10#5 = addr a.state ∧
      s11.reg 12#5 = addr a.delta ∧
      s11.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) ∧
      s11.reg 14#5 = BitVec.ofNat 64 (balancesPartOffset m a) ∧
      s11.reg 15#5 = BitVec.ofNat 64 (balancesCount m a) ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      s11.mem = store64Mem m (e.cpu.reg 2#5 - 16#64) (e.cpu.reg 1#5) ∧
      (∀ ev ∈ evsP, ev.sp = e.cpu.reg 2#5 ∨ ev.sp = e.cpu.reg 2#5 - 16#64) ∧
      (∀ ev ∈ evsP, ev.target = none) ∧
      dataBytes e false evsP =
        (DataAccess.addresses ⟨false, addr a.index, 8⟩).filter (pubFilter e) ++
        (DataAccess.addresses ⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩).filter (pubFilter e) ++
        (DataAccess.addresses ⟨false, addr (a.state + balancesOffset a.preset), 8⟩).filter (pubFilter e) ∧
      dataBytes e true evsP = [] ∧
      evsP.length = 11 ∧
      ∀ {mEnd sEnd evTail},
        SailDWalk e.canRead 0 m11 s11 mEnd sEnd evTail →
        SailDWalk e.canRead 0 e.sail e.cpu mEnd sEnd (evsP ++ evTail) := by
  by_cases hp : a.preset = .mainnet
  · exact eval_prefix_mainnet e m a hp hi20 lo12 hEnt hCR hBoard hAgree hImgRead hPlaced hAdm hText hEntryOff
  · have hp' : a.preset = .minimal := by cases ha : a.preset <;> simp_all
    exact eval_prefix_minimal e m a hp' hi20 lo12 hEnt hCR hBoard hAgree hImgRead hPlaced hAdm hText hEntryOff

/-! ### Tail-Pre Execution (`tailOff a.preset` -> `calleeBase`, 7 instructions) -/

private theorem eval_tail_pre (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (m11 : SailMachine) (s11 : CPU)
    (hEnt : entry m a)
    (hBoard11 : ScalarBoard m11) (hAgree11 : StateAgrees e.canRead m11 s11)
    (hImgRead : ∀ q, Within e.base.toNat (presetTextBytes a.preset) q → e.canRead q 1 = true)
    (hBound : e.bound = 16)
    (hSpRam : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (hStackApartImg : ∀ p, Contract.stack e p → ¬Within e.base.toNat (presetTextBytes a.preset) p)
    (hBaseWin : RAMWindow e.base (presetTextBytes a.preset)) (hBase4 : e.base.toNat % 4 = 0)
    (hCode0 : ∀ i < presetTextBytes a.preset, m (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi20 lo12 i)
    (hTargetCalc : (e.base + BitVec.ofNat 64 (relocOff a.preset) + (hi20.signExtend 64 <<< 12)) + lo12.signExtend 64 = calleeBase)
    (hCallee4 : calleeBase.toNat % 4 = 0)
    (hCalleeName : e.calleeName calleeBase = "lantern_saturating_sub")
    (hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (tailOff a.preset))
    (hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 - 16#64)
    (hs11_10 : s11.reg 10#5 = addr a.state)
    (hs11_12 : s11.reg 12#5 = addr a.delta)
    (hs11_13 : s11.reg 13#5 = BitVec.ofNat 64 (u64At m a.index))
    (hs11_14 : s11.reg 14#5 = BitVec.ofNat 64 (balancesPartOffset m a))
    (hs11_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hs11_mem : s11.mem = store64Mem m (e.cpu.reg 2#5 - 16#64) (e.cpu.reg 1#5)) :
    ∃ m18 s18 evsTPre,
      ScalarBoard m18 ∧ StateAgrees e.canRead m18 s18 ∧
      s18.pc = calleeBase ∧
      s18.reg 1#5 = e.base + BitVec.ofNat 64 (tailOff a.preset + 20) ∧
      s18.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      s18.reg 10#5 = addr (targetBalanceAddr m a) ∧
      s18.reg 11#5 = addr a.delta ∧
      s18.reg 12#5 = addr (targetBalanceAddr m a) ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s18.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      s18.mem = store64Mem m (e.cpu.reg 2#5 - 16#64) (e.cpu.reg 1#5) ∧
      (∀ ev ∈ evsTPre, ev.sp = e.cpu.reg 2#5 - 16#64) ∧
      dataBytes e false evsTPre = [] ∧
      dataBytes e true evsTPre = [] ∧
      calls e evsTPre = ["lantern_saturating_sub"] ∧
      evsTPre.length = 7 ∧
      ∀ {mEnd sEnd evRest},
        SailDWalk e.canRead 1 m18 s18 mEnd sEnd evRest →
        SailDWalk e.canRead 0 m11 s11 mEnd sEnd (evsTPre ++ evRest) := by
  have hSpSub_nat := sp_sub_16_toNat (sp := e.cpu.reg 2#5) (by omega)
  have hSpSub_fit8 : (e.cpu.reg 2#5 - 16#64).toNat + 8 ≤ 2 ^ 64 := by rw [hSpSub_nat]; omega
  have hs11_pl : CodePlaced (presetTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base s11.mem := by
    refine ⟨hBaseWin, hBase4, fun i hi => ?_⟩
    rw [hs11_mem]
    have hnw : ¬Within (e.cpu.reg 2#5 - 16#64).toNat 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      apply hStackApartImg (e.base + BitVec.ofNat 64 i)
      · unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]; unfold Within at hw; rw [hSpSub_nat] at hw; omega
      · exact within_base_add hBaseWin.noWrap hi
    rw [store64Mem_outside_addr m _ _ hSpSub_fit8 _ hnw]
    exact hCode0 i hi
  have hTailMod2 : tailOff a.preset % 4 = 2 := by cases a.preset <;> decide
  have hRelocEq : tailOff a.preset + 12 = relocOff a.preset := by cases a.preset <;> decide
  have hTailLe : tailOff a.preset + 26 = presetTextBytes a.preset := by cases a.preset <;> decide
  -- +0 (2B): c.add a4, a0
  obtain ⟨m12, ht0, hb12, hv12⟩ := step_c_add m11 s11 e.base (tailOff a.preset)
    (by omega) (by cases a.preset <;> decide)
    0x972a#16 ((half_linked_pre a.preset hi20 lo12 (tailOff a.preset) (by cases a.preset <;> decide)).trans
      (by cases a.preset <;> decide))
    (by decide) 14#5 10#5 it0 rfl (dec_it0 m11 hBoard11.bare) hBoard11 hAgree11 hs11_pl hImgRead hs11_pc
    (fun hal => absurd hal (by rw [hs11_pc, pc_align4_false hBase4 hTailMod2 hBaseWin (by omega)]; decide))
  let s12 := cpuPut (cpuAdvance s11 2) 14#5 (s11.reg 14#5 + s11.reg 10#5)
  have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 2) := by
    simp [s12, cpuPut, cpuAdvance, hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs12_14 : s12.reg 14#5 = BitVec.ofNat 64 (a.state + balancesPartOffset m a) := by
    dsimp only [s12]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs11_14, hs11_10]
    simp only [addr, Lantern.Reference.addr, ← BitVec.ofNat_add, Nat.add_comm]
  have hs12_2 : s12.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s12]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs11_2] <;> decide
  have hs12_12 : s12.reg 12#5 = addr a.delta := by
    dsimp only [s12]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs11_12] <;> decide
  have hs12_13 : s12.reg 13#5 = BitVec.ofNat 64 (u64At m a.index) := by
    dsimp only [s12]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs11_13] <;> decide
  have hs12_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
    dsimp only [s12]; rw [cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs11_pr r hr hr2
  -- +2 (2B): c.slli a3, 3
  obtain ⟨m13, ht1, hb13, hv13⟩ := step_c_slli3 m12 s12 e.base (tailOff a.preset + 2)
    (by omega) (by cases a.preset <;> decide)
    ((half_linked_pre a.preset hi20 lo12 (tailOff a.preset + 2) (by cases a.preset <;> decide)).trans
      (by cases a.preset <;> decide))
    hb12 hv12 hs11_pl hImgRead hs12_pc (fun _ => by omega)
  let s13 := cpuStep s12 it1
  have hs13_eq : s13 = cpuPut (cpuAdvance s12 2) 13#5 (s12.reg 13#5 <<< 3) := rfl
  have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 4) := by
    simp [s13, cpuStep, cpuPut, cpuAdvance, hs12_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs13_13 : s13.reg 13#5 = BitVec.ofNat 64 (8 * u64At m a.index) := by
    rw [hs13_eq, cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs12_13]
    apply BitVec.eq_of_toNat_eq
    have hidx_lt : u64At m a.index < 2 ^ 64 := Lantern.Reference.DecreaseBalance.u64At_lt m a.index
    have h8_lt : 8 * u64At m a.index < 2 ^ 64 := by
      have hbalFit := hEnt.2.2.2.2.1; have hidx := hEnt.2.2.2.2.2.2.2.1; unfold Fits at hbalFit; omega
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt,
      Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 by decide, Nat.mul_comm,
      Nat.mod_eq_of_lt h8_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8_lt]
  have hs13_2 : s13.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs13_eq, cpuPut_reg_ne, cpuAdvance_reg, hs12_2] <;> decide
  have hs13_12 : s13.reg 12#5 = addr a.delta := by
    rw [hs13_eq, cpuPut_reg_ne, cpuAdvance_reg, hs12_12] <;> decide
  have hs13_14 : s13.reg 14#5 = BitVec.ofNat 64 (a.state + balancesPartOffset m a) := by
    rw [hs13_eq, cpuPut_reg_ne, cpuAdvance_reg, hs12_14] <;> decide
  have hs13_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs13_eq, cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]; exact hs12_pr r hr hr2
  -- +4 (4B): add a0, a4, a3
  obtain ⟨m14, ht2, hb14, hv14⟩ := step_rtype_add m13 s13 e.base (tailOff a.preset + 4)
    (by omega) (by cases a.preset <;> decide)
    ((word_linked_pre a.preset hi20 lo12 (tailOff a.preset + 4) (by cases a.preset <;> decide)).trans
      (by cases a.preset <;> decide))
    hb13 hv13 hs11_pl hImgRead hs13_pc
  let s14 := cpuStep s13 it2
  have hs14_eq : s14 = cpuPut (cpuAdvance s13 4) 10#5 (s13.reg 14#5 + s13.reg 13#5) := rfl
  have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 8) := by
    simp [s14, cpuStep, cpuPut, cpuAdvance, hs13_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs14_10 : s14.reg 10#5 = addr (targetBalanceAddr m a) := by
    rw [hs14_eq, cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs13_14, hs13_13]; simp only [addr, Lantern.Reference.addr, targetBalanceAddr, balanceAddr, ← BitVec.ofNat_add]
  have hs14_2 : s14.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs14_eq, cpuPut_reg_ne, cpuAdvance_reg, hs13_2] <;> decide
  have hs14_12 : s14.reg 12#5 = addr a.delta := by
    rw [hs14_eq, cpuPut_reg_ne, cpuAdvance_reg, hs13_12] <;> decide
  have hs14_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, hne10, _, _, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs14_eq, cpuPut_reg_ne _ h0 hne10, cpuAdvance_reg]; exact hs13_pr r hr hr2
  -- +8 (2B): c.mv a1, a2
  obtain ⟨m15, ht3, hb15, hv15⟩ := step_c_mv m14 s14 e.base (tailOff a.preset + 8)
    (by omega) (by cases a.preset <;> decide)
    0x85b2#16 ((half_linked_pre a.preset hi20 lo12 (tailOff a.preset + 8) (by cases a.preset <;> decide)).trans
      (by cases a.preset <;> decide))
    (by decide) 11#5 12#5 it3 rfl (dec_it3 m14 hb14.bare) hb14 hv14 hs11_pl hImgRead hs14_pc
    (fun hal => absurd hal (by rw [hs14_pc, pc_align4_false hBase4 (by cases a.preset <;> decide) hBaseWin (by omega)]; decide))
  let s15 := cpuPut (cpuAdvance s14 2) 11#5 (s14.reg 12#5)
  have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 10) := by
    simp [s15, cpuPut, cpuAdvance, hs14_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs15_11 : s15.reg 11#5 = addr a.delta := by
    dsimp only [s15]; rw [cpuPut_reg_eq, hs14_12]; decide
  have hs15_10 : s15.reg 10#5 = addr (targetBalanceAddr m a) := by
    dsimp only [s15]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs14_10] <;> decide
  have hs15_2 : s15.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s15]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs14_2] <;> decide
  have hs15_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s15.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, hne11, _, _, _, _, _⟩ := lp64d_preserved_ne hr
    dsimp only [s15]; rw [cpuPut_reg_ne _ h0 hne11, cpuAdvance_reg]; exact hs14_pr r hr hr2
  -- +10 (2B): c.mv a2, a0
  obtain ⟨m16, ht4, hb16, hv16⟩ := step_c_mv m15 s15 e.base (tailOff a.preset + 10)
    (by omega) (by cases a.preset <;> decide)
    0x862a#16 ((half_linked_pre a.preset hi20 lo12 (tailOff a.preset + 10) (by cases a.preset <;> decide)).trans
      (by cases a.preset <;> decide))
    (by decide) 12#5 10#5 it4 rfl (dec_it4 m15 hb15.bare) hb15 hv15 hs11_pl hImgRead hs15_pc (fun _ => by omega)
  let s16 := cpuPut (cpuAdvance s15 2) 12#5 (s15.reg 10#5)
  have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 (relocOff a.preset) := by
    simp [s16, cpuPut, cpuAdvance, hs15_pc, BitVec.add_assoc, ← BitVec.ofNat_add, hRelocEq]
  have hs16_12 : s16.reg 12#5 = addr (targetBalanceAddr m a) := by
    dsimp only [s16]; rw [cpuPut_reg_eq, hs15_10]; decide
  have hs16_11 : s16.reg 11#5 = addr a.delta := by
    dsimp only [s16]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs15_11] <;> decide
  have hs16_10 : s16.reg 10#5 = addr (targetBalanceAddr m a) := by
    dsimp only [s16]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs15_10] <;> decide
  have hs16_2 : s16.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    dsimp only [s16]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs15_2] <;> decide
  have hs16_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s16.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; have ⟨h0, _, _, hne12, _, _, _, _⟩ := lp64d_preserved_ne hr
    dsimp only [s16]; rw [cpuPut_reg_ne _ h0 hne12, cpuAdvance_reg]; exact hs15_pr r hr hr2
  -- +12 (4B): auipc ra, hi20
  obtain ⟨m17, ht5, hb17, hv17⟩ := step_auipc_ra m16 s16 e.base (relocOff a.preset)
    (by omega) (by cases a.preset <;> decide) hi20 (word_auipc_linked a.preset hi20 lo12)
    hb16 hv16 hs11_pl hImgRead hs16_pc
  let s17 := cpuStep s16 (it5 hi20)
  have hs17_eq : s17 = cpuPut (cpuAdvance s16 4) 1#5 (s16.pc + (hi20 +++ 0#12).signExtend 64) := by simp [s17, cpuStep]
  have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 (relocOff a.preset + 4) := by
    simp [s17, cpuStep, cpuPut, cpuAdvance, hs16_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs17_1 : s17.reg 1#5 = e.base + BitVec.ofNat 64 (relocOff a.preset) + (hi20.signExtend 64 <<< 12) := by
    rw [hs17_eq, cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs16_pc, signExtend_auipc_shift]
  have hs17_2 : s17.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs17_eq, cpuPut_reg_ne, cpuAdvance_reg, hs16_2] <;> decide
  have hs17_10 : s17.reg 10#5 = addr (targetBalanceAddr m a) := by
    rw [hs17_eq, cpuPut_reg_ne, cpuAdvance_reg, hs16_10] <;> decide
  have hs17_11 : s17.reg 11#5 = addr a.delta := by
    rw [hs17_eq, cpuPut_reg_ne, cpuAdvance_reg, hs16_11] <;> decide
  have hs17_12 : s17.reg 12#5 = addr (targetBalanceAddr m a) := by
    rw [hs17_eq, cpuPut_reg_ne, cpuAdvance_reg, hs16_12] <;> decide
  have hs17_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s17.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2
    have hne1 := lp64d_preserved_ne_1 hr
    have h0 := (lp64d_preserved_ne hr).1
    rw [hs17_eq, cpuPut_reg_ne _ h0 hne1, cpuAdvance_reg]; exact hs16_pr r hr hr2
  -- +16 (4B): jalr ra, lo12(ra)
  have hTgtEq : s17.reg 1#5 + lo12.signExtend 64 = calleeBase := by
    rw [hs17_1]; exact hTargetCalc
  have hTgtMod : (s17.reg 1#5 + lo12.signExtend 64).toNat % 2 = 0 := by
    rw [hTgtEq]; omega
  have hs17_mem : s17.mem = s11.mem := by
    have h17 : s17.mem = s16.mem := by rw [hs17_eq]; simp [cpuPut, cpuAdvance]
    have h14 : s14.mem = s13.mem := by rw [hs14_eq]; simp [cpuPut, cpuAdvance]
    have h13 : s13.mem = s12.mem := by rw [hs13_eq]; simp [cpuPut, cpuAdvance]
    rw [h17]; simp [s16, s15, cpuPut, cpuAdvance, h14, h13, s12]
  have hs17_pl : CodePlaced (presetTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base s17.mem :=
    hs17_mem ▸ hs11_pl
  obtain ⟨m18, ht6, hb18, hv18⟩ := step_jalr_call m17 s17 e.base (relocOff a.preset + 4)
    (by omega) (by cases a.preset <;> decide) lo12 (word_jalr_linked a.preset hi20 lo12)
    hb17 hv17 hs17_pl hImgRead hs17_pc hTgtMod
  let s18 := cpuStep s17 (it6 lo12)
  have hs18_eq : s18 = { cpuPut s17 1#5 (cpuAdvance s17 4).pc with
      pc := Sail.BitVec.update (s17.reg 1#5 + lo12.signExtend 64) 0 0#1 } := by
    simp [s18, cpuStep]
  have hs18_pc : s18.pc = calleeBase := by
    rw [hs18_eq]; dsimp only
    rw [hTgtEq, sail_update_even _ (by omega : calleeBase.toNat % 2 = 0)]
  have hs18_1 : s18.reg 1#5 = e.base + BitVec.ofNat 64 (tailOff a.preset + 20) := by
    rw [hs18_eq, cpu_with_pc_reg, cpuPut_reg_eq]; rotate_left; { decide }
    simp only [cpuAdvance, hs17_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  have hs18_2 : s18.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs18_eq, cpu_with_pc_reg, cpuPut_reg_ne, hs17_2] <;> decide
  have hs18_10 : s18.reg 10#5 = addr (targetBalanceAddr m a) := by
    rw [hs18_eq, cpu_with_pc_reg, cpuPut_reg_ne, hs17_10] <;> decide
  have hs18_11 : s18.reg 11#5 = addr a.delta := by
    rw [hs18_eq, cpu_with_pc_reg, cpuPut_reg_ne, hs17_11] <;> decide
  have hs18_12 : s18.reg 12#5 = addr (targetBalanceAddr m a) := by
    rw [hs18_eq, cpu_with_pc_reg, cpuPut_reg_ne, hs17_12] <;> decide
  have hs18_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s18.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2
    have hne1 := lp64d_preserved_ne_1 hr
    have h0 := (lp64d_preserved_ne hr).1
    rw [hs18_eq, cpu_with_pc_reg, cpuPut_reg_ne _ h0 hne1]; exact hs17_pr r hr hr2
  have hs18_mem : s18.mem = store64Mem m (e.cpu.reg 2#5 - 16#64) (e.cpu.reg 1#5) := by
    have h18 : s18.mem = s17.mem := by rw [hs18_eq]; simp [cpuPut]
    exact h18.trans (hs17_mem.trans hs11_mem)
  let evsTPre : List Event :=
    [mkEvent s11 it0, mkEvent s12 it1, mkEvent s13 it2, mkEvent s14 it3,
     mkEvent s15 it4, mkEvent s16 (it5 hi20), mkEvent s17 (it6 lo12)]
  have hTgtAt6 : targetAt s17 (it6 lo12) = some calleeBase := by
    simp only [targetAt, hTgtEq, sail_update_even _ (by omega : calleeBase.toNat % 2 = 0)]
  refine ⟨m18, s18, evsTPre, hb18, hv18, hs18_pc, hs18_1, hs18_2, hs18_10, hs18_11, hs18_12,
    hs18_pr, hs18_mem, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro ev hev
    simp only [evsTPre, mkEvent, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs11_2
    · exact hs12_2
    · exact hs13_2
    · exact hs14_2
    · exact hs15_2
    · exact hs16_2
    · exact hs17_2
  · simp [evsTPre, dataBytes_eq_filter, mkEvent, dataAccessesAt]
  · simp [evsTPre, dataBytes_eq_filter, mkEvent, dataAccessesAt]
  · dsimp only [evsTPre, calls, mkEvent]; rw [hTgtAt6]; simp [targetAt, hCalleeName]
  · intro mEnd sEnd evRest hRest
    dsimp only [evsTPre]; simp only [List.cons_append, List.nil_append]
    exact
      .step (s1 := s12) rfl rfl ht0 rfl hv12
      (.step (s1 := s13) rfl rfl ht1 rfl hv13
      (.step (s1 := s14) rfl rfl ht2 rfl hv14
      (.step (s1 := s15) rfl rfl ht3 rfl hv15
      (.step (s1 := s16) rfl rfl ht4 rfl hv16
      (.step (s1 := s17) rfl rfl ht5 rfl hv17
      (.call (s1 := s18) rfl ht6 rfl hv18 hRest))))))

/-! ### Callee Concrete Execution (`callee_dwalk_exec`, `lantern_saturating_sub`) -/

private theorem callee_tail_exec (e : Env)
    (calleeBase raC : Addr) (allowR allowW : Addr → Nat → Bool)
    (m14 : SailMachine) (s14 : CPU) (spC : Addr) (resVal : BitVec 64)
    (targetAddr : Nat)
    (hCR : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hAllowR : ∀ p, allowR p 1 = true → e.canRead p 1 = true)
    (hCWin : RAMWindow calleeBase 20) (hCallee4 : calleeBase.toNat % 4 = 0)
    (hCCan : ∀ j < 20, e.canRead (calleeBase + BitVec.ofNat 64 j) 1 = true)
    (hRaNotInCallee : ¬Within calleeBase.toNat 20 raC)
    (hTgtFit : Fits targetAddr 8) (hTgtAl : targetAddr % 8 = 0)
    (hTgtAllow : ∀ j < 8, allowR (addr targetAddr + BitVec.ofNat 64 j) 1 = true ∧
      allowW (addr targetAddr + BitVec.ofNat 64 j) 1 = true)
    (hTgtApartC : ∀ p, Within targetAddr 8 p → ¬Within calleeBase.toNat 20 p)
    (hBoard14 : ScalarBoard m14) (hAgree14 : StateAgrees e.canRead m14 s14)
    (hCPlaced14 : CodePlaced 20 calleeByte calleeBase s14.mem)
    (hs14_pc : s14.pc = calleeBase + BitVec.ofNat 64 14)
    (hs14_1 : s14.reg 1#5 = raC) (hRaEven : raC.toNat % 2 = 0)
    (hs14_2 : s14.reg 2#5 = spC)
    (hs14_12 : s14.reg 12#5 = addr targetAddr)
    (hs14_15 : s14.reg 15#5 = resVal) :
    ∃ mEnd sEnd evsTailC,
      ScalarBoard mEnd ∧ StateAgrees e.canRead mEnd sEnd ∧
      sEnd.pc = raC ∧
      sEnd.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, sEnd.reg (BitVec.ofNat 5 r) = s14.reg (BitVec.ofNat 5 r)) ∧
      sEnd.mem = store64Mem s14.mem (addr targetAddr) resVal ∧
      (∀ ev ∈ evsTailC, ev.sp = spC) ∧
      (∀ ev ∈ evsTailC, ev.target = none) ∧
      evsTailC =
        [mkEvent s14 cInst5,
         mkEvent (cpuStep s14 cInst5) cInst6,
         mkEvent (cpuStep (cpuStep s14 cInst5) cInst6) cInst7] ∧
      _root_.Lantern.RISCV64.lantern_saturating_sub.SailExec calleeBase raC allowR allowW m14 s14 mEnd sEnd evsTailC ∧
      ∀ {mAfter sAfter evAfter},
        SailDWalk e.canRead 0 mEnd sEnd mAfter sAfter evAfter →
        SailDWalk e.canRead 1 m14 s14 mAfter sAfter (evsTailC ++ evAfter) := by
  have hTgtPermR : ∀ j < 8, e.canRead (addr targetAddr + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hAllowR _ (hTgtAllow j hj).1
  have hTgtWin : RAMWindow (addr targetAddr) 8 := ramWindow_of_canRead8 e.canRead hCR hTgtFit hTgtPermR
  have hCImg : ∀ q, Within calleeBase.toNat 20 q → e.canRead q 1 = true := fun q hq => by
    unfold Within at hq
    have hno := hCWin.noWrap
    have hqeq : q = calleeBase + BitVec.ofNat 64 (q.toNat - calleeBase.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hqeq]; exact hCCan _ (by omega)
  -- cInst5 (0x0e, 2B): c.sd a5, 0(a2)
  obtain ⟨m16, hc5, hb16, hv16⟩ := step_c_sd m14 s14 calleeBase 14 (by decide) (by decide)
    0xe21c#16 callee_h14 (by decide)
    (dec_c5 m14 hBoard14.bare) hBoard14 hAgree14 hCPlaced14 hCImg hs14_pc
    (fun hal => absurd hal (by rw [hs14_pc, pc_align4_false hCallee4 (by decide) hCWin (by decide)]; decide))
    (hs14_12 ▸ hTgtWin) (by rw [hs14_12, addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hTgtAl)
  let s16 := cpuStep s14 cInst5
  have hs16_pc : s16.pc = calleeBase + BitVec.ofNat 64 16 := by
    simp [s16, cpuStep, cpuAdvance, hs14_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs16_mem : s16.mem = store64Mem s14.mem (addr targetAddr) resVal := by
    simp [s16, cpuStep, cpuAdvance, hs14_12, hs14_15]
  have hs16_pl : CodePlaced 20 calleeByte calleeBase s16.mem := by
    refine ⟨hCPlaced14.1, hCPlaced14.2.1, fun i hi => ?_⟩
    rw [hs16_mem]
    have hnw : ¬Within targetAddr 8 (calleeBase + BitVec.ofNat 64 i) := fun hw =>
      hTgtApartC _ hw (within_base_add hCWin.noWrap hi)
    rw [store64Mem_outside_addr s14.mem (addr targetAddr) resVal (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hTgtFit) _ (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hnw)]
    exact hCPlaced14.2.2 i hi
  have hs16_1 : s16.reg 1#5 = raC := hs14_1
  have hs16_2 : s16.reg 2#5 = spC := hs14_2
  have hs16_pr : ∀ r ∈ lp64dPreservedRegs, s16.reg (BitVec.ofNat 5 r) = s14.reg (BitVec.ofNat 5 r) := fun r _ => rfl
  -- cInst6 (0x10, 2B): c.li a0, 0
  obtain ⟨m18, hc6, hb18, hv18⟩ := step_c_li m16 s16 calleeBase 16 (by decide) (by decide)
    0x4501#16 callee_h16 (by decide) 10#5 cInst6 rfl
    (dec_c6 m16 hb16.bare) hb16 hv16 hs16_pl hCImg hs16_pc (fun _ => by decide)
  let s18 := cpuPut (cpuAdvance s16 2) 10#5 0#64
  have hs18_pc : s18.pc = calleeBase + BitVec.ofNat 64 18 := by
    simp [s18, cpuPut, cpuAdvance, hs16_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs18_10 : s18.reg 10#5 = 0#64 := by dsimp only [s18]; rw [cpuPut_reg_eq]; decide
  have hs18_1 : s18.reg 1#5 = raC := by
    dsimp only [s18]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs16_1] <;> decide
  have hs18_2 : s18.reg 2#5 = spC := by
    dsimp only [s18]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs16_2] <;> decide
  have hs18_mem : s18.mem = store64Mem s14.mem (addr targetAddr) resVal := hs16_mem
  have hs18_pr : ∀ r ∈ lp64dPreservedRegs, s18.reg (BitVec.ofNat 5 r) = s14.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, hne10, _, _, _, _, _, _⟩ := lp64d_preserved_ne hr
    dsimp only [s18]; rw [cpuPut_reg_ne _ h0 hne10]; exact hs16_pr r hr
  -- cInst7 (0x12, 2B): c.jr ra
  obtain ⟨mEnd, hc7, hbEnd, hvEnd⟩ := step_c_jr m18 s18 calleeBase 18 (by decide) (by decide)
    callee_h18 hb18 hv18 hs16_pl hCImg hs18_pc
    (fun hal => absurd hal (by rw [hs18_pc, pc_align4_false hCallee4 (by decide) hCWin (by decide)]; decide))
    (by rw [hs18_1]; exact hRaEven)
  let sEnd := cpuStep s18 cInst7
  have hsEnd_eq : sEnd = { cpuAdvance s18 2 with pc := s18.reg 1#5 &&& ~~~(1 : Addr) } := rfl
  have hsEnd_pc : sEnd.pc = raC := by
    rw [hsEnd_eq]; dsimp only; rw [hs18_1, mask1_eq_of_even raC hRaEven]
  have hsEnd_10 : sEnd.reg 10#5 = 0#64 := hs18_10
  have hsEnd_mem : sEnd.mem = store64Mem s14.mem (addr targetAddr) resVal := hs18_mem
  have hsEnd_pr : ∀ r ∈ lp64dPreservedRegs, sEnd.reg (BitVec.ofNat 5 r) = s14.reg (BitVec.ofNat 5 r) :=
    hs18_pr
  have hne14 : s14.pc ≠ raC := fun hc => hRaNotInCallee (by rw [← hc, hs14_pc]; exact within_base_add hCWin.noWrap (by decide))
  have hne16 : s16.pc ≠ raC := fun hc => hRaNotInCallee (by rw [← hc, hs16_pc]; exact within_base_add hCWin.noWrap (by decide))
  have hne18 : s18.pc ≠ raC := fun hc => hRaNotInCallee (by rw [← hc, hs18_pc]; exact within_base_add hCWin.noWrap (by decide))
  have hst5 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep calleeBase allowR allowW m14 s14 m16 s16 (mkEvent s14 cInst5) := by
    refine ⟨scalarBoard_to_callee hBoard14, stateAgrees_to_callee hAllowR hAgree14,
      hs14_pc ▸ within_base_add hCWin.noWrap (by decide), cInst5, hc5,
      scalarBoard_to_callee hb16, stateAgrees_to_callee hAllowR hv16, ?_, ?_, ?_⟩
    · simp [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, targetAt]
    · intro da hda
      simp only [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, List.mem_cons, List.not_mem_nil, or_false] at hda
      subst hda; simpa [hs14_12] using hTgtAllow
    · intro p hp
      simp only [hs16_mem, store64Mem_outside_addr s14.mem (addr targetAddr) resVal (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hTgtFit) p (fun hw => by
        unfold Within at hw
        have ha : ∀ j < 8, p ≠ s14.reg 12#5 + BitVec.ofNat 64 j := fun j hj =>
          hp ⟨true, s14.reg 12#5, 8⟩ (by simp [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf]) rfl j hj
        have hnat : (addr targetAddr).toNat = targetAddr := addr_toNat_eq_of_fits (by decide) hTgtFit
        have hlt : targetAddr + 8 ≤ 2 ^ 64 := hTgtFit
        have : p = addr targetAddr + BitVec.ofNat 64 (p.toNat - targetAddr) := by
          apply BitVec.eq_of_toNat_eq
          rw [hnat] at hw; rw [BitVec.toNat_add, hnat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        exact ha (p.toNat - targetAddr) (by omega) (by rw [hs14_12]; exact this))]
  have hst6 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep calleeBase allowR allowW m16 s16 m18 s18 (mkEvent s16 cInst6) := by
    refine ⟨scalarBoard_to_callee hb16, stateAgrees_to_callee hAllowR hv16,
      hs16_pc ▸ within_base_add hCWin.noWrap (by decide), cInst6, hc6,
      scalarBoard_to_callee hb18, stateAgrees_to_callee hAllowR hv18, ?_, ?_, ?_⟩
    · simp [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, targetAt]
    · intro da hda; simp [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf] at hda
    · intro _ _; rfl
  have hst7 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep calleeBase allowR allowW m18 s18 mEnd sEnd (mkEvent s18 cInst7) := by
    refine ⟨scalarBoard_to_callee hb18, stateAgrees_to_callee hAllowR hv18,
      hs18_pc ▸ within_base_add hCWin.noWrap (by decide), cInst7, hc7,
      scalarBoard_to_callee hbEnd, stateAgrees_to_callee hAllowR hvEnd, ?_, ?_, ?_⟩
    · simp [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, targetAt]
    · intro da hda; simp [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf] at hda
    · intro _ _; rfl
  refine ⟨mEnd, sEnd, [mkEvent s14 cInst5, mkEvent s16 cInst6, mkEvent s18 cInst7],
    hbEnd, hvEnd, hsEnd_pc, hsEnd_10, hsEnd_pr, hsEnd_mem, ?_, ?_, rfl, ?_, ?_⟩
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact hs14_2
    · exact hs16_2
    · exact hs18_2
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> rfl
  · exact .step hne14 hst5 (.step hne16 hst6 (.step hne18 hst7 (.done hsEnd_pc)))
  · intro mAfter sAfter evAfter hAfter
    exact
      .step rfl rfl hc5 rfl hv16
      (.step rfl rfl hc6 rfl hv18
      (.ret rfl hc7 rfl hvEnd hAfter))

private theorem callee_dwalk_exec (e : Env)
    (calleeBase raC : Addr) (allowR allowW : Addr → Nat → Bool)
    (m0 : SailMachine) (s0 : CPU) (spC : Addr)
    (targetAddr deltaAddr : Nat)
    (hCR : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hAllowR : ∀ p, allowR p 1 = true → e.canRead p 1 = true)
    (hCWin : RAMWindow calleeBase 20) (hCallee4 : calleeBase.toNat % 4 = 0)
    (hCCan : ∀ j < 20, e.canRead (calleeBase + BitVec.ofNat 64 j) 1 = true)
    (hRaNotInCallee : ¬Within calleeBase.toNat 20 raC)
    (hTgtFit : Fits targetAddr 8) (hTgtAl : targetAddr % 8 = 0)
    (hDltFit : Fits deltaAddr 8) (hDltAl : deltaAddr % 8 = 0)
    (hTgtAllow : ∀ j < 8, allowR (addr targetAddr + BitVec.ofNat 64 j) 1 = true ∧
      allowW (addr targetAddr + BitVec.ofNat 64 j) 1 = true)
    (hDltAllow : ∀ j < 8, allowR (addr deltaAddr + BitVec.ofNat 64 j) 1 = true)
    (hTgtApartC : ∀ p, Within targetAddr 8 p → ¬Within calleeBase.toNat 20 p)
    (hBoard0 : ScalarBoard m0) (hAgree0 : StateAgrees e.canRead m0 s0)
    (hCPlaced0 : CodePlaced 20 calleeByte calleeBase s0.mem)
    (hs0_pc : s0.pc = calleeBase)
    (hs0_1 : s0.reg 1#5 = raC) (hRaEven : raC.toNat % 2 = 0)
    (hs0_2 : s0.reg 2#5 = spC)
    (hs0_10 : s0.reg 10#5 = addr targetAddr)
    (hs0_11 : s0.reg 11#5 = addr deltaAddr)
    (hs0_12 : s0.reg 12#5 = addr targetAddr) :
    ∃ mEnd sEnd evsC,
      ScalarBoard mEnd ∧ StateAgrees e.canRead mEnd sEnd ∧
      sEnd.pc = raC ∧
      sEnd.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, sEnd.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)) ∧
      sEnd.mem = store64Mem s0.mem (addr targetAddr) (BitVec.ofNat 64 (u64At s0.mem targetAddr - u64At s0.mem deltaAddr)) ∧
      (∀ ev ∈ evsC, ev.sp = spC) ∧
      (∀ ev ∈ evsC, ev.target = none) ∧
      dataBytes e false evsC =
        (DataAccess.addresses ⟨false, addr targetAddr, 8⟩).filter (pubFilter e) ++
        (DataAccess.addresses ⟨false, addr deltaAddr, 8⟩).filter (pubFilter e) ∧
      dataBytes e true evsC =
        (DataAccess.addresses ⟨true, addr targetAddr, 8⟩).filter (pubFilter e) ∧
      evsC.length = (if u64At s0.mem targetAddr ≤ u64At s0.mem deltaAddr then 7 else 8) ∧
      _root_.Lantern.RISCV64.lantern_saturating_sub.SailExec calleeBase raC allowR allowW m0 s0 mEnd sEnd evsC ∧
      ∀ {mAfter sAfter evAfter},
        SailDWalk e.canRead 0 mEnd sEnd mAfter sAfter evAfter →
        SailDWalk e.canRead 1 m0 s0 mAfter sAfter (evsC ++ evAfter) := by
  have hTgtPermR : ∀ j < 8, e.canRead (addr targetAddr + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hAllowR _ (hTgtAllow j hj).1
  have hDltPermR : ∀ j < 8, e.canRead (addr deltaAddr + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hAllowR _ (hDltAllow j hj)
  have hTgtWin := ramWindow_of_canRead8 e.canRead hCR hTgtFit hTgtPermR
  have hTgtSpan := canReadSpan_of hTgtPermR
  have hDltWin := ramWindow_of_canRead8 e.canRead hCR hDltFit hDltPermR
  have hDltSpan := canReadSpan_of hDltPermR
  have hCImg : ∀ q, Within calleeBase.toNat 20 q → e.canRead q 1 = true := fun q hq => by
    unfold Within at hq
    have hno := hCWin.noWrap
    have hqeq : q = calleeBase + BitVec.ofNat 64 (q.toNat - calleeBase.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hqeq]; exact hCCan _ (by omega)
  have hs0_pc0 : s0.pc = calleeBase + BitVec.ofNat 64 0 := by simpa [BitVec.add_zero] using hs0_pc
  -- cInst0 (0x00, 2B): c.ld a3, 0(a0)
  obtain ⟨mc1, hc0, hb1, hv1⟩ := step_c_ld m0 s0 calleeBase 0 (by decide) (by decide)
    0x6114#16 callee_h0 (by decide)
    (.Cregidx 2#3) (.Cregidx 5#3) 10#5 13#5 rfl rfl targetAddr cInst0 rfl
    (dec_c0 m0 hBoard0.bare) hBoard0 hAgree0 hCPlaced0 hCImg hs0_pc0 (fun _ => by decide)
    hs0_10 hTgtFit hTgtAl hTgtWin hTgtSpan
  let s1 := cpuPut (cpuAdvance s0 2) 13#5 (read64Mem s0.mem (s0.reg 10#5))
  have hs1_pc : s1.pc = calleeBase + BitVec.ofNat 64 2 := by
    simp [s1, cpuPut, cpuAdvance, hs0_pc0]
  have hs1_13 : s1.reg 13#5 = BitVec.ofNat 64 (u64At s0.mem targetAddr) := by
    dsimp only [s1]; rw [cpuPut_reg_eq, hs0_10, read64Mem_eq_ofNat_u64At s0.mem targetAddr hTgtFit]; decide
  have hs1_1 : s1.reg 1#5 = raC := by
    dsimp only [s1]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs0_1] <;> decide
  have hs1_2 : s1.reg 2#5 = spC := by
    dsimp only [s1]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs0_2] <;> decide
  have hs1_11 : s1.reg 11#5 = addr deltaAddr := by
    dsimp only [s1]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs0_11] <;> decide
  have hs1_12 : s1.reg 12#5 = addr targetAddr := by
    dsimp only [s1]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs0_12] <;> decide
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, hne13, _, _, _⟩ := lp64d_preserved_ne hr
    dsimp only [s1]; rw [cpuPut_reg_ne _ h0 hne13, cpuAdvance_reg]
  -- cInst1 (0x02, 2B): c.ld a4, 0(a1)
  obtain ⟨mc2, hc1, hb2, hv2⟩ := step_c_ld mc1 s1 calleeBase 2 (by decide) (by decide)
    0x6198#16 callee_h2 (by decide)
    (.Cregidx 3#3) (.Cregidx 6#3) 11#5 14#5 rfl rfl deltaAddr cInst1 rfl
    (dec_c1 mc1 hb1.bare) hb1 hv1 hCPlaced0 hCImg hs1_pc
    (fun hal => absurd hal (by rw [hs1_pc, pc_align4_false hCallee4 (by decide) hCWin (by decide)]; decide))
    hs1_11 hDltFit hDltAl hDltWin hDltSpan
  let s2 := cpuPut (cpuAdvance s1 2) 14#5 (read64Mem s1.mem (s1.reg 11#5))
  have hs2_pc : s2.pc = calleeBase + BitVec.ofNat 64 4 := by
    simp [s2, cpuPut, cpuAdvance, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_14 : s2.reg 14#5 = BitVec.ofNat 64 (u64At s0.mem deltaAddr) := by
    dsimp only [s2]; rw [cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs1_11, show s1.mem = s0.mem from rfl, read64Mem_eq_ofNat_u64At s0.mem deltaAddr hDltFit]
  have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (u64At s0.mem targetAddr) := by
    dsimp only [s2]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs1_13] <;> decide
  have hs2_1 : s2.reg 1#5 = raC := by
    dsimp only [s2]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs1_1] <;> decide
  have hs2_2 : s2.reg 2#5 = spC := by
    dsimp only [s2]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs1_2] <;> decide
  have hs2_12 : s2.reg 12#5 = addr targetAddr := by
    dsimp only [s2]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs1_12] <;> decide
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, hne14, _, _⟩ := lp64d_preserved_ne hr
    dsimp only [s2]; rw [cpuPut_reg_ne _ h0 hne14, cpuAdvance_reg]; exact hs1_pr r hr
  -- cInst2 (0x04, 2B): c.li a5, 0
  obtain ⟨mc3, hc2, hb3, hv3⟩ := step_c_li mc2 s2 calleeBase 4 (by decide) (by decide)
    0x4781#16 callee_h4 (by decide) 15#5 cInst2 rfl
    (dec_c2 mc2 hb2.bare) hb2 hv2 hCPlaced0 hCImg hs2_pc (fun _ => by decide)
  let s3 := cpuPut (cpuAdvance s2 2) 15#5 0#64
  have hs3_pc : s3.pc = calleeBase + BitVec.ofNat 64 6 := by
    simp [s3, cpuPut, cpuAdvance, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_15 : s3.reg 15#5 = 0#64 := by dsimp only [s3]; rw [cpuPut_reg_eq]; decide
  have hs3_14 : s3.reg 14#5 = BitVec.ofNat 64 (u64At s0.mem deltaAddr) := by
    dsimp only [s3]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs2_14] <;> decide
  have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (u64At s0.mem targetAddr) := by
    dsimp only [s3]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs2_13] <;> decide
  have hs3_1 : s3.reg 1#5 = raC := by
    dsimp only [s3]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs2_1] <;> decide
  have hs3_2 : s3.reg 2#5 = spC := by
    dsimp only [s3]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs2_2] <;> decide
  have hs3_12 : s3.reg 12#5 = addr targetAddr := by
    dsimp only [s3]; rw [cpuPut_reg_ne, cpuAdvance_reg, hs2_12] <;> decide
  have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, _, hne15, _⟩ := lp64d_preserved_ne hr
    dsimp only [s3]; rw [cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs2_pr r hr
  -- cInst3 (0x06, 4B): bgeu a4, a3, +8
  obtain ⟨mc4, hc3, hb4, hv4⟩ := step_bgeu8 mc3 s3 calleeBase 6 (by decide) (by decide)
    callee_w6 hb3 hv3 hCPlaced0 hCImg hs3_pc
  let s4 := cpuStep s3 cInst3
  have hne0 : s0.pc ≠ raC := fun hc => hRaNotInCallee (by rw [← hc, hs0_pc0]; exact within_base_add hCWin.noWrap (by decide))
  have hne1 : s1.pc ≠ raC := fun hc => hRaNotInCallee (by rw [← hc, hs1_pc]; exact within_base_add hCWin.noWrap (by decide))
  have hne2 : s2.pc ≠ raC := fun hc => hRaNotInCallee (by rw [← hc, hs2_pc]; exact within_base_add hCWin.noWrap (by decide))
  have hne3 : s3.pc ≠ raC := fun hc => hRaNotInCallee (by rw [← hc, hs3_pc]; exact within_base_add hCWin.noWrap (by decide))
  have hst0 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep calleeBase allowR allowW m0 s0 mc1 s1 (mkEvent s0 cInst0) := by
    refine ⟨scalarBoard_to_callee hBoard0, stateAgrees_to_callee hAllowR hAgree0,
      hs0_pc0 ▸ within_base_add hCWin.noWrap (by decide), cInst0, hc0,
      scalarBoard_to_callee hb1, stateAgrees_to_callee hAllowR hv1, ?_, ?_, fun _ _ => rfl⟩
    · simp [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, targetAt]
    · intro da hda
      simp only [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, List.mem_cons, List.not_mem_nil, or_false] at hda
      subst hda; simpa [hs0_10] using fun j hj => (hTgtAllow j hj).1
  have hst1 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep calleeBase allowR allowW mc1 s1 mc2 s2 (mkEvent s1 cInst1) := by
    refine ⟨scalarBoard_to_callee hb1, stateAgrees_to_callee hAllowR hv1,
      hs1_pc ▸ within_base_add hCWin.noWrap (by decide), cInst1, hc1,
      scalarBoard_to_callee hb2, stateAgrees_to_callee hAllowR hv2, ?_, ?_, fun _ _ => rfl⟩
    · simp [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, targetAt]
    · intro da hda
      simp only [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, List.mem_cons, List.not_mem_nil, or_false] at hda
      subst hda; simpa [hs1_11] using hDltAllow
  have hst2 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep calleeBase allowR allowW mc2 s2 mc3 s3 (mkEvent s2 cInst2) := by
    refine ⟨scalarBoard_to_callee hb2, stateAgrees_to_callee hAllowR hv2,
      hs2_pc ▸ within_base_add hCWin.noWrap (by decide), cInst2, hc2,
      scalarBoard_to_callee hb3, stateAgrees_to_callee hAllowR hv3, ?_, ?_, fun _ _ => rfl⟩
    · simp [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, targetAt]
    · intro da hda; simp [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf] at hda
  have hst3 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep calleeBase allowR allowW mc3 s3 mc4 s4 (mkEvent s3 cInst3) := by
    refine ⟨scalarBoard_to_callee hb3, stateAgrees_to_callee hAllowR hv3,
      hs3_pc ▸ within_base_add hCWin.noWrap (by decide), cInst3, hc3,
      scalarBoard_to_callee hb4, stateAgrees_to_callee hAllowR hv4, ?_, ?_, fun _ _ => rfl⟩
    · simp [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, targetAt]
    · intro da hda; simp [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf] at hda
  have hda_c0 : dataAccessesAt s0 cInst0 = [⟨false, addr targetAddr, 8⟩] := by
    simp [dataAccessesAt, hs0_10]
  have hda_c1 : dataAccessesAt s1 cInst1 = [⟨false, addr deltaAddr, 8⟩] := by
    simp [dataAccessesAt, hs1_11]
  have hBalLt := Lantern.Reference.DecreaseBalance.u64At_lt s0.mem targetAddr
  have hDltLt := Lantern.Reference.DecreaseBalance.u64At_lt s0.mem deltaAddr
  have hcmp_iff : s3.reg 14#5 ≥ s3.reg 13#5 ↔ u64At s0.mem targetAddr ≤ u64At s0.mem deltaAddr := by
    rw [ge_iff_le, BitVec.le_def, hs3_13, hs3_14, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hBalLt, Nat.mod_eq_of_lt hDltLt]
  by_cases hle : u64At s0.mem targetAddr ≤ u64At s0.mem deltaAddr
  · have hge : s3.reg 14#5 ≥ s3.reg 13#5 := hcmp_iff.mpr hle
    have hs4_pc : s4.pc = calleeBase + BitVec.ofNat 64 14 := by
      simp [s4, cpuStep, hge, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_15 : s4.reg 15#5 = BitVec.ofNat 64 (u64At s0.mem targetAddr - u64At s0.mem deltaAddr) := by
      have hsub0 : u64At s0.mem targetAddr - u64At s0.mem deltaAddr = 0 := Nat.sub_eq_zero_of_le hle
      rw [hsub0]; exact hs3_15
    obtain ⟨mEnd, sEnd, evsT, hbEnd, hvEnd, hsEnd_pc, hsEnd_10, hsEnd_pr, hsEnd_mem,
        hSpT, hTgtT, hEvsT_eq, hExecT, hWalkT⟩ :=
      callee_tail_exec e calleeBase raC allowR allowW mc4 s4 spC
        (BitVec.ofNat 64 (u64At s0.mem targetAddr - u64At s0.mem deltaAddr)) targetAddr
        hCR hAllowR hCWin hCallee4 hCCan hRaNotInCallee hTgtFit hTgtAl hTgtAllow hTgtApartC
        hb4 hv4 hCPlaced0 hs4_pc hs3_1 hRaEven hs3_2 hs3_12 hs4_15
    let evsC := [mkEvent s0 cInst0, mkEvent s1 cInst1, mkEvent s2 cInst2, mkEvent s3 cInst3] ++ evsT
    refine ⟨mEnd, sEnd, evsC, hbEnd, hvEnd, hsEnd_pc, hsEnd_10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hsEnd_pr r hr]; exact hs3_pr r hr
    · exact hsEnd_mem
    · intro ev hev
      simp only [evsC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | hT
      · exact hs0_2
      · exact hs1_2
      · exact hs2_2
      · exact hs3_2
      · exact hSpT ev hT
    · intro ev hev
      simp only [evsC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | hT
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hTgtT ev hT
    · simp [evsC, hEvsT_eq, dataBytes_eq_filter, mkEvent, dataAccessesAt, hs0_10, hs1_11]; rfl
    · simp [evsC, hEvsT_eq, dataBytes_eq_filter, mkEvent, dataAccessesAt, show s4.reg 12#5 = s3.reg 12#5 from rfl, hs3_12]; rfl
    · simp [evsC, hEvsT_eq, hle]
    · exact .step hne0 hst0 (.step hne1 hst1 (.step hne2 hst2 (.step hne3 hst3 hExecT)))
    · intro mAfter sAfter evAfter hAfter
      simpa [evsC, List.append_assoc] using
        (.step rfl rfl hc0 rfl hv1
          (.step rfl rfl hc1 rfl hv2
            (.step rfl rfl hc2 rfl hv3
              (.step rfl rfl hc3 rfl hv4 (hWalkT hAfter)))))
  · have hnotge : ¬(s3.reg 14#5 ≥ s3.reg 13#5) := fun hc => hle (hcmp_iff.mp hc)
    have hs4_pc : s4.pc = calleeBase + BitVec.ofNat 64 10 := by
      simp [s4, cpuStep, hnotge, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_2 : s4.reg 2#5 = spC := hs3_2
    have hs4_mem : s4.mem = s0.mem := rfl
    -- cInst4 (0x0a, 4B): sub a5, a3, a4
    obtain ⟨mc5, hc4, hb5, hv5⟩ := step_rtype_sub mc4 s4 calleeBase 10 (by decide) (by decide)
      callee_w10 hb4 hv4 hCPlaced0 hCImg hs4_pc
    let s5 := cpuStep s4 cInst4
    have hs5_eq : s5 = cpuPut (cpuAdvance s4 4) 15#5 (s4.reg 13#5 - s4.reg 14#5) := rfl
    have hs5_pc : s5.pc = calleeBase + BitVec.ofNat 64 14 := by
      simp [s5, cpuStep, cpuPut, cpuAdvance, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs5_15 : s5.reg 15#5 = BitVec.ofNat 64 (u64At s0.mem targetAddr - u64At s0.mem deltaAddr) := by
      rw [hs5_eq, cpuPut_reg_eq]; rotate_left; { decide }
      rw [show s4.reg 13#5 = s3.reg 13#5 from rfl, show s4.reg 14#5 = s3.reg 14#5 from rfl, hs3_13, hs3_14]
      apply BitVec.eq_of_toNat_eq
      have hle2 : BitVec.ofNat 64 (u64At s0.mem deltaAddr) ≤ BitVec.ofNat 64 (u64At s0.mem targetAddr) := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDltLt, Nat.mod_eq_of_lt hBalLt]
        omega
      rw [BitVec.toNat_sub_of_le hle2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hBalLt, Nat.mod_eq_of_lt hDltLt, Nat.mod_eq_of_lt (by omega)]
    have hs5_1 : s5.reg 1#5 = raC := by
      rw [hs5_eq, cpuPut_reg_ne, cpuAdvance_reg, show s4.reg 1#5 = s3.reg 1#5 from rfl, hs3_1] <;> decide
    have hs5_2 : s5.reg 2#5 = spC := by
      rw [hs5_eq, cpuPut_reg_ne, cpuAdvance_reg, show s4.reg 2#5 = s3.reg 2#5 from rfl, hs3_2] <;> decide
    have hs5_12 : s5.reg 12#5 = addr targetAddr := by
      rw [hs5_eq, cpuPut_reg_ne, cpuAdvance_reg, show s4.reg 12#5 = s3.reg 12#5 from rfl, hs3_12] <;> decide
    have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
      intro r hr; have ⟨h0, _, _, _, _, _, hne15, _⟩ := lp64d_preserved_ne hr
      rw [hs5_eq, cpuPut_reg_ne _ h0 hne15, cpuAdvance_reg]; exact hs3_pr r hr
    have hne4 : s4.pc ≠ raC := fun hc => hRaNotInCallee (by rw [← hc, hs4_pc]; exact within_base_add hCWin.noWrap (by decide))
    have hst4 : _root_.Lantern.RISCV64.lantern_saturating_sub.SailStep calleeBase allowR allowW mc4 s4 mc5 s5 (mkEvent s4 cInst4) := by
      refine ⟨scalarBoard_to_callee hb4, stateAgrees_to_callee hAllowR hv4,
        hs4_pc ▸ within_base_add hCWin.noWrap (by decide), cInst4, hc4,
        scalarBoard_to_callee hb5, stateAgrees_to_callee hAllowR hv5, ?_, ?_, fun _ _ => rfl⟩
      · simp [mkEvent, dataAccessesAt, _root_.Lantern.RISCV64.lantern_saturating_sub.accessOf, targetAt]
      · intro da hda; simp [_root_.Lantern.RISCV64.lantern_saturating_sub.accessOf] at hda
    obtain ⟨mEnd, sEnd, evsT, hbEnd, hvEnd, hsEnd_pc, hsEnd_10, hsEnd_pr, hsEnd_mem,
        hSpT, hTgtT, hEvsT_eq, hExecT, hWalkT⟩ :=
      callee_tail_exec e calleeBase raC allowR allowW mc5 s5 spC
        (BitVec.ofNat 64 (u64At s0.mem targetAddr - u64At s0.mem deltaAddr)) targetAddr
        hCR hAllowR hCWin hCallee4 hCCan hRaNotInCallee hTgtFit hTgtAl hTgtAllow hTgtApartC
        hb5 hv5 hCPlaced0 hs5_pc hs5_1 hRaEven hs5_2 hs5_12 hs5_15
    let evsC := [mkEvent s0 cInst0, mkEvent s1 cInst1, mkEvent s2 cInst2, mkEvent s3 cInst3, mkEvent s4 cInst4] ++ evsT
    refine ⟨mEnd, sEnd, evsC, hbEnd, hvEnd, hsEnd_pc, hsEnd_10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hsEnd_pr r hr]; exact hs5_pr r hr
    · exact hsEnd_mem
    · intro ev hev
      simp only [evsC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | hT
      · exact hs0_2
      · exact hs1_2
      · exact hs2_2
      · exact hs3_2
      · exact hs4_2
      · exact hSpT ev hT
    · intro ev hev
      simp only [evsC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | hT
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hTgtT ev hT
    · simp [evsC, hEvsT_eq, dataBytes_eq_filter, mkEvent, dataAccessesAt, hs0_10, hs1_11]; rfl
    · simp [evsC, hEvsT_eq, dataBytes_eq_filter, mkEvent, dataAccessesAt, hs5_12]; rfl
    · simp [evsC, hEvsT_eq, hle]
    · exact .step hne0 hst0 (.step hne1 hst1 (.step hne2 hst2 (.step hne3 hst3 (.step hne4 hst4 hExecT))))
    · intro mAfter sAfter evAfter hAfter
      simpa [evsC, List.append_assoc] using
        (.step rfl rfl hc0 rfl hv1
          (.step rfl rfl hc1 rfl hv2
            (.step rfl rfl hc2 rfl hv3
              (.step rfl rfl hc3 rfl hv4
                (.step rfl rfl hc4 rfl hv5 (hWalkT hAfter))))))

/-! ### Full Function Evaluation (`eval_fn`) and Top-Level Theorems -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : entry m a) (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hPreset : HasCalleePreset e a.preset) :
    ∃ mFinal sFinal evs,
      SailDWalk e.canRead 0 e.sail e.cpu mFinal sFinal evs ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e sFinal evs) ∧
      Contract.Returned e ⟨mFinal, sFinal⟩ ∧
      (Contract.project e sFinal evs).reads = expectedReads e m a ∧
      (Contract.project e sFinal evs).writes = expectedWrites e m a ∧
      (Contract.project e sFinal evs).calls = ["lantern_saturating_sub"] ∧
      (Contract.project e sFinal evs).stack = 16 ∧
      (Contract.project e sFinal evs).steps = (if u64At m (targetBalanceAddr m a) ≤ u64At m a.delta then 28 else 29) := by
  rcases hPreset with ⟨hText, hEntryOff, hBoardEq, hViewEq, hImgReadEq, hCR, hExecEq,
    calleeBase, hi20, lo12, _hReloc, hCalleeName, hTargetCalc, hPlacedEq,
    hCWin, hCallee4, hCCan, hCProps, hCBytes⟩
  have hBoard : ScalarBoard e.sail := by have hb := hAdm.board; rw [hBoardEq] at hb; exact hb
  have hAgree : StateAgrees e.canRead e.sail e.cpu := by have hv := hAdm.view; rw [hViewEq] at hv; exact hv
  have hImgRead : ∀ q, Within e.base.toNat (presetTextBytes a.preset) q → e.canRead q 1 = true := by
    intro q hq
    exact (hImgReadEq ▸ hAdm.imageRead) q (by change Within e.base.toNat e.textBytes q; rw [hText]; exact hq)
  have hPlaced : CodePlaced (presetTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base e.cpu.mem := by
    have hp := hAdm.placed; rw [hPlacedEq] at hp; exact hp
  have hMem : ∀ p, e.cpu.mem p = m p := hAdm.memory
  have hBound : e.bound = 16 := hAdm.stackBound
  have hSpRam : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 :=
    hAdm.stackRAM
  have hBaseWin : RAMWindow e.base (presetTextBytes a.preset) := hPlaced.1
  have hBase4 : e.base.toNat % 4 = 0 := hPlaced.2.1
  have hCode0 : ∀ i < presetTextBytes a.preset, m (e.base + BitVec.ofNat 64 i) = linkedByte a.preset hi20 lo12 i :=
    fun i hi => (hMem _).symm.trans (hPlaced.2.2 i hi)
  have hStackApartImg : ∀ p, Contract.stack e p → ¬Within e.base.toNat (presetTextBytes a.preset) p :=
    fun p hp hw => (hAdm.stackApart p hp).1 (by change Within e.base.toNat e.textBytes p; rw [hText]; exact hw)
  obtain ⟨m11, s11, evsP, hb11, hv11, hs11_pc, hs11_1, hs11_2, hs11_10, hs11_12, hs11_13,
      hs11_14, hs11_15, hs11_pr, hs11_mem, hSpP, hTgtP, hRdP, hWrP, hLenP, hWalkP⟩ :=
    eval_caller_prefix e m a hi20 lo12 hEnt hCR hBoard hAgree hImgRead hPlaced hAdm hText hEntryOff
  obtain ⟨m18, s18, evsTPre, hb18, hv18, hs18_pc, hs18_1, hs18_2, hs18_10, hs18_11, hs18_12,
      hs18_pr, hs18_mem, hSpTPre, hRdTPre, hWrTPre, hClsTPre, hLenTPre, hWalkTPre⟩ :=
    eval_tail_pre e m a calleeBase hi20 lo12 m11 s11 hEnt hb11 hv11 hImgRead hBound hSpRam
      hStackApartImg hBaseWin hBase4 hCode0 hTargetCalc hCallee4 hCalleeName
      hs11_pc hs11_2 hs11_10 hs11_12 hs11_13 hs11_14 hs11_pr hs11_mem
  have hTgtFit : Fits (targetBalanceAddr m a) 8 := targetBalanceAddr_fits hEnt
  have hTgtAl : targetBalanceAddr m a % 8 = 0 := targetBalanceAddr_mod8 hEnt
  have hDltFit : Fits a.delta 8 := hEnt.2.2.2.2.2.2.2.2.2.1
  have hDltAl : a.delta % 8 = 0 := hEnt.2.2.2.2.2.2.2.2.1
  have hTgtPermW : ∀ p, Within (targetBalanceAddr m a) 8 p → e.canRead p 1 = true ∧ e.canWrite p 1 = true :=
    fun p hp => hAdm.writePerm p hp
  have hDltPermR : ∀ p, Within a.delta 8 p → e.canRead p 1 = true :=
    fun p hp => hAdm.readPerm p (Or.inr (Or.inr (Or.inr hp)))
  have hTgtApartC : ∀ p, Within (targetBalanceAddr m a) 8 p → ¬Within calleeBase.toNat 20 p :=
    fun p hp hc => (hCProps p hc).2.2.2 (hTgtPermW p hp).2
  have hTgtApartStack : ∀ p, Within (targetBalanceAddr m a) 8 p → ¬Contract.stack e p :=
    fun p hp hs => (hAdm.stackApart p hs).2.2 hp
  have hDltApartStack : ∀ p, Within a.delta 8 p → ¬Contract.stack e p :=
    fun p hp hs => (hAdm.stackApart p hs).2.1 (Or.inr (Or.inr (Or.inr hp)))
  have hTailLe : tailOff a.preset + 26 = presetTextBytes a.preset := by cases a.preset <;> decide
  have hRaNotInCallee : ¬Within calleeBase.toNat 20 (s18.reg 1#5) := by
    rw [hs18_1]
    have himg : Contract.image e (e.base + BitVec.ofNat 64 (tailOff a.preset + 20)) := by
      change Within e.base.toNat e.textBytes _
      rw [hText]
      exact within_base_add hBaseWin.noWrap (by omega)
    intro hc
    exact (hCProps _ hc).2.2.1 himg
  have hRaEven18 : (s18.reg 1#5).toNat % 2 = 0 := by
    rw [hs18_1]
    have hnat : (e.base + BitVec.ofNat 64 (tailOff a.preset + 20)).toNat =
        e.base.toNat + (tailOff a.preset + 20) := by
      have hno := hBaseWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hev : (tailOff a.preset + 20) % 2 = 0 := by cases a.preset <;> decide
    omega
  let allowR : Addr → Nat → Bool := fun p n =>
    if n = 1 then
      decide (e.canRead p 1 = true ∧
        (Within calleeBase.toNat 20 p ∨ Within (targetBalanceAddr m a) 8 p ∨ Within a.delta 8 p))
    else false
  let allowW : Addr → Nat → Bool := fun p n =>
    if n = 1 then
      decide (e.canRead p 1 = true ∧ e.canWrite p 1 = true ∧ Within (targetBalanceAddr m a) 8 p)
    else false
  have hAllowR : ∀ p, allowR p 1 = true → e.canRead p 1 = true := by
    intro p hp; simp only [allowR, ↓reduceIte, decide_eq_true_eq] at hp; exact hp.1
  have hTgtAllow : ∀ j < 8, allowR (addr (targetBalanceAddr m a) + BitVec.ofNat 64 j) 1 = true ∧
      allowW (addr (targetBalanceAddr m a) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    have hw : Within (targetBalanceAddr m a) 8 (addr (targetBalanceAddr m a) + BitVec.ofNat 64 j) :=
      within_of_add hTgtFit hj
    have hp := hTgtPermW _ hw
    simp [allowR, allowW, hp.1, hp.2, hw]
  have hDltAllow : ∀ j < 8, allowR (addr a.delta + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    have hw : Within a.delta 8 (addr a.delta + BitVec.ofNat 64 j) := within_of_add hDltFit hj
    simp [allowR, hDltPermR _ hw, hw]
  have hSpSub_nat := sp_sub_16_toNat (sp := e.cpu.reg 2#5) (by omega)
  have hSpSub_fit8 : (e.cpu.reg 2#5 - 16#64).toNat + 8 ≤ 2 ^ 64 := by rw [hSpSub_nat]; omega
  have hCPlaced18 : CodePlaced 20 calleeByte calleeBase s18.mem := by
    refine ⟨hCWin, hCallee4, fun i hi => ?_⟩
    rw [hs18_mem]
    have hnw : ¬Within (e.cpu.reg 2#5 - 16#64).toNat 8 (calleeBase + BitVec.ofNat 64 i) := by
      intro hw
      have hs : Contract.stack e (calleeBase + BitVec.ofNat 64 i) := by
        unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]
        unfold Within at hw; rw [hSpSub_nat] at hw; omega
      exact (hCProps _ (within_base_add hCWin.noWrap hi)).2.1 hs
    rw [store64Mem_outside_addr m _ _ hSpSub_fit8 _ hnw]
    exact (hMem _).symm.trans (hCBytes i hi)
  -- Compose with verified `Lantern.RISCV64.lantern_saturating_sub.equal`
  let aCallee : _root_.Lantern.Reference.SaturatingSub.Args :=
    ⟨targetBalanceAddr m a, a.delta, targetBalanceAddr m a⟩
  let eCallee : Env :=
    { sail := m18
      cpu := s18
      base := calleeBase
      textBytes := 20
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := _root_.Lantern.RISCV64.lantern_saturating_sub.StateAgrees m18 s18 allowR
      board := _root_.Lantern.RISCV64.lantern_saturating_sub.ScalarBoard m18
      placed := _root_.Lantern.RISCV64.lantern_saturating_sub.ImagePlaced calleeBase s18.mem allowR allowW
      imageRead := ∀ i : Nat, i < 20 → allowR (calleeBase + BitVec.ofNat 64 i) 1 = true
      canRead := allowR
      canWrite := allowW
      execRun := _root_.Lantern.RISCV64.lantern_saturating_sub.SailExec calleeBase (s18.reg 1) allowR allowW }
  have hEntC : _root_.Lantern.Reference.SaturatingSub.entry s18.mem aCallee :=
    ⟨hTgtAl, hDltAl, hTgtAl, hTgtFit, hDltFit, hTgtFit⟩
  have hImgC : ∀ i : Nat, i < 20 → allowR (calleeBase + BitVec.ofNat 64 i) 1 = true := by
    intro i hi
    have hcr := hCCan i hi
    have hw := within_base_add hCWin.noWrap hi
    simp [allowR, hcr, hw]
  have hPlacedC : _root_.Lantern.RISCV64.lantern_saturating_sub.ImagePlaced calleeBase s18.mem allowR allowW := by
    refine ⟨hCWin, hCallee4, fun i hi => ?_, fun p hp => hCR p (hAllowR p hp)⟩
    have hw := within_base_add hCWin.noWrap hi
    have hnw := hCProps _ hw
    have hb := hCPlaced18.2.2 i hi
    refine ⟨hImgC i hi, ?_, hb⟩
    simp [allowW, hnw.2.2.2]
  have hTgtLt64 : targetBalanceAddr m a < 2 ^ 64 := by
    have hf : targetBalanceAddr m a + 8 ≤ 2 ^ 64 := hTgtFit
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) hf
  have hDltLt64 : a.delta < 2 ^ 64 := by
    have hf : a.delta + 8 ≤ 2 ^ 64 := hDltFit
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) hf
  have hWritePermC : ∀ p, _root_.Lantern.Reference.SaturatingSub.writable s18.mem aCallee p →
      eCallee.canRead p 1 = true ∧ eCallee.canWrite p 1 = true := by
    intro p hp
    have hwp : Within (targetBalanceAddr m a) 8 p := hp
    have hpw := hTgtPermW p hwp
    change allowR p 1 = true ∧ allowW p 1 = true
    simp only [allowR, allowW, ↓reduceIte, decide_eq_true_eq]
    exact ⟨⟨hpw.1, Or.inr (Or.inl hwp)⟩, hpw.1, hpw.2, hwp⟩
  have hReadPermC : ∀ p, _root_.Lantern.Reference.SaturatingSub.readable s18.mem aCallee p →
      eCallee.canRead p 1 = true := by
    intro p hp
    have hrp : Within (targetBalanceAddr m a) 8 p ∨ Within a.delta 8 p := hp
    change allowR p 1 = true
    simp only [allowR, ↓reduceIte, decide_eq_true_eq]
    rcases hrp with hw | hw
    · exact ⟨(hTgtPermW p hw).1, Or.inr (Or.inl hw)⟩
    · exact ⟨hDltPermR p hw, Or.inr (Or.inr hw)⟩
  have hArgFitC : ∀ x ∈ _root_.Lantern.Reference.SaturatingSub.argsList aCallee, x < 2 ^ 64 := by
    intro x hx
    simp only [_root_.Lantern.Reference.SaturatingSub.argsList, aCallee, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; exact hTgtLt64
    · rw [h]; exact hDltLt64
    · rw [h]; exact hTgtLt64
  have hAdmC : _root_.Lantern.RISCV64.lantern_saturating_sub.machine.admissible eCallee s18.mem aCallee := by
    refine ⟨⟨rfl, rfl, rfl, hRaNotInCallee, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, rfl⟩, ?_⟩
    exact
        { board := scalarBoard_to_callee hb18
          view := stateAgrees_to_callee hAllowR hv18
          placed := hPlacedC
          imageRead := hImgC
          memory := fun _ => rfl
          pc := by simp [eCallee, hs18_pc]
          argCount := by simp [_root_.Lantern.Reference.SaturatingSub.argsList]
          argRegs := fun i hi => by
            match i with
            | 0 => exact hs18_10
            | 1 => exact hs18_11
            | 2 => exact hs18_12
            | n + 3 =>
              exfalso
              have hi' : n + 3 < 3 := hi
              omega
          argFit := hArgFitC
          spAligned := by
            have hsp16 : (e.cpu.reg 2#5).toNat % 16 = 0 := hAdm.spAligned
            change (s18.reg 2#5).toNat % 16 = 0
            rw [hs18_2, hSpSub_nat]; omega
          stackBound := rfl
          stackRAM := by
            change 0x80000000 + 0 ≤ (s18.reg 2#5).toNat ∧ (s18.reg 2#5).toNat ≤ 0x100000000
            rw [hs18_2, hSpSub_nat]; omega
          raEven := hRaEven18
          stackApart := fun p hp => by
            exfalso; unfold Contract.stack at hp; change (s18.reg 2#5).toNat - 0 ≤ p.toNat ∧ p.toNat < (s18.reg 2#5).toNat at hp; omega
          dataApart := fun p hp hw => by
            have hwp : Within (targetBalanceAddr m a) 8 p := hp
            have him : Within calleeBase.toNat 20 p := hw
            exact hTgtApartC p hwp him
          stackPerm := fun p hp => by
            exfalso; unfold Contract.stack at hp; change (s18.reg 2#5).toNat - 0 ≤ p.toNat ∧ p.toNat < (s18.reg 2#5).toNat at hp; omega
          readPerm := hReadPermC
          writePerm := hWritePermC }
  obtain ⟨⟨fC, rC, ⟨evsC_sub, hExC, _⟩⟩, _⟩ :=
    _root_.Lantern.RISCV64.lantern_saturating_sub.equal eCallee s18.mem aCallee hEntC hAdmC
  obtain ⟨mcEnd, scEnd, evsC, hbcEnd, hvcEnd, hscEnd_pc, hscEnd_10, hscEnd_pr, hscEnd_mem,
      hSpC, hTgtC, hRdC, hWrC, hLenC, hExecC, hWalkC⟩ :=
    callee_dwalk_exec e calleeBase (s18.reg 1#5) allowR allowW m18 s18 (e.cpu.reg 2#5 - 16#64)
      (targetBalanceAddr m a) a.delta hCR hAllowR hCWin hCallee4 hCCan hRaNotInCallee
      hTgtFit hTgtAl hDltFit hDltAl hTgtAllow hDltAllow hTgtApartC hb18 hv18 hCPlaced18
      hs18_pc rfl hRaEven18 hs18_2 hs18_10 hs18_11 hs18_12
  have hExC' : _root_.Lantern.RISCV64.lantern_saturating_sub.SailExec calleeBase (s18.reg 1#5) allowR allowW
      m18 s18 fC.sail fC.cpu evsC_sub := hExC
  obtain ⟨hSailCEq, hCpuCEq, _hEvsCEq⟩ := callee_exec_unique hExC' hExecC rfl (fun _ => rfl) rfl
  -- Now execute the caller epilogue (3 instructions: +20 c.ldsp ra, +22 c.addi16sp sp, 16, +24 c.jr ra)
  have hs18_pl_caller : CodePlaced (presetTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base s18.mem := by
    refine ⟨hBaseWin, hBase4, fun i hi => ?_⟩
    rw [hs18_mem]
    have hnw : ¬Within (e.cpu.reg 2#5 - 16#64).toNat 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      apply hStackApartImg (e.base + BitVec.ofNat 64 i)
      · unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]
        unfold Within at hw; rw [hSpSub_nat] at hw; omega
      · exact within_base_add hBaseWin.noWrap hi
    rw [store64Mem_outside_addr m _ _ hSpSub_fit8 _ hnw]
    exact hCode0 i hi
  have hscEnd_pl : CodePlaced (presetTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base scEnd.mem := by
    refine ⟨hBaseWin, hBase4, fun i hi => ?_⟩
    rw [hscEnd_mem]
    have hnw : ¬Within (targetBalanceAddr m a) 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      have hi_img : Contract.image e (e.base + BitVec.ofNat 64 i) := by
        change Within e.base.toNat e.textBytes _; rw [hText]; exact within_base_add hBaseWin.noWrap hi
      exact hAdm.dataApart _ hw hi_img
    rw [store64Mem_outside_addr s18.mem (addr (targetBalanceAddr m a)) _
      (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hTgtFit) _
      (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hnw)]
    exact hs18_pl_caller.2.2 i hi
  have hscEnd_pc' : scEnd.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 20) := by
    rw [hscEnd_pc, hs18_1]
  have hscEnd_2 : scEnd.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hscEnd_pr 2 (by decide), hs18_2]
  have hSpSub_al : (e.cpu.reg 2#5 - 16#64).toNat % 8 = 0 := sp_sub_16_mod8 hAdm.spAligned (by omega)
  have hSpSub_win : RAMWindow (e.cpu.reg 2#5 - 16#64) 8 := by
    have h0 := hCR _ (hAdm.stackPerm (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 0) (by
      unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]
      have hw := sp_sub_16_within hSpRam (j := 0) (by omega)
      unfold Within at hw; omega)).1
    have h7 := hCR _ (hAdm.stackPerm (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 7) (by
      unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]
      have hw := sp_sub_16_within hSpRam (j := 7) (by omega)
      unfold Within at hw; omega)).1
    have h7nat : (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 7).toNat = (e.cpu.reg 2#5).toNat - 16 + 7 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hSpSub_nat, Nat.mod_eq_of_lt (by omega)]
    have h0' : RAMWindow (e.cpu.reg 2#5 - 16#64) 1 := by simpa using h0
    unfold RAMWindow at h0' h7 ⊢; rw [h7nat] at h7
    exact ⟨h0'.1, by rw [hSpSub_nat]; omega⟩
  have hSpSub_span : canReadSpan e.canRead (e.cpu.reg 2#5 - 16#64) 8 = true := by
    apply canReadSpan_of; intro j hj
    exact (hAdm.stackPerm _ (by
      unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]
      have hw := sp_sub_16_within hSpRam hj
      unfold Within at hw; omega)).1
  have hPost20 : relocOff a.preset + 8 ≤ tailOff a.preset + 20 := by cases a.preset <;> decide
  have hPost22 : relocOff a.preset + 8 ≤ tailOff a.preset + 22 := by cases a.preset <;> decide
  have hPost24 : relocOff a.preset + 8 ≤ tailOff a.preset + 24 := by cases a.preset <;> decide
  have hTailMod2 : tailOff a.preset % 4 = 2 := by cases a.preset <;> decide
  -- Epilogue +20 (2B): c.ldsp ra, 0(sp)
  obtain ⟨m19, he0, hb19, hv19⟩ := step_c_ldsp mcEnd scEnd e.base (tailOff a.preset + 20)
    (by omega) (by cases a.preset <;> decide) 0x6082#16
    ((half_linked_post a.preset hi20 lo12 (tailOff a.preset + 20) hPost20).trans (by cases a.preset <;> decide))
    (by decide) (dec_it7 mcEnd hbcEnd.bare) hbcEnd hvcEnd hscEnd_pl hImgRead hscEnd_pc'
    (fun hal => absurd hal (by rw [hscEnd_pc', pc_align4_false hBase4 (by omega) hBaseWin (by omega)]; decide))
    (hscEnd_2 ▸ hSpSub_win) (hscEnd_2 ▸ hSpSub_al) (hscEnd_2 ▸ hSpSub_span)
  let s19 := cpuStep scEnd it7
  have hs19_eq : s19 = cpuPut (cpuAdvance scEnd 2) 1#5 (read64Mem scEnd.mem (scEnd.reg 2#5)) := rfl
  have hs19_pc : s19.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 22) := by
    simp [s19, cpuStep, cpuPut, cpuAdvance, hscEnd_pc', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hStkEnd_eq : ∀ j < 8, scEnd.mem (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) =
      s18.mem (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [hscEnd_mem]
    have hnw : ¬Within (targetBalanceAddr m a) 8 (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) := by
      intro hw
      apply hTgtApartStack _ hw
      unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]
      have hsw := sp_sub_16_within hSpRam hj
      unfold Within at hsw; omega
    exact store64Mem_outside_addr s18.mem (addr (targetBalanceAddr m a)) _
      (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hTgtFit) _
      (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hnw)
  have hs19_1 : s19.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs19_eq, cpuPut_reg_eq]; rotate_left; { decide }
    rw [hscEnd_2]
    have h0 := hStkEnd_eq 0 (by decide); simp only [BitVec.add_zero] at h0
    have h1 := hStkEnd_eq 1 (by decide)
    have h2 := hStkEnd_eq 2 (by decide)
    have h3 := hStkEnd_eq 3 (by decide)
    have h4 := hStkEnd_eq 4 (by decide)
    have h5 := hStkEnd_eq 5 (by decide)
    have h6 := hStkEnd_eq 6 (by decide)
    have h7 := hStkEnd_eq 7 (by decide)
    have hread_eq : read64Mem scEnd.mem (e.cpu.reg 2#5 - 16#64) = read64Mem s18.mem (e.cpu.reg 2#5 - 16#64) := by
      simp only [read64Mem]
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rw [hread_eq, hs18_mem]
    have haddr : e.cpu.reg 2#5 - 16#64 = addr (e.cpu.reg 2#5 - 16#64).toNat := by
      apply BitVec.eq_of_toNat_eq
      change (e.cpu.reg 2#5 - 16#64).toNat = (BitVec.ofNat 64 (e.cpu.reg 2#5 - 16#64).toNat).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
    rw [haddr, read64Mem_eq_ofNat_u64At _ _ hSpSub_fit8, u64At_store64Mem _ _ _ hSpSub_fit8, BitVec.ofNat_toNat]; simp
  have hs19_2 : s19.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs19_eq, cpuPut_reg_ne, cpuAdvance_reg, hscEnd_2] <;> decide
  have hs19_10 : s19.reg 10#5 = 0#64 := by
    rw [hs19_eq, cpuPut_reg_ne, cpuAdvance_reg, hscEnd_10] <;> decide
  have hs19_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s19.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2
    have h0 := (lp64d_preserved_ne hr).1
    have hne1 := lp64d_preserved_ne_1 hr
    rw [hs19_eq, cpuPut_reg_ne _ h0 hne1, cpuAdvance_reg, hscEnd_pr r hr, hs18_pr r hr hr2]
  have hs19_mem : s19.mem = scEnd.mem := by rw [hs19_eq]; simp [cpuPut, cpuAdvance]
  -- Epilogue +22 (2B): c.addi16sp sp, 16
  obtain ⟨m20, he1, hb20, hv20⟩ := step_c_addi16sp m19 s19 e.base (tailOff a.preset + 22)
    (by omega) (by cases a.preset <;> decide) 0x0141#16
    ((half_linked_post a.preset hi20 lo12 (tailOff a.preset + 22) hPost22).trans (by cases a.preset <;> decide))
    (by decide) 0x10#6 (by decide) it8 rfl (dec_it8 m19 hb19.bare) hb19 hv19
    (hs19_mem ▸ hscEnd_pl) hImgRead hs19_pc (fun _ => by omega)
  let s20 := cpuStep s19 it8
  have hs20_eq : s20 = cpuPut (cpuAdvance s19 2) 2#5 (s19.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) := rfl
  have hs20_pc : s20.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 24) := by
    simp [s20, cpuStep, cpuPut, cpuAdvance, hs19_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs20_1 : s20.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs20_eq, cpuPut_reg_ne, cpuAdvance_reg, hs19_1] <;> decide
  have hs20_2 : s20.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs20_eq, cpuPut_reg_eq]; rotate_left; { decide }
    rw [hs19_2, show ((0x10#6 : BitVec 6).signExtend 64) = 16#64 from rfl, sp_sub_16_add_16]
  have hs20_10 : s20.reg 10#5 = 0#64 := by
    rw [hs20_eq, cpuPut_reg_ne, cpuAdvance_reg, hs19_10] <;> decide
  have hs20_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s20.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2
    have h0 := (lp64d_preserved_ne hr).1
    have hne2 := lp64d_preserved_ne_2 hr hr2
    rw [hs20_eq, cpuPut_reg_ne _ h0 hne2, cpuAdvance_reg]; exact hs19_pr r hr hr2
  have hs20_mem : s20.mem = scEnd.mem := by rw [hs20_eq]; simp [cpuPut, cpuAdvance, hs19_mem]
  -- Epilogue +24 (2B): c.jr ra
  obtain ⟨mFinal, he2, hbFinal, hvFinal⟩ := step_c_jr m20 s20 e.base (tailOff a.preset + 24)
    (by omega) (by cases a.preset <;> decide)
    ((half_linked_post a.preset hi20 lo12 (tailOff a.preset + 24) hPost24).trans (by cases a.preset <;> decide))
    hb20 hv20 (hs20_mem ▸ hscEnd_pl) hImgRead hs20_pc
    (fun hal => absurd hal (by rw [hs20_pc, pc_align4_false hBase4 (by omega) hBaseWin (by omega)]; decide))
    (by rw [hs20_1]; exact hAdm.raEven)
  let sFinal := cpuStep s20 it9
  have hsFinal_eq : sFinal = { cpuAdvance s20 2 with pc := s20.reg 1#5 &&& ~~~(1 : Addr) } := rfl
  have hsFinal_pc : sFinal.pc = e.cpu.reg 1#5 := by
    rw [hsFinal_eq]; dsimp only; rw [hs20_1, mask1_eq_of_even (e.cpu.reg 1#5) hAdm.raEven]
  have hsFinal_2 : sFinal.reg 2#5 = e.cpu.reg 2#5 := hs20_2
  have hsFinal_10 : sFinal.reg 10#5 = 0#64 := hs20_10
  have hsFinal_pr : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sFinal.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    hs20_pr
  have hsFinal_mem : sFinal.mem = scEnd.mem := hs20_mem
  let evEpi : List Event := [mkEvent scEnd it7, mkEvent s19 it8, mkEvent s20 it9]
  let evs : List Event := evsP ++ (evsTPre ++ (evsC ++ evEpi))
  have hWalk : SailDWalk e.canRead 0 e.sail e.cpu mFinal sFinal evs := by
    apply hWalkP
    apply hWalkTPre
    apply hWalkC
    exact .step (s1 := s19) rfl rfl he0 rfl hv19
      (.step (s1 := s20) rfl rfl he1 rfl hv20
        (.done rfl he2 rfl hvFinal))
  -- Memory proofs for `result` and `unchanged`
  have hs18_nonstk : ∀ p, ¬Contract.stack e p → s18.mem p = m p := by
    intro p hns
    rw [hs18_mem]
    apply store64Mem_outside_addr m _ _ hSpSub_fit8
    intro hw; apply hns; unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]
    unfold Within at hw; rw [hSpSub_nat] at hw; omega
  have hTgt_s18_eq : u64At s18.mem (targetBalanceAddr m a) = u64At m (targetBalanceAddr m a) := by
    apply u64At_eq_of_agree; intro j hj
    exact hs18_nonstk _ (hTgtApartStack _ (within_of_add hTgtFit hj))
  have hDlt_s18_eq : u64At s18.mem a.delta = u64At m a.delta := by
    apply u64At_eq_of_agree; intro j hj
    exact hs18_nonstk _ (hDltApartStack _ (within_of_add hDltFit hj))
  let newVal : BitVec 64 := BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) - u64At m a.delta)
  have hsFinal_nonstk : ∀ p, ¬Contract.stack e p → sFinal.mem p = store64Mem m (addr (targetBalanceAddr m a)) newVal p := by
    intro p hns
    rw [hsFinal_mem, hscEnd_mem, hTgt_s18_eq, hDlt_s18_eq]
    by_cases hw : Within (targetBalanceAddr m a) 8 p
    · unfold Within at hw
      have hnat := addr_toNat_eq_of_fits (by decide) hTgtFit
      have hlt : targetBalanceAddr m a + 8 ≤ 2 ^ 64 := hTgtFit
      have hp_eq : p = addr (targetBalanceAddr m a + (p.toNat - targetBalanceAddr m a)) := by
        apply BitVec.eq_of_toNat_eq
        change BitVec.toNat p = BitVec.toNat (BitVec.ofNat 64 (targetBalanceAddr m a + (p.toNat - targetBalanceAddr m a)))
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      dsimp only [newVal]
      rw [hp_eq, store64Mem_byte s18.mem _ _ hTgtFit (p.toNat - targetBalanceAddr m a) (by omega),
        store64Mem_byte m _ _ hTgtFit (p.toNat - targetBalanceAddr m a) (by omega)]
    · rw [store64Mem_outside_addr s18.mem (addr (targetBalanceAddr m a)) newVal
          (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hTgtFit) p
          (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hw),
        store64Mem_outside_addr m (addr (targetBalanceAddr m a)) newVal
          (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hTgtFit) p
          (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hw),
        hs18_nonstk p hns]
  let mClean := store64Mem m (addr (targetBalanceAddr m a)) newVal
  have hClean_ok : HoldsU64 mClean (targetBalanceAddr m a) (u64At m (targetBalanceAddr m a) - u64At m a.delta) := by
    refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Lantern.Reference.DecreaseBalance.u64At_lt m _), ?_⟩
    rw [u64At_store64Mem m _ newVal hTgtFit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Lantern.Reference.DecreaseBalance.u64At_lt m _))]
  have hClean_res : result m a Status.OK mClean := by
    apply result_of_write hEnt hClean_ok
    intro p hp
    exact store64Mem_outside_addr m (addr (targetBalanceAddr m a)) newVal
      (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hTgtFit) p
      (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hp)
  have hRes : result m a (sFinal.reg 10#5).toNat sFinal.mem := by
    rcases hClean_res with ⟨_, ⟨s', hexp, hsz, hvals⟩, hsame⟩
    refine ⟨by rw [hsFinal_10]; rfl, ⟨s', hexp, hsz, fun i hi => ?_⟩, ?_⟩
    · obtain ⟨hlt, hu⟩ := hvals i hi
      refine ⟨hlt, ?_⟩
      rw [← hu]
      apply u64At_eq_of_agree
      intro j hj
      have hbc : i < balancesCount m a := hsz ▸ hi
      have hbf := hEnt.2.2.2.2.1
      have hfiti : Fits (balanceAddr m a i) 8 := by unfold Fits balanceAddr at *; omega
      have hwi : Within (a.state + balancesPartOffset m a) (8 * balancesCount m a) (addr (balanceAddr m a i) + BitVec.ofNat 64 j) := by
        have hw := within_of_add hfiti hj
        unfold Within at hw ⊢; unfold balanceAddr at hw ⊢; omega
      exact hsFinal_nonstk _ (fun hs => (hAdm.stackApart _ hs).2.1 (Or.inr (Or.inl hwi)))
    · intro i hi
      have hsf := hEnt.2.1
      have hlt : a.state + i < 2 ^ 64 := by unfold Fits at hsf; omega
      have hwi : Within a.state (beaconStateMinBytes a.preset) (addr (a.state + i)) := by
        unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
      have heq := hsFinal_nonstk _ (fun hs => (hAdm.stackApart _ hs).2.1 (Or.inl hwi))
      exact heq.trans (hsame i hi)
  -- Reads, writes, calls, stack, steps
  have hEpiSp : ∀ ev ∈ evEpi, ev.sp = e.cpu.reg 2#5 ∨ ev.sp = e.cpu.reg 2#5 - 16#64 := by
    intro ev hev
    simp only [evEpi, mkEvent, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact Or.inr hscEnd_2
    · exact Or.inr hs19_2
    · exact Or.inl hs20_2
  have hEpiTgt : ∀ ev ∈ evEpi, ev.target = none := by
    intro ev hev
    simp only [evEpi, mkEvent, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> rfl
  have hSpEpi_filt :
      (DataAccess.addresses ⟨false, e.cpu.reg 2#5 - 16#64, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hs : Contract.stack e (e.cpu.reg 2#5 - 16#64 + BitVec.ofNat 64 j) := by
      unfold Contract.stack; rw [hBound, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]
      have hw := sp_sub_16_within hSpRam hj; unfold Within at hw; omega
    simp [hs]
  have hReadsEq : (Contract.project e sFinal evs).reads = expectedReads e m a := by
    change dataBytes e false (evsP ++ (evsTPre ++ (evsC ++ evEpi))) = expectedReads e m a
    simp only [dataBytes_append, hRdP, hRdTPre, hRdC, List.nil_append]
    have hEpiRd : dataBytes e false evEpi = [] := by
      simp [evEpi, dataBytes_eq_filter, mkEvent, dataAccessesAt, hscEnd_2, hSpEpi_filt]
    rw [hEpiRd, List.append_nil]
    dsimp only [expectedReads]; simp only [List.append_assoc]
  have hWritesEq : (Contract.project e sFinal evs).writes = expectedWrites e m a := by
    change dataBytes e true (evsP ++ (evsTPre ++ (evsC ++ evEpi))) = expectedWrites e m a
    simp only [dataBytes_append, hWrP, hWrTPre, hWrC, List.nil_append]
    have hEpiWr : dataBytes e true evEpi = [] := by
      simp [evEpi, dataBytes_eq_filter, mkEvent, dataAccessesAt]
    rw [hEpiWr, List.append_nil]; rfl
  have hCallsEq : (Contract.project e sFinal evs).calls = ["lantern_saturating_sub"] := by
    change calls e (evsP ++ (evsTPre ++ (evsC ++ evEpi))) = ["lantern_saturating_sub"]
    simp only [calls, List.filterMap_append]
    have hcP : evsP.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtP ev hev]
    have hcC : evsC.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtC ev hev]
    have hcEpi : evEpi.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hEpiTgt ev hev]
    have hcTP : evsTPre.filterMap (fun ev => ev.target.map e.calleeName) = ["lantern_saturating_sub"] := hClsTPre
    rw [hcP, hcTP, hcC, hcEpi]; simp
  have hStackEq : (Contract.project e sFinal evs).stack = 16 := by
    change stackUse e evs = 16
    unfold stackUse
    apply foldl_max_zero_16
    · intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨ev, hev, rfl⟩
      have hsp : ev.sp = e.cpu.reg 2#5 ∨ ev.sp = e.cpu.reg 2#5 - 16#64 := by
        simp only [evs, List.mem_append] at hev
        rcases hev with h1 | h2 | h3 | h4
        · exact hSpP ev h1
        · exact Or.inr (hSpTPre ev h2)
        · exact Or.inr (hSpC ev h3)
        · exact hEpiSp ev h4
      rcases hsp with h0 | h16
      · left; rw [h0]; simp
      · right; rw [h16]; change (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 16#64)).toNat = 16
        have hle : (e.cpu.reg 2#5 - 16#64) ≤ e.cpu.reg 2#5 :=
          BitVec.le_def.mpr (by rw [hSpSub_nat]; omega)
        rw [BitVec.toNat_sub_of_le hle, hSpSub_nat]; omega
    · simp only [List.mem_map]
      refine ⟨mkEvent scEnd it7, by simp [evs, evEpi], ?_⟩
      change (e.cpu.reg 2#5 - (mkEvent scEnd it7).sp).toNat = 16
      have hsp : (mkEvent scEnd it7).sp = e.cpu.reg 2#5 - 16#64 := hscEnd_2
      rw [hsp]
      have hle : (e.cpu.reg 2#5 - 16#64) ≤ e.cpu.reg 2#5 :=
        BitVec.le_def.mpr (by rw [hSpSub_nat]; omega)
      rw [BitVec.toNat_sub_of_le hle, hSpSub_nat]; omega
  have hStepExact : (Contract.project e sFinal evs).steps =
      (if u64At m (targetBalanceAddr m a) ≤ u64At m a.delta then 28 else 29) := by
    change (evsP ++ (evsTPre ++ (evsC ++ evEpi))).length = _
    simp only [List.length_append, hLenP, hLenTPre, hLenC, hTgt_s18_eq, hDlt_s18_eq]
    have hLenEpi : evEpi.length = 3 := rfl
    rw [hLenEpi]
    split <;> omega
  have hLenEq : (Contract.project e sFinal evs).steps ≤ stepBound m a := by
    rw [hStepExact]; change (if _ then 28 else 29) ≤ 29; split <;> omega
  have hRet : Contract.Returned e ⟨mFinal, sFinal⟩ := by
    refine ⟨hsFinal_pc, fun r hr => ?_⟩
    by_cases hr2 : r = 2
    · subst hr2; exact hsFinal_2
    · exact hsFinal_pr r hr hr2
  have hRunWrites : ∀ p ∈ (Contract.project e sFinal evs).writes, spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hWritesEq] at hp
    simp only [expectedWrites, DataAccess.addresses, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    exact Or.inl (within_of_add hTgtFit hj)
  have hRunReads : ∀ p ∈ (Contract.project e sFinal evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hReadsEq] at hp
    simp only [expectedReads, DataAccess.addresses, List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with (((⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩) | ⟨⟨j, hj, rfl⟩, _⟩) | ⟨⟨j, hj, rfl⟩, _⟩) | ⟨⟨j, hj, rfl⟩, _⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inl (within_of_add hEnt.2.2.2.2.2.2.1 hj))))
    · exact Or.inl (Or.inl (within_of_le_add (by omega)
        (by have := balancesOffset_fits a.preset; omega) hEnt.2.1 hj))
    · exact Or.inl (Or.inl (within_of_le_add (by omega)
        (by have := balancesOffset_fits a.preset; omega) hEnt.2.1 hj))
    · exact Or.inl (Or.inr (Or.inl (targetBalanceAddr_within_balances hEnt (within_of_add hTgtFit hj))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (within_of_add hDltFit hj))))
  have hMatch : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e sFinal evs) :=
    { result := hRes
      writes := hRunWrites
      reads := hRunReads
      unchanged := fun p hnw _ hns => by
        change sFinal.mem p = m p
        rw [hsFinal_nonstk p hns]
        exact store64Mem_outside_addr m (addr (targetBalanceAddr m a)) newVal
          (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hTgtFit) p
          (by rw [addr_toNat_eq_of_fits (by decide) hTgtFit]; exact hnw)
      rollback := fun hne => False.elim (hne (by change (sFinal.reg 10#5).toNat = 0; rw [hsFinal_10]; rfl))
      noFailedEffects := fun hne => False.elim (hne (by change (sFinal.reg 10#5).toNat = 0; rw [hsFinal_10]; rfl))
      calls := fun c hc => by rw [hCallsEq] at hc; simp only [List.mem_singleton] at hc; subst hc; simp [spec, DecreaseBalance.spec]
      stack := by rw [hStackEq]; exact Nat.le_refl _
      steps := hLenEq
      effects := rfl }
  exact ⟨mFinal, sFinal, evs, hWalk, hMatch, hRet, hReadsEq, hWritesEq, hCallsEq, hStackEq, hStepExact⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨_hFix, hAdm⟩, hPreset⟩
  obtain ⟨mf, f, evs, hWalk, hMatch, hRet, _⟩ := eval_fn e m a hent hAdm hPreset
  have hExecEq : e.execRun = SailDWalk e.canRead 0 := hPreset.2.2.2.2.2.2.1
  refine ⟨⟨⟨mf, f⟩, Contract.project e f evs, ⟨evs, hExecEq ▸ hWalk, rfl⟩⟩, ?_⟩
  rintro ⟨mf', f'⟩ run ⟨evs', hWalk', rfl⟩
  rw [hExecEq] at hWalk'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hWalk hWalk'
  exact ⟨hMatch, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨_hF1, hAdm1⟩, hPr1⟩ ⟨⟨_hF2, hAdm2⟩, hPr2⟩ hpub hsame hex1 hex2
  obtain ⟨mf1, f1', evs1', hW1', _, _, hrds1, hwrs1, hcls1, _hstk1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hAdm1 hPr1
  obtain ⟨mf2, f2', evs2', hW2', _, _, hrds2, hwrs2, hcls2, _hstk2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hAdm2 hPr2
  rcases hex1 with ⟨evs1, hW1, rfl⟩
  rcases hex2 with ⟨evs2, hW2, rfl⟩
  rw [hPr1.2.2.2.2.2.2.1] at hW1
  rw [hPr2.2.2.2.2.2.2.1] at hW2
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hW1' hW1
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hW2' hW2
  have hidx_eq : u64At m₁ a.index = u64At m₂ a.index := by
    apply u64At_eq_of_agree
    intro j hj
    exact hsame _ (Or.inr (Or.inr (Or.inl (within_of_add hent1.2.2.2.2.2.2.1 hj)))) (by dsimp [spec]; exact not_false)
  have hbo_eq : balancesPartOffset m₁ a = balancesPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    have hbf := balancesOffset_fits a.preset
    have hwin := within_of_le_add (a := a.state) (n := beaconStateMinBytes a.preset)
      (b := a.state + balancesOffset a.preset) (k := 8) (by omega) (by omega) hent1.2.1 hj
    exact hsame _ (Or.inl hwin) (by dsimp [spec]; exact not_false)
  have htgt_eq : targetBalanceAddr m₁ a = targetBalanceAddr m₂ a := by
    simp only [targetBalanceAddr, balanceAddr, hidx_eq, hbo_eq]
  have hbal_eq : u64At m₁ (targetBalanceAddr m₁ a) = u64At m₂ (targetBalanceAddr m₂ a) := by
    rw [← htgt_eq]
    apply u64At_eq_of_agree
    intro j hj
    exact hsame _ (Or.inr (Or.inl (targetBalanceAddr_within_balances hent1 (within_of_add (targetBalanceAddr_fits hent1) hj))))
      (by dsimp [spec]; exact not_false)
  have hdlt_eq : u64At m₁ a.delta = u64At m₂ a.delta := by
    apply u64At_eq_of_agree
    intro j hj
    exact hsame _ (Or.inr (Or.inr (Or.inr (within_of_add hent1.2.2.2.2.2.2.2.2.2.1 hj)))) (by dsimp [spec]; exact not_false)
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, hcls1.trans hcls2.symm, rfl, ?_⟩
  · rw [hrds1, hrds2]; simp only [expectedReads, htgt_eq, hpf]
  · rw [hwrs1, hwrs2]; simp only [expectedWrites, htgt_eq, hpf]
  · rw [hstp1, hstp2, hbal_eq, hdlt_eq]

namespace Witness

private def wBase : Addr := 0x80001000#64
private def wCalleeBase : Addr := 0x80002000#64
private def wHi20 : BitVec 20 := 1#20
private def wLo12 : BitVec 12 := 0xfd6#12
private def wSp : Addr := 0x80008000#64
private def wRa : Addr := 0x80004000#64
private def wArgs : Args := ⟨.minimal, 0x80010000, 0x80020000, 0x80030000⟩

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  if n = 1 then
    (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001038) ||
    (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002014) ||
    (0x80007ff0 ≤ p.toNat ∧ p.toNat < 0x80008000) ||
    (0x80010000 ≤ p.toNat ∧ p.toNat < 0x80012008) ||
    (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008) ||
    (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008)
  else false

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  if n = 1 then
    (0x80007ff0 ≤ p.toNat ∧ p.toNat < 0x80008000) ||
    (0x80012000 ≤ p.toNat ∧ p.toNat < 0x80012008)
  else false

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001038 then
    linkedByte .minimal wHi20 wLo12 (p.toNat - 0x80001000)
  else if 0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002014 then
    calleeByte (p.toNat - 0x80002000)
  else if p = 0x80011139#64 then 0x20#8
  else if p = 0x80011140#64 then 0x01#8
  else 0#8

private def insertBytes (f : Nat → BitVec 8) (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertBytes f m base n).insert (base + n) (f n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  ((insertZeros (insertZeros (insertZeros (insertZeros
    (insertBytes calleeByte (insertBytes (linkedByte .minimal wHi20 wLo12) {} 0x80001000 56) 0x80002000 20)
    0x80007ff0 16) 0x80010000 0x2008) 0x80020000 8) 0x80030000 8).insert
    0x80011139 0x20#8).insert 0x80011140 0x01#8

private theorem insertBytes_get (f : Nat → BitVec 8) (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertBytes f m base n)[k]? =
      if base ≤ k ∧ k < base + n then some (f (k - base)) else m[k]?
  | 0, k => by
    simp only [insertBytes]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertBytes, Std.ExtHashMap.getElem?_insert, insertBytes_get f m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have h2 : k - base = n := by omega
      have hbeq : ((base + n == k) = true) := beq_iff_eq.mpr hk
      simp [hbeq, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      have hbeq : ¬((base + n == k) = true) := by simp [beq_iff_eq, hk]
      simp [hbeq, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n)[k]? =
      if base ≤ k ∧ k < base + n then some 0#8 else m[k]?
  | 0, k => by
    simp only [insertZeros]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertZeros, Std.ExtHashMap.getElem?_insert, insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have hbeq : ((base + n == k) = true) := beq_iff_eq.mpr hk
      simp [hbeq, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      have hbeq : ¬((base + n == k) = true) := by simp [beq_iff_eq, hk]
      simp [hbeq, hiff]

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  change wInitMem[p.toNat]? = some (wRefMem p)
  simp only [wInitMem, Std.ExtHashMap.getElem?_insert, insertZeros_get, insertBytes_get]
  simp only [wCanRead, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hp
  by_cases h40 : p = 0x80011140#64
  · subst h40; simp [wRefMem]
  · have h40ne : (0x80011140 : Nat) ≠ p.toNat := by
      intro heq; apply h40; apply BitVec.eq_of_toNat_eq; exact heq.symm
    have h40b : (0x80011140 == p.toNat) = false := beq_false_of_ne h40ne
    by_cases h39 : p = 0x80011139#64
    · subst h39; simp [wRefMem]
    · have h39ne : (0x80011139 : Nat) ≠ p.toNat := by
        intro heq; apply h39; apply BitVec.eq_of_toNat_eq; exact heq.symm
      have h39b : (0x80011139 == p.toNat) = false := beq_false_of_ne h39ne
      rcases hp with ((((hCode | hCal) | hStk) | hState) | hIdx) | hDlt
      · have h0 : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 56 := hCode
        have hc : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 20) := by omega
        have hs : ¬(0x80007ff0 ≤ p.toNat ∧ p.toNat < 0x80007ff0 + 16) := by omega
        have h1 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x2008) := by omega
        have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
        have h3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
        simp only [h40b, h39b, Bool.false_eq_true, ↓reduceIte, h3, h2, h1, hs, hc, h0, and_self]
        dsimp only [wRefMem]
        simp only [hCode.1, hCode.2, and_self, ↓reduceIte]
      · have hc : 0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002000 + 20 := hCal
        have hs : ¬(0x80007ff0 ≤ p.toNat ∧ p.toNat < 0x80007ff0 + 16) := by omega
        have h1 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x2008) := by omega
        have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
        have h3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
        simp only [h40b, h39b, Bool.false_eq_true, ↓reduceIte, h3, h2, h1, hs, hc, and_self]
        dsimp only [wRefMem]
        simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001038) by omega,
          hCal.1, hCal.2, and_self, ↓reduceIte]
      · have hs : 0x80007ff0 ≤ p.toNat ∧ p.toNat < 0x80007ff0 + 16 := hStk
        have h1 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x2008) := by omega
        have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
        have h3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
        simp only [h40b, h39b, Bool.false_eq_true, ↓reduceIte, h3, h2, h1, hs, and_self]
        dsimp only [wRefMem]
        simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001038) by omega,
          show ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002014) by omega, h39, h40, ↓reduceIte]
      · have h1 : 0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x2008 := hState
        have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
        have h3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
        simp only [h40b, h39b, Bool.false_eq_true, ↓reduceIte, h3, h2, h1, and_self]
        dsimp only [wRefMem]
        simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001038) by omega,
          show ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002014) by omega, h39, h40, ↓reduceIte]
      · have h2 : 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8 := hIdx
        have h3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
        simp only [h40b, h39b, Bool.false_eq_true, ↓reduceIte, h3, h2, and_self]
        dsimp only [wRefMem]
        simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001038) by omega,
          show ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002014) by omega, h39, h40, ↓reduceIte]
      · have h3 : 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 := hDlt
        simp only [h40b, h39b, Bool.false_eq_true, ↓reduceIte, h3, and_self]
        dsimp only [wRefMem]
        simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001038) by omega,
          show ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002014) by omega, h39, h40, ↓reduceIte]

private def wRegs : Reg → Addr
  | 1#5  => wRa
  | 2#5  => wSp
  | 10#5 => addr wArgs.state
  | 11#5 => addr wArgs.index
  | 12#5 => addr wArgs.delta
  | _    => 0#64

private def wCpu : CPU :=
  { pc := wBase, regs := wRegs, mem := wRefMem }

private def wSail : SailMachine :=
  scalarStateInit wCpu.pc wCpu.reg wInitMem

private theorem wSail_board : ScalarBoard wSail :=
  scalarStateInit_board wCpu.pc wCpu.reg wInitMem

private theorem wSail_regs : RegistersAgree wSail wCpu :=
  scalarStateInit_regsAgree wCpu wInitMem

private def wEnv : Env :=
  { sail := wSail
    cpu := wCpu
    base := wBase
    textBytes := 56
    entryOffset := 0
    bound := 16
    calleeName := fun p => if p = wCalleeBase then "lantern_saturating_sub" else ""
    view := StateAgrees wCanRead wSail wCpu
    board := ScalarBoard wSail
    placed := RAMWindow wBase 56 ∧ wBase.toNat % 4 = 0 ∧
      ∀ i < 56, wCpu.mem (wBase + BitVec.ofNat 64 i) = linkedByte .minimal wHi20 wLo12 i
    imageRead := ∀ q, Contract.image
      { sail := wSail, cpu := wCpu, base := wBase, textBytes := 56, entryOffset := 0, bound := 16,
        calleeName := fun p => if p = wCalleeBase then "lantern_saturating_sub" else "",
        view := True, board := True, placed := True, imageRead := True,
        canRead := wCanRead, canWrite := wCanWrite, execRun := SailDWalk wCanRead 0 } q →
      wCanRead q 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailDWalk wCanRead 0 }

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hbo : balancesPartOffset Witness.wRefMem Witness.wArgs = 0x2000 := by
    simp [balancesPartOffset, balancesOffset, u64At, readLE, byteAt, addr, Lantern.Reference.addr,
      Witness.wArgs, Witness.wRefMem]; decide
  have hcnt : balancesCount Witness.wRefMem Witness.wArgs = 1 := by
    simp [balancesCount, balancesOffset, u64At, readLE, byteAt, addr, Lantern.Reference.addr,
      Witness.wArgs, Witness.wRefMem]; decide
  have hidx : u64At Witness.wRefMem Witness.wArgs.index = 0 := by
    simp [u64At, readLE, byteAt, addr, Lantern.Reference.addr, Witness.wArgs, Witness.wRefMem]
  have hdlt : u64At Witness.wRefMem Witness.wArgs.delta = 0 := by
    simp [u64At, readLE, byteAt, addr, Lantern.Reference.addr, Witness.wArgs, Witness.wRefMem]
  refine ⟨Witness.wEnv, Witness.wRefMem, Witness.wArgs, ?_, ?_⟩
  · refine ⟨by decide, by unfold Fits Witness.wArgs beaconStateMinBytes; decide,
      by rw [hbo], by rw [hbo]; dsimp [Witness.wArgs, beaconStateMinBytes]; decide,
      by rw [hbo, hcnt]; unfold Fits Witness.wArgs; decide,
      by decide, by unfold Fits Witness.wArgs; decide,
      by rw [hidx, hcnt]; omega,
      by decide, by unfold Fits Witness.wArgs; decide,
      Or.inl (by rw [hbo, hcnt]; dsimp [Witness.wArgs]; decide),
      Or.inl (by rw [hbo, hcnt]; dsimp [Witness.wArgs]; decide)⟩
  · have hPres : HasCalleePreset Witness.wEnv .minimal := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun q hq => by
          change Witness.wCanRead q 1 = true at hq
          simp only [Witness.wCanRead, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hq
          unfold RAMWindow; omega,
        rfl, Witness.wCalleeBase, Witness.wHi20, Witness.wLo12, rfl, rfl, by decide, rfl,
        ⟨by decide, by decide⟩, by decide,
        fun j hj => by
          have hj64 : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hnat : (Witness.wCalleeBase + BitVec.ofNat 64 j).toNat = 0x80002000 + j := by
            rw [Witness.wCalleeBase, BitVec.toNat_add, hj64]
            simp [Nat.mod_eq_of_lt (by omega : 0x80002000 + j < 2 ^ 64)]
          change Witness.wCanRead _ 1 = true
          simp only [Witness.wCanRead, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
          left; left; left; left; right; rw [hnat]; omega,
        fun q hq => by
          change 0x80002000 ≤ q.toNat ∧ q.toNat < 0x80002000 + 20 at hq
          refine ⟨?_, ?_, ?_, ?_⟩
          · change Witness.wCanRead q 1 = true
            simp only [Witness.wCanRead, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
            left; left; left; left; right; omega
          · change ¬(0x80008000 - 16 ≤ q.toNat ∧ q.toNat < 0x80008000); omega
          · change ¬(0x80001000 ≤ q.toNat ∧ q.toNat < 0x80001000 + 56); omega
          · change ¬(Witness.wCanWrite q 1 = true)
            simp only [Witness.wCanWrite, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
            omega,
        fun i hi => by
          have hi64 : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hnat : (Witness.wCalleeBase + BitVec.ofNat 64 i).toNat = 0x80002000 + i := by
            rw [Witness.wCalleeBase, BitVec.toNat_add, hi64]
            simp [Nat.mod_eq_of_lt (by omega : 0x80002000 + i < 2 ^ 64)]
          have h1 : ¬(0x80001000 ≤ 0x80002000 + i ∧ 0x80002000 + i < 0x80001038) := by omega
          have h2 : 0x80002000 ≤ 0x80002000 + i ∧ 0x80002000 + i < 0x80002014 := by omega
          change Witness.wRefMem (Witness.wCalleeBase + BitVec.ofNat 64 i) = calleeByte i
          simp [Witness.wRefMem, hnat, h1, h2]⟩
    refine ⟨⟨⟨.minimal, hPres⟩, ?_⟩, hPres⟩
    · exact
        { board := Witness.wSail_board
          view := ⟨Witness.wSail_regs, Witness.wInitMem_get⟩
          placed := ⟨⟨by decide, by decide⟩, by decide, fun i hi => by
            change Witness.wRefMem (Witness.wBase + BitVec.ofNat 64 i) = linkedByte .minimal Witness.wHi20 Witness.wLo12 i
            have hi64 : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hnat : (Witness.wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
              rw [Witness.wBase, BitVec.toNat_add, hi64]
              simp [Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
            have h1 : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001038 := by omega
            simp [Witness.wRefMem, hnat, h1]⟩
          imageRead := fun q hq => by
            change 0x80001000 ≤ q.toNat ∧ q.toNat < 0x80001000 + 56 at hq
            change Witness.wCanRead q 1 = true
            simp only [Witness.wCanRead, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
            left; left; left; left; left; omega
          memory := fun _ => rfl
          pc := rfl
          argCount := by decide
          argRegs := fun i hi => by
            match i with
            | 0 => rfl
            | 1 => rfl
            | 2 => rfl
          argFit := fun x hx => by
            simp only [argsList, DecreaseBalance.argsList, Witness.wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> decide
          spAligned := by decide
          stackBound := rfl
          stackRAM := by decide
          raEven := by decide
          stackApart := fun p hp => by
            change 0x80008000 - 16 ≤ p.toNat ∧ p.toNat < 0x80008000 at hp
            refine ⟨?_, ?_, ?_⟩
            · change ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 56); omega
            · intro hr
              change DecreaseBalance.readable Witness.wRefMem Witness.wArgs p at hr
              unfold DecreaseBalance.readable at hr
              rcases hr with hw | hw | hw | hw
              · change 0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x1be8 at hw; omega
              · rw [hbo, hcnt] at hw; change 0x80010000 + 0x2000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x2000 + 8 at hw; omega
              · change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8 at hw; omega
              · change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 at hw; omega
            · intro hw
              change Within (targetBalanceAddr Witness.wRefMem Witness.wArgs) 8 p at hw
              unfold targetBalanceAddr balanceAddr at hw
              rw [hbo, hidx] at hw
              change 0x80010000 + 0x2000 + 8 * 0 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x2000 + 8 * 0 + 8 at hw
              omega
          dataApart := fun p hp him => by
            change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 56 at him
            change Within (targetBalanceAddr Witness.wRefMem Witness.wArgs) 8 p at hp
            unfold targetBalanceAddr balanceAddr at hp
            rw [hbo, hidx] at hp
            change 0x80010000 + 0x2000 + 8 * 0 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x2000 + 8 * 0 + 8 at hp
            omega
          stackPerm := fun p hp => by
            change 0x80008000 - 16 ≤ p.toNat ∧ p.toNat < 0x80008000 at hp
            change Witness.wCanRead p 1 = true ∧ Witness.wCanWrite p 1 = true
            simp only [Witness.wCanRead, Witness.wCanWrite, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨Or.inl (Or.inl (Or.inl (Or.inr hp))), Or.inl hp⟩
          readPerm := fun p hp => by
            change DecreaseBalance.readable Witness.wRefMem Witness.wArgs p at hp
            unfold DecreaseBalance.readable at hp
            change Witness.wCanRead p 1 = true
            simp only [Witness.wCanRead, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
            rcases hp with hw | hw | hw | hw
            · left; left; right; change 0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x1be8 at hw; omega
            · left; left; right; rw [hbo, hcnt] at hw; change 0x80010000 + 0x2000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x2000 + 8 at hw; omega
            · left; right; change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8 at hw; omega
            · right; change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 at hw; omega
          writePerm := fun p hp => by
            change Within (targetBalanceAddr Witness.wRefMem Witness.wArgs) 8 p at hp
            unfold targetBalanceAddr balanceAddr at hp
            rw [hbo, hidx] at hp
            change 0x80010000 + 0x2000 + 8 * 0 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x2000 + 8 * 0 + 8 at hp
            change Witness.wCanRead p 1 = true ∧ Witness.wCanWrite p 1 = true
            simp only [Witness.wCanRead, Witness.wCanWrite, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨Or.inl (Or.inl (Or.inr (by omega))), Or.inr hp⟩ }

end Lantern.RISCV64.lantern_decrease_balance
end