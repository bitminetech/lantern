import LanternReference.Common
import LanternReference.ComputeEpochAtSlot
import LanternReference.GetCurrentEpoch
import LanternReference.GetPreviousEpoch
import LanternReference.GetFinalityDelay
import LanternReference.IsInInactivityLeak
import LanternModels.RISCV64.lantern_compute_epoch_at_slotImage
import LanternModels.RISCV64.lantern_get_current_epochImage
import LanternModels.RISCV64.lantern_saturating_subImage
import LanternModels.RISCV64.lantern_get_previous_epochImage
import LanternModels.RISCV64.lantern_get_finality_delayImage
import LanternModels.RISCV64.lantern_is_in_inactivity_leakImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_compute_epoch_at_slot.Equal
import LanternProofs.RISCV64.lantern_get_current_epoch.Equal
import LanternProofs.RISCV64.lantern_saturating_sub.Equal
import LanternProofs.RISCV64.lantern_get_previous_epoch.Equal
import LanternProofs.RISCV64.lantern_get_finality_delay.Equal

/-!
RISC-V (`RV64GC`, LP64D) `equal`, `publicTrace`, and `nonVacuity` proofs for
`lantern_is_in_inactivity_leak` on the built-code image
`Lantern.Models.RISCV64.lantern_is_in_inactivity_leak.{bytes0, relocations0}`,
composing `Lantern.RISCV64.lantern_get_finality_delay.equal` across
`auipc ra, hiFd; jalr ra, loFd(ra)` (`R_RISCV_CALL_PLT` at `+0x8`).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_in_inactivity_leak

open LeanRV64D LeanRV64D.Functions
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_in_inactivity_leak
open Lantern.Reference
open Lantern.Reference.IsInInactivityLeak
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData

private abbrev CompBytes (p : Preset) : ByteArray :=
  _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p

private abbrev fdPresetBytes : Preset → ByteArray :=
  _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.presetBytes

private abbrev fdTextAlignedBytes : Preset → Nat :=
  _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.textAlignedBytes

private abbrev fdTailOff : Preset → Nat :=
  _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.tailOff

private abbrev fdLinkedByte : Preset → BitVec 20 → BitVec 12 → Nat → BitVec 8 :=
  _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 72

/-! ## Linked Built-Code Image (`bytes0` + `R_RISCV_CALL_PLT` at `+0x8`) -/

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| (0x00000097#32 : BitVec 32)

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| (0x000080e7#32 : BitVec 32)

def linkedByte (hiFd : BitVec 20) (loFd : BitVec 12) (i : Nat) : BitVec 8 :=
  let w8 := auipcWord hiFd
  let w12 := jalrWord loFd
  if i = 8 then w8.extractLsb' 0 8
  else if i = 9 then w8.extractLsb' 8 8
  else if i = 10 then w8.extractLsb' 16 8
  else if i = 11 then w8.extractLsb' 24 8
  else if i = 12 then w12.extractLsb' 0 8
  else if i = 13 then w12.extractLsb' 8 8
  else if i = 14 then w12.extractLsb' 16 8
  else if i = 15 then w12.extractLsb' 24 8
  else bytes0[i]!.toBitVec

private def cregReg : cregidx → Reg
  | .Cregidx r => BitVec.ofNat 5 (8 + r.toNat)

private abbrev i0 : instruction := .Make_instruction_C (.C_ADDI (0x20#6, .Regidx 2#5))
private abbrev i1 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 1#5))
private abbrev i2 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5))
private abbrev i3 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 2#8))
private abbrev i4 (hiFd : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hiFd, .Regidx 1#5, .AUIPC))
private abbrev i5 (loFd : BitVec 12) : instruction := .Make_instruction_J (.JALR (loFd, .Regidx 1#5, .Regidx 1#5))
private abbrev i6 : instruction := .Make_instruction_C (.C_LDSP (1#6, .Regidx 12#5))
private abbrev i7 : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 13#5))
private abbrev i8 : instruction := .Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 13#5, .Regidx 12#5, .SLTU))
private abbrev i9 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5))
private abbrev i10 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev i11 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i12 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 1#5))
private abbrev i13 : instruction := .Make_instruction_C (.C_ADDI16SP 2#6)
private abbrev i14 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private abbrev fInst0 : instruction := .Make_instruction_C (.C_ADDI16SP 61#6)
private abbrev fInst1 : instruction := .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5))
private abbrev fInst2 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5))
private abbrev fInst3 : instruction := .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5))
private abbrev fInst4 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 4#8))
private abbrev fInst5 (hi0 : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi0, .Regidx 1#5, .AUIPC))
private abbrev fInst6 (lo0 : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo0, .Regidx 1#5, .Regidx 1#5))
private abbrev fInst7 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 10#5))
private abbrev fInst8 : instruction := .Make_instruction_C (.C_LDSP (1#6, .Regidx 11#5))
private abbrev fInst9 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 12#5))
private abbrev fInstMain10 : instruction := .Make_instruction_U (.UTYPE (0x00290#20, .Regidx 17#5, .LUI))
private abbrev fInstMain11 : instruction := .Make_instruction_I (.ITYPE (0x1c0#12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev fInstMin10 : instruction := .Make_instruction_C (.C_LUI (2#6, .Regidx 17#5))
private abbrev fInstMin11 : instruction := .Make_instruction_I (.ITYPE (0xbc0#12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev fInst12 : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev fInst13 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 13#5, false, 8))
private abbrev fInst14 : instruction := .Make_instruction_C (.C_SUB (.Cregidx 4#3, .Cregidx 5#3))
private abbrev fInst15 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev fInst16 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev fInst17 : instruction := .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5))
private abbrev fInst18 : instruction := .Make_instruction_C (.C_ADDI16SP 3#6)
private abbrev fInst19 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private abbrev pInst0 : instruction := .Make_instruction_C (.C_ADDI16SP 61#6)
private abbrev pInst1 : instruction := .Make_instruction_C (.C_SDSP (4#6, .Regidx 1#5))
private abbrev pInst2 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5))
private abbrev pInst3 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 2#8))
private abbrev pInst4 (hi1 : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi1, .Regidx 1#5, .AUIPC))
private abbrev pInst5 (lo1 : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo1, .Regidx 1#5, .Regidx 1#5))
private abbrev pInst6 : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 5#5))
private abbrev pInst7 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 5#5))
private abbrev pInst8 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 2#3, 2#8))
private abbrev pInst9 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 4#8))
private abbrev pInst10 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 12#5))
private abbrev pInst11 (hi2 : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi2, .Regidx 1#5, .AUIPC))
private abbrev pInst12 (lo2 : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo2, .Regidx 1#5, .Regidx 1#5))
private abbrev pInst13 : instruction := .Make_instruction_C (.C_LDSP (4#6, .Regidx 1#5))
private abbrev pInst14 : instruction := .Make_instruction_C (.C_ADDI16SP 3#6)
private abbrev pInst15 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private abbrev c1Inst0 : instruction := .Make_instruction_C (.C_ADDI (0x30#6, .Regidx 2#5))
private abbrev c1Inst1 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5))
private abbrev c1Inst2 : instruction := .Make_instruction_I (.ITYPE (0x030#12, .Regidx 10#5, .Regidx 10#5, .ADDI))
private abbrev c1Inst3 (hi3 : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi3, .Regidx 1#5, .AUIPC))
private abbrev c1Inst4 (lo3 : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo3, .Regidx 1#5, .Regidx 1#5))
private abbrev c1Inst5 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5))
private abbrev c1Inst6 : instruction := .Make_instruction_C (.C_ADDI (0x10#6, .Regidx 2#5))
private abbrev c1Inst7 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private abbrev c3Inst0 : instruction := .Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))
private abbrev c3Inst1 (p : Preset) : instruction :=
  .Make_instruction_C (.C_SRLI (if p = .mainnet then 5#6 else 3#6, ⟨4#3⟩))
private abbrev c3Inst2 : instruction := .Make_instruction_C (.C_SD (0#5, ⟨3#3⟩, ⟨4#3⟩))
private abbrev c3Inst3 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev c3Inst4 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private abbrev c2Inst0 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i0
private abbrev c2Inst1 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i1
private abbrev c2Inst2 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i2
private abbrev c2Inst3 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i3
private abbrev c2Inst4 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i4
private abbrev c2Inst5 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i5
private abbrev c2Inst6 : instruction := _root_.Lantern.RISCV64.lantern_saturating_sub.i6
private abbrev c2Inst7 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

/-! ## CPU Transition & DWalk Semantics -/

private abbrev store64Mem := _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.store64Mem

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 1#5)) => [⟨true, s.reg 2#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5)) => [⟨true, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 12#5)) => [⟨false, s.reg 2#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5)) => [⟨false, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 1#5)) => [⟨false, s.reg 2#5 + 16#64, 8⟩]
  | i => _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt s i

def targetAt (s : CPU) : instruction → Option Addr :=
  _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.targetAt s

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

def isCall : instruction → Bool := _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.isCall
def isRet : instruction → Bool := _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.isRet

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI (0x20#6, .Regidx 2#5)) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 - 32#64)
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 1#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 16#64) (s.reg 1#5) }
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 11#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5) (s.reg 11#5) }
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 2#8)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 2#5 + 8#64)
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 2#5 + 8#64))
  | .Make_instruction_C (.C_LI (4#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 4#64
  | .Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 13#5, .Regidx 12#5, .SLTU)) =>
      cpuPut (cpuAdvance s 4) 12#5 (if (s.reg 13#5).toNat < (s.reg 12#5).toNat then 1 else 0)
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 2#5))
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 1#5)) =>
      cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 16#64))
  | .Make_instruction_C (.C_ADDI16SP 2#6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + 32#64)
  | i => _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.cpuStep s i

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

private theorem isRet_ne_isCall {i : instruction} (hr : isRet i = true) (hc : isCall i = true) : False := by
  cases i <;> simp [isRet, isCall,
    _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.isRet,
    _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.isCall,
    _root_.Lantern.RISCV64.lantern_get_previous_epoch.isRet,
    _root_.Lantern.RISCV64.lantern_get_previous_epoch.isCall,
    _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.isRet,
    _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.isCall] at hr hc

private theorem SailDWalk.unique {canRead : Addr → Nat → Bool} :
    ∀ {d : Nat} {m : SailMachine} {s : CPU}
      {m₁' m₂' : SailMachine} {s₁' s₂' : CPU} {evs₁ evs₂ : List Event},
      SailDWalk canRead d m s m₁' s₁' evs₁ →
      SailDWalk canRead d m s m₂' s₂' evs₂ →
      m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  intro d m s m₁' m₂' s₁' s₂' evs₁ evs₂ h₁
  induction h₁ generalizing m₂' s₂' evs₂ with
  | done hret hstep hs _ =>
    intro h₂
    cases h₂ with
    | done _ hstep₂ hs₂ _ =>
      have h := hstep.symm.trans hstep₂
      cases h
      exact ⟨rfl, hs.trans hs₂.symm, rfl⟩
    | call hcall₂ hstep₂ _ _ _ =>
      have h := hstep.symm.trans hstep₂
      cases h
      exact absurd hcall₂ (fun hc => isRet_ne_isCall hret hc)
    | step _ hret₂ hstep₂ _ _ _ =>
      have h := hstep.symm.trans hstep₂
      cases h
      exact absurd hret (by simp [hret₂])
  | ret hret hstep hs _ _ ih =>
    intro h₂
    cases h₂ with
    | ret _ hstep₂ hs₂ _ hw₂ =>
      have h := hstep.symm.trans hstep₂
      cases h
      have hsEq := hs.trans hs₂.symm
      cases hsEq
      obtain ⟨rfl, rfl, rfl⟩ := ih hw₂
      exact ⟨rfl, rfl, rfl⟩
    | call hcall₂ hstep₂ _ _ _ =>
      have h := hstep.symm.trans hstep₂
      cases h
      exact absurd hcall₂ (fun hc => isRet_ne_isCall hret hc)
    | step _ hret₂ hstep₂ _ _ _ =>
      have h := hstep.symm.trans hstep₂
      cases h
      exact absurd hret (by simp [hret₂])
  | call hcall hstep hs _ _ ih =>
    intro h₂
    cases h₂ with
    | done hret₂ hstep₂ _ _ =>
      have h := hstep.symm.trans hstep₂
      cases h
      exact absurd hcall (fun hc => isRet_ne_isCall hret₂ hc)
    | ret hret₂ hstep₂ _ _ _ =>
      have h := hstep.symm.trans hstep₂
      cases h
      exact absurd hcall (fun hc => isRet_ne_isCall hret₂ hc)
    | call _ hstep₂ hs₂ _ hw₂ =>
      have h := hstep.symm.trans hstep₂
      cases h
      have hsEq := hs.trans hs₂.symm
      cases hsEq
      obtain ⟨rfl, rfl, rfl⟩ := ih hw₂
      exact ⟨rfl, rfl, rfl⟩
    | step hcall₂ _ hstep₂ _ _ _ =>
      have h := hstep.symm.trans hstep₂
      cases h
      exact absurd hcall (by simp [hcall₂])
  | step hcall hret hstep hs _ _ ih =>
    intro h₂
    cases h₂ with
    | done hret₂ hstep₂ _ _ =>
      have h := hstep.symm.trans hstep₂
      cases h
      exact absurd hret₂ (by simp [hret])
    | ret hret₂ hstep₂ _ _ _ =>
      have h := hstep.symm.trans hstep₂
      cases h
      exact absurd hret₂ (by simp [hret])
    | call hcall₂ hstep₂ _ _ _ =>
      have h := hstep.symm.trans hstep₂
      cases h
      exact absurd hcall₂ (by simp [hcall])
    | step _ _ hstep₂ hs₂ _ hw₂ =>
      have h := hstep.symm.trans hstep₂
      cases h
      have hsEq := hs.trans hs₂.symm
      cases hsEq
      obtain ⟨rfl, rfl, rfl⟩ := ih hw₂
      exact ⟨rfl, rfl, rfl⟩

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ q, image e q → e.canRead q 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  ∃ fdBase c0Base c1Base c2Base c3Base : Addr,
    ∃ (hiFd hi0 hi1 hi2 hi3 : BitVec 20) (loFd lo0 lo1 lo2 lo3 : BitVec 12),
      relocations0 = [{ offset := 8, target := "lantern_get_finality_delay", kind := "R_RISCV_CALL_PLT" }] ∧
      e.calleeName fdBase = "lantern_get_finality_delay" ∧
      e.calleeName c0Base = "lantern_get_previous_epoch" ∧
      e.calleeName c1Base = "lantern_get_current_epoch" ∧
      e.calleeName c2Base = "lantern_saturating_sub" ∧
      e.calleeName c3Base = "lantern_compute_epoch_at_slot" ∧
      e.base + 8#64 + hiFd.signExtend 64 <<< 12 + loFd.signExtend 64 = fdBase ∧
      fdBase + 10#64 + hi0.signExtend 64 <<< 12 + lo0.signExtend 64 = c0Base ∧
      c0Base + 8#64 + hi1.signExtend 64 <<< 12 + lo1.signExtend 64 = c1Base ∧
      c0Base + 26#64 + hi2.signExtend 64 <<< 12 + lo2.signExtend 64 = c2Base ∧
      c1Base + 8#64 + hi3.signExtend 64 <<< 12 + lo3.signExtend 64 = c3Base ∧
      e.placed = (RAMWindow e.base 36 ∧
        e.base.toNat % 4 = 0 ∧
        (∀ j < 36, e.canRead (e.base + BitVec.ofNat 64 j) 1 = true) ∧
        ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hiFd loFd i) ∧
      RAMWindow fdBase (fdTextAlignedBytes p) ∧ fdBase.toNat % 4 = 0 ∧
      (∀ j < fdTextAlignedBytes p, e.canRead (fdBase + BitVec.ofNat 64 j) 1 = true) ∧
      (∀ q, Within fdBase.toNat (fdTextAlignedBytes p) q →
        e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
      (∀ i < (fdPresetBytes p).size, e.cpu.mem (fdBase + BitVec.ofNat 64 i) = fdLinkedByte p hi0 lo0 i) ∧
      RAMWindow c0Base 40 ∧ c0Base.toNat % 4 = 0 ∧
      (∀ j < 40, e.canRead (c0Base + BitVec.ofNat 64 j) 1 = true) ∧
      (∀ q, Within c0Base.toNat 40 q →
        e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧
        ¬Within fdBase.toNat (fdTextAlignedBytes p) q ∧ ¬e.canWrite q 1 = true) ∧
      (∀ i < 40, e.cpu.mem (c0Base + BitVec.ofNat 64 i) =
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte hi1 lo1 hi2 lo2 i) ∧
      RAMWindow c1Base 24 ∧ c1Base.toNat % 4 = 0 ∧
      (∀ j < 24, e.canRead (c1Base + BitVec.ofNat 64 j) 1 = true) ∧
      (∀ q, Within c1Base.toNat 24 q →
        e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧
        ¬Within fdBase.toNat (fdTextAlignedBytes p) q ∧
        ¬Within c0Base.toNat 40 q ∧ ¬e.canWrite q 1 = true) ∧
      (∀ i < 22, e.cpu.mem (c1Base + BitVec.ofNat 64 i) =
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i) ∧
      RAMWindow c3Base 12 ∧ c3Base.toNat % 4 = 0 ∧
      (∀ j < 12, e.canRead (c3Base + BitVec.ofNat 64 j) 1 = true) ∧
      (∀ q, Within c3Base.toNat 10 q →
        e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧
        ¬Within fdBase.toNat (fdTextAlignedBytes p) q ∧
        ¬Within c0Base.toNat 40 q ∧ ¬Within c1Base.toNat 24 q ∧ ¬e.canWrite q 1 = true) ∧
      (∀ i < 10, e.cpu.mem (c3Base + BitVec.ofNat 64 i) = (CompBytes p)[i]!.toBitVec) ∧
      RAMWindow c2Base 20 ∧ c2Base.toNat % 4 = 0 ∧
      (∀ j < 20, e.canRead (c2Base + BitVec.ofNat 64 j) 1 = true) ∧
      (∀ q, Within c2Base.toNat 20 q →
        e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧
        ¬Within fdBase.toNat (fdTextAlignedBytes p) q ∧
        ¬Within c0Base.toNat 40 q ∧ ¬e.canWrite q 1 = true) ∧
      (∀ i < 20, e.cpu.mem (c2Base + BitVec.ofNat 64 i) =
        _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i)

def fixEnv (e : Env) : Prop := ∃ p, HasCalleePreset e p

def machine : Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ## BitVec, Memory, and Decode Helpers -/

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
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_auipc (s : SailMachine) (b : ScalarBoard s) (hi20 : BitVec 20) :
    (ext_decode (auipcWord hi20)).run s = .ok (.Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC))) s := by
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
    (ext_decode (jalrWord lo12)).run s = .ok (.Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5))) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_19_0, jalr_ne_pause, jalr_ne_lpad,
    jalr_rs1, jalr_funct3, jalr_rd, jalr_op, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]

private theorem signExtend_auipc_shift (hi20 : BitVec 20) :
    (hi20 +++ 0#12).signExtend 64 = hi20.signExtend 64 <<< 12 := by
  have hjoin : hi20 +++ 0#12 = hi20 ++ 0#12 := rfl
  have hmsb : (hi20 +++ 0#12).msb = hi20.msb := by
    rw [hjoin, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
    simp [BitVec.getLsbD_eq_getElem]
  apply BitVec.eq_of_getElem_eq
  intro k hk
  change (BitVec.signExtend 64 (hi20 ++ 0#12))[k] = (BitVec.signExtend 64 hi20 <<< 12)[k]
  simp only [BitVec.getElem_signExtend, BitVec.getElem_shiftLeft, BitVec.getElem_append]
  by_cases h12 : k < 12
  · have hlt32 : k < 32 := by omega
    simp [h12, hlt32]
  · by_cases h32 : k < 32
    · have hsub : k - 12 < 20 := by omega
      simp [h12, h32, hsub]
    · have hnot32 : ¬(k < 20 + 12) := by omega
      have hnot20 : ¬(k - 12 < 20) := by omega
      simp [h12, hnot32, hnot20, ← hjoin, hmsb]

private theorem regidx_bne (r q : BitVec 5) :
    ((.Regidx r : regidx) != .Regidx q) = (r != q) := by
  simp [bne, BEq.beq, instBEqRegidx.beq]

private theorem zreg_eq : zreg = .Regidx 0#5 := rfl
private theorem sp_eq : sp = .Regidx 2#5 := rfl

private theorem dec_rvc_addi16sp_61 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7179#16).run s = .ok fInst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_addi16sp_3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6145#16).run s = .ok fInst18 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_sdsp_ra32 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xf006#16).run s = .ok fInst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_sdsp_a0_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe02a#16).run s = .ok fInst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_sdsp_a1_8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe42e#16).run s = .ok fInst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_sdsp_a1_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe02e#16).run s = .ok pInst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_sdsp_t0_16 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe816#16).run s = .ok pInst7 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_sdsp_ra_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe006#16).run s = .ok c1Inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_addi4spn_a1_16 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x080c#16).run s = .ok fInst4 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, encdec_creg_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_addi4spn_a1_8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x002c#16).run s = .ok pInst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, encdec_creg_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_addi4spn_a0_8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0028#16).run s = .ok pInst8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, encdec_creg_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_ldsp_a0_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6502#16).run s = .ok fInst7 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_ldsp_a1_8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x65a2#16).run s = .ok fInst8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_ldsp_a2_16 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6642#16).run s = .ok fInst9 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_ldsp_a2_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6602#16).run s = .ok pInst10 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_ldsp_ra_32 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7082#16).run s = .ok fInst17 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_ldsp_ra_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6082#16).run s = .ok c1Inst5 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_lui_a7_2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6889#16).run s = .ok fInstMin10 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    sp_eq, regidx_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_add_a7_a0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x98aa#16).run s = .ok fInst12 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_sub_a2_a3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8e15#16).run s = .ok fInst14 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, encdec_creg_backwards,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_sd_a2_a1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe190#16).run s = .ok fInst15 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, encdec_creg_backwards,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_sd_a5_a2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe21c#16).run s = .ok c2Inst5 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, encdec_creg_backwards,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_ld_a2_a0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6110#16).run s = .ok c3Inst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, encdec_creg_backwards,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_ld_a3_a0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6114#16).run s = .ok c2Inst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, encdec_creg_backwards,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_ld_a4_a1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6198#16).run s = .ok c2Inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, encdec_creg_backwards,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_srli_main (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8215#16).run s = .ok (c3Inst1 .mainnet) s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, encdec_creg_backwards,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_srli_min (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x820d#16).run s = .ok (c3Inst1 .minimal) s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, encdec_creg_backwards,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_li_a0_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok fInst16 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_li_t0_1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4285#16).run s = .ok pInst6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_li_a5_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4781#16).run s = .ok c2Inst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_addi_sp_neg16 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1141#16).run s = .ok c1Inst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_addi_sp_16 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0141#16).run s = .ok c1Inst6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_jr_ra (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok fInst19 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_fMain10 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x002908b7#32).run s = .ok fInstMain10 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_fMain11 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x1c088893#32).run s = .ok fInstMain11 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_fMin11 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0xbc088893#32).run s = .ok fInstMin11 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_f13 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x0008b683#32).run s = .ok fInst13 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_c1_2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x03050513#32).run s = .ok c1Inst2 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_c2_3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00d77463#32).run s = .ok c2Inst3 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_c2_4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x40e687b3#32).run s = .ok c2Inst4 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_rvc_addi_sp_neg32 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1101#16).run s = .ok i0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_sdsp_ra16 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe806#16).run s = .ok i1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_ldsp_a2_8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6622#16).run s = .ok i6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_li_a3_4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4691#16).run s = .ok i7 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sltu_a2_a3_a2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00c6b633#32).run s = .ok i8 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_rvc_ldsp_a1_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6582#16).run s = .ok i9 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_ldsp_ra_16 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x60c2#16).run s = .ok i12 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM, run_encdec_reg_ok,
    zreg_eq, regidx_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_rvc_addi16sp_2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6105#16).run s = .ok i13 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [↓run_bind, ↓run_pure, run_andM,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

/-! ## Generic Sail Step Helpers -/

private theorem cpu_with_pc_mem (s : CPU) (p : Addr) :
    ({ s with pc := p } : CPU).mem = s.mem := rfl

private theorem cpuAdvance_reg (s : CPU) (n : Nat) (r : Reg) :
    (cpuAdvance s n).reg r = s.reg r := rfl

private theorem cpuPut_eq_writeRegCpu (s : CPU) (d : Reg) (v : Addr) :
    cpuPut s d v = writeRegCpu s d v := rfl

private theorem mod4_of_aligned4 (pc : Addr) (h : is_aligned_vaddr (.Virtaddr pc) 4 = true) :
    pc.toNat % 4 = 0 := by
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
  have h0 : (↑pc.toNat : Int).tmod (↑(4 : Nat) : Int) = (↑(pc.toNat % 4) : Int) :=
    (Int.ofNat_tmod pc.toNat 4).symm
  change (↑pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h
  rw [h0] at h
  exact Int.ofNat.inj h

private theorem mod4_eq2_of_base {base : Addr} {off : Nat} (hBase : base.toNat % 4 = 0)
    (hNoWrap : base.toNat + off < 2 ^ 64) (hoff : off % 4 = 2) :
    (base + BitVec.ofNat 64 off).toNat % 4 = 2 := by
  have h1 : off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hNoWrap]
  omega

private theorem is_aligned4_false_of_mod4_eq2 {pc : Addr} (h : pc.toNat % 4 = 2) :
    is_aligned_vaddr (.Virtaddr pc) 4 = false := by
  apply Bool.eq_false_iff.mpr; intro ha
  have := mod4_of_aligned4 pc ha; omega

private theorem access0_of_mod2_local {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hpc0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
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
  simp [BitVec.extractLsb', BitVec.toNat_ofNat, auipcWord_toNat]; omega

private theorem jalr_low_mod4 (lo12 : BitVec 12) :
    ((jalrWord lo12).extractLsb' 0 8).toNat % 4 = 3 := by
  simp [BitVec.extractLsb', BitVec.toNat_ofNat, jalrWord_toNat]; omega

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
      have heq : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (1 + j) := by
        rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add 1 j).symm
      rw [heq]
      exact h (1 + j) (by omega)

private theorem read16_code (mem : Lantern.Reference.Memory) (base : Addr)
    (textLen : Nat) (codeFn : Nat → BitVec 8)
    (off : Nat) (hoff : off + 2 ≤ textLen)
    (hCode : ∀ i < textLen, mem (base + BitVec.ofNat 64 i) = codeFn i) :
    readValue mem (base + BitVec.ofNat 64 off) 2 =
      (codeFn (off + 1)).append (codeFn off) := by
  have h0 : mem (base + BitVec.ofNat 64 off) = codeFn off := hCode off (by omega)
  have h1 : mem (base + BitVec.ofNat 64 off + 1#64) = codeFn (off + 1) := by
    rw [BitVec.add_assoc, show (1#64 : Addr) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    exact hCode (off + 1) (by omega)
  change (mem (base + BitVec.ofNat 64 off + 1#64)).append (mem (base + BitVec.ofNat 64 off)) = _
  rw [h0, h1]

private theorem read32_code (mem : Lantern.Reference.Memory) (base : Addr)
    (textLen : Nat) (codeFn : Nat → BitVec 8)
    (off : Nat) (hoff : off + 4 ≤ textLen)
    (hCode : ∀ i < textLen, mem (base + BitVec.ofNat 64 i) = codeFn i) :
    readValue mem (base + BitVec.ofNat 64 off) 4 =
      (((codeFn (off + 3)).append (codeFn (off + 2))).append (codeFn (off + 1))).append (codeFn off) := by
  have h0 : mem (base + BitVec.ofNat 64 off) = codeFn off := hCode off (by omega)
  have h1 : mem (base + BitVec.ofNat 64 off + 1#64) = codeFn (off + 1) := by
    rw [BitVec.add_assoc, show (1#64 : Addr) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    exact hCode (off + 1) (by omega)
  have h2 : mem (base + BitVec.ofNat 64 off + 2#64) = codeFn (off + 2) := by
    rw [BitVec.add_assoc, show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
    exact hCode (off + 2) (by omega)
  have h3 : mem (base + BitVec.ofNat 64 off + 3#64) = codeFn (off + 3) := by
    rw [BitVec.add_assoc, show (3#64 : Addr) = BitVec.ofNat 64 3 from rfl, ← BitVec.ofNat_add]
    exact hCode (off + 3) (by omega)
  change (((mem (base + BitVec.ofNat 64 off + 1#64 + 1#64 + 1#64)).append
      (mem (base + BitVec.ofNat 64 off + 1#64 + 1#64))).append
      (mem (base + BitVec.ofNat 64 off + 1#64))).append
      (mem (base + BitVec.ofNat 64 off)) = _
  have h2' : base + BitVec.ofNat 64 off + 1#64 + 1#64 = base + BitVec.ofNat 64 off + 2#64 := by
    rw [BitVec.add_assoc]; rfl
  have h3' : base + BitVec.ofNat 64 off + 1#64 + 1#64 + 1#64 = base + BitVec.ofNat 64 off + 3#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [h3', h2', h0, h1, h2, h3]

private theorem append4_extractLsb_word (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (((w.extractLsb' 24 8 ++ w.extractLsb' 16 8) ++ w.extractLsb' 8 8) ++ w.extractLsb' 0 8).getLsbD i =
    w.getLsbD i
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp [h1]
  · by_cases h2 : i < 16
    · simp [h1, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h3 : i < 24
      · simp [h1, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
          show 16 + (i - 8 - 8) = i by omega]
      · simp [h1, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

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
          mem := store64Mem s.mem a v } := by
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

private theorem run_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (d : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx d, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d ((imm ++ 0#12).signExtend 64)) := by
  dsimp only [executeSupported, executeScalar, Option.getD, execute_UTYPE, sign_extend, Sail.BitVec.signExtend, RETIRE_SUCCESS]
  simp only [↓run_bind, ↓run_pure, run_writeGpr]

private theorem s_pc_mod2 {base : Addr} {off winLen : Nat}
    (hWin : RAMWindow base winLen) (hBase4 : base.toNat % 4 = 0)
    (hoff : off + 2 ≤ winLen) (hoff2 : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hlt := hWin.noWrap
  have hsum : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  rw [hsum]; omega

private theorem off_mod4_of_aligned {base : Addr} {off winLen : Nat}
    (hWin : RAMWindow base winLen) (hBase4 : base.toNat % 4 = 0)
    (hoff : off + 2 ≤ winLen) (h : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true) :
    off % 4 = 0 := by
  have hlt := hWin.noWrap
  have hm4 := mod4_of_aligned4 _ h
  have hsum : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  rw [hsum] at hm4; omega

private theorem span_at {canRead : Addr → Nat → Bool} {base : Addr} {off d winLen : Nat}
    (hSpan : ∀ d' off', off' + d' ≤ winLen → canReadSpan canRead (base + BitVec.ofNat 64 off') d' = true)
    (hd : off + d ≤ winLen) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) d = true :=
  hSpan d off hd

private theorem step_rvc_gpr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen winLen : Nat) (codeFn : Nat → BitVec 8)
    (off : Nat) (hoff : off + 2 ≤ textLen) (hoff2 : off % 2 = 0) (_hle : textLen ≤ winLen)
    (hWin : RAMWindow base winLen) (hBase4 : base.toNat % 4 = 0)
    (hSpan : ∀ d' off', off' + d' ≤ winLen → canReadSpan canRead (base + BitVec.ofNat 64 off') d' = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = codeFn i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hcw : (codeFn (off + 1)).append (codeFn off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst expanded : instruction) (dst : Reg) (val : Addr)
    (hWin4 : off % 4 = 0 → off + 4 ≤ winLen)
    (hDec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hExp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s 2).pc))
    (hExec : (executeSupported expanded).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) dst val))
    (hStepEq : cpuPut (cpuAdvance s 2) dst val = cpuStep s inst) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hm2 : s.pc.toNat % 2 = 0 := hPc ▸ s_pc_mod2 hWin hBase4 (by omega) hoff2
  have hW2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hWin.offset (k := off) (size := 2) (by omega)
  have hW4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 := hWin4 (off_mod4_of_aligned hWin hBase4 (by omega) (hPc ▸ h))
    simpa only [← hPc] using hWin.offset (k := off) (size := 4) hm4
  have hS2 : canReadSpan canRead s.pc 2 = true := hPc ▸ span_at hSpan (by omega)
  have hS4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 := hWin4 (off_mod4_of_aligned hWin hBase4 (by omega) (hPc ▸ h))
    exact hPc ▸ span_at hSpan hm4
  have hrv : readValue s.mem s.pc 2 = hw16 := by
    rw [hPc, read16_code s.mem base textLen codeFn off hoff hCode, hcw]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst expanded dst val hExp hExec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hW2 hW4 (fun _ => hS2) hS4 hw16 hrv hrvc inst hDec hret
  exact ⟨m', hstep, hboard', hStepEq ▸ hagree'⟩

private theorem step_rvc_store8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen winLen : Nat) (codeFn : Nat → BitVec 8)
    (off : Nat) (hoff : off + 2 ≤ textLen) (hoff2 : off % 2 = 0) (_hle : textLen ≤ winLen)
    (hWin : RAMWindow base winLen) (hBase4 : base.toNat % 4 = 0)
    (hSpan : ∀ d' off', off' + d' ≤ winLen → canReadSpan canRead (base + BitVec.ofNat 64 off') d' = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = codeFn i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hcw : (codeFn (off + 1)).append (codeFn off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst : instruction) (src breg : Reg) (imm : BitVec 12)
    (hWin4 : off % 4 = 0 → off + 4 ≤ winLen)
    (hDec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hExp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx breg, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hWinS : RAMWindow (s.reg breg + imm.signExtend 64) 8)
    (hAlignS : (s.reg breg + imm.signExtend 64).toNat % 8 = 0)
    (hStepEq : { cpuAdvance s 2 with
        mem := store64Mem s.mem (s.reg breg + imm.signExtend 64) (s.reg src) } = cpuStep s inst) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hm2 : s.pc.toNat % 2 = 0 := hPc ▸ s_pc_mod2 hWin hBase4 (by omega) hoff2
  have hW2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hWin.offset (k := off) (size := 2) (by omega)
  have hW4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 := hWin4 (off_mod4_of_aligned hWin hBase4 (by omega) (hPc ▸ h))
    simpa only [← hPc] using hWin.offset (k := off) (size := 4) hm4
  have hS2 : canReadSpan canRead s.pc 2 = true := hPc ▸ span_at hSpan (by omega)
  have hS4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 := hWin4 (off_mod4_of_aligned hWin hBase4 (by omega) (hPc ▸ h))
    exact hPc ▸ span_at hSpan hm4
  have hrv : readValue s.mem s.pc 2 = hw16 := by
    rw [hPc, read16_code s.mem base textLen codeFn off hoff hCode, hcw]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src breg imm hWinS hAlignS hExp
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hW2 hW4 (fun _ => hS2) hS4 hw16 hrv hrvc inst hDec hret
  exact ⟨m', hstep, hboard', hStepEq ▸ hagree'⟩

private theorem step_rvc_load8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen winLen : Nat) (codeFn : Nat → BitVec 8)
    (off : Nat) (hoff : off + 2 ≤ textLen) (hoff2 : off % 2 = 0) (hle : textLen ≤ winLen)
    (hWin : RAMWindow base winLen) (hBase4 : base.toNat % 4 = 0)
    (hSpan : ∀ d' off', off' + d' ≤ winLen → canReadSpan canRead (base + BitVec.ofNat 64 off') d' = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = codeFn i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw16 : BitVec 16) (hcw : (codeFn (off + 1)).append (codeFn off) = hw16)
    (hrvc : isRVC hw16 = true)
    (inst : instruction) (breg dst : Reg) (imm : BitVec 12)
    (hWin4 : off % 4 = 0 → off + 4 ≤ winLen)
    (hDec : (ext_decode_compressed hw16).run m = .ok inst m)
    (hExp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx breg, .Regidx dst, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hWinL : RAMWindow (s.reg breg + imm.signExtend 64) 8)
    (hAlignL : (s.reg breg + imm.signExtend 64).toNat % 8 = 0)
    (hCanReadL : canReadSpan canRead (s.reg breg + imm.signExtend 64) 8 = true)
    (hStepEq : cpuPut (cpuAdvance s 2) dst (read64Mem s.mem (s.reg breg + imm.signExtend 64)) = cpuStep s inst) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hregsNext := hAgree.regs.next (cpuAdvance s 2).pc
  have hramNext := hAgree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s breg dst imm hboardNext hregsNext hramNext hWinL hAlignL hCanReadL
  exact step_rvc_gpr m s hBoard hAgree base textLen winLen codeFn off hoff hoff2 hle hWin hBase4 hSpan hCode hPc
    hw16 hcw hrvc inst _ dst (read64Mem s.mem (s.reg breg + imm.signExtend 64)) hWin4 hDec hExp hexec hStepEq

private theorem step_rvc_jr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen winLen : Nat) (codeFn : Nat → BitVec 8)
    (off : Nat) (hoff : off + 2 ≤ textLen) (hoff2 : off % 2 = 0) (_hle : textLen ≤ winLen)
    (hWin : RAMWindow base winLen) (hBase4 : base.toNat % 4 = 0)
    (hSpan : ∀ d' off', off' + d' ≤ winLen → canReadSpan canRead (base + BitVec.ofNat 64 off') d' = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = codeFn i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hcw : (codeFn (off + 1)).append (codeFn off) = 0x8082#16)
    (hWin4 : off % 4 = 0 → off + 4 ≤ winLen)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some fInst19) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s fInst19) := by
  have hm2 : s.pc.toNat % 2 = 0 := hPc ▸ s_pc_mod2 hWin hBase4 (by omega) hoff2
  have hW2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hWin.offset (k := off) (size := 2) (by omega)
  have hW4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 := hWin4 (off_mod4_of_aligned hWin hBase4 (by omega) (hPc ▸ h))
    simpa only [← hPc] using hWin.offset (k := off) (size := 4) hm4
  have hS2 : canReadSpan canRead s.pc 2 = true := hPc ▸ span_at hSpan (by omega)
  have hS4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 := hWin4 (off_mod4_of_aligned hWin hBase4 (by omega) (hPc ▸ h))
    exact hPc ▸ span_at hSpan hm4
  have hrv : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_code s.mem base textLen codeFn off hoff hCode, hcw]
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let expJR : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported fInst19).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs expJR) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, expJR]; rfl
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hregsNext := hAgree.regs.next (cpuAdvance s 2).pc
  have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc :=
    lookup_setNextPC m (cpuAdvance s 2).pc
  have hexec : (executeSupported expJR).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    have h0 : (s.reg 1#5 + (0#12 : BitVec 12).signExtend 64) = s.reg 1#5 := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    have hj := run_JALR_any next s hregsNext hboardNext 0#12 1#5 0#5 (cpuAdvance s 2).pc hlink (by rwa [h0])
    simpa [expJR, zreg_eq, h0] using hj
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 fInst19 expJR (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hW2 hW4 (fun _ => hS2) hS4
    0x8082#16 hrv hrvc fInst19 (dec_rvc_jr_ra m hBoard) hret
  have hstep_eq : ({ s with pc := s.reg 1#5 } : CPU) = cpuStep s fInst19 := rfl
  exact ⟨m', hstep, hboard', hstep_eq ▸ hagree'⟩

private theorem step_base_gpr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen winLen : Nat) (codeFn : Nat → BitVec 8)
    (off : Nat) (hoff : off + 4 ≤ textLen) (hoff2 : off % 2 = 0) (_hle : textLen ≤ winLen)
    (hWin : RAMWindow base winLen) (hBase4 : base.toNat % 4 = 0)
    (hSpan : ∀ d' off', off' + d' ≤ winLen → canReadSpan canRead (base + BitVec.ofNat 64 off') d' = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = codeFn i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw32 : BitVec 32)
    (hcw : (((codeFn (off + 3)).append (codeFn (off + 2))).append (codeFn (off + 1))).append (codeFn off) = hw32)
    (hnrvc : isRVC ((codeFn (off + 1)).append (codeFn off)) = false)
    (inst : instruction) (dst : Reg) (val : Addr)
    (hDec : (ext_decode hw32).run m = .ok inst m)
    (hExec : (executeSupported inst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) dst val))
    (hStepEq : cpuPut (cpuAdvance s 4) dst val = cpuStep s inst) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hm2 : s.pc.toNat % 2 = 0 := hPc ▸ s_pc_mod2 hWin hBase4 (by omega) hoff2
  have hW4 : RAMWindow s.pc 4 := by
    simpa only [← hPc] using hWin.offset (k := off) (size := 4) (by omega)
  have hS4 : canReadSpan canRead s.pc 4 = true := hPc ▸ span_at hSpan (by omega)
  have hS2a : canReadSpan canRead s.pc 2 = true := hPc ▸ span_at hSpan (by omega)
  have hS2b : canReadSpan canRead (s.pc + 2#64) 2 = true := by
    rw [hPc, BitVec.add_assoc, show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
    exact span_at hSpan (by omega)
  have hrv4 : readValue s.mem s.pc 4 = hw32 := by
    rw [hPc, read32_code s.mem base textLen codeFn off hoff hCode, hcw]
  have hrv2 : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_code s.mem base textLen codeFn off (by omega) hCode]; exact hnrvc
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr m s hAgree hBoard 4 inst dst val hExec
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hW4 (fun _ => hS4) (fun _ => hS2a) (fun _ => hS2b)
    hw32 hrv4 hrv2 inst hDec hret
  exact ⟨m', hstep, hboard', hStepEq ▸ hagree'⟩

private theorem step_base_load8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen winLen : Nat) (codeFn : Nat → BitVec 8)
    (off : Nat) (hoff : off + 4 ≤ textLen) (hoff2 : off % 2 = 0) (hle : textLen ≤ winLen)
    (hWin : RAMWindow base winLen) (hBase4 : base.toNat % 4 = 0)
    (hSpan : ∀ d' off', off' + d' ≤ winLen → canReadSpan canRead (base + BitVec.ofNat 64 off') d' = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = codeFn i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hw32 : BitVec 32)
    (hcw : (((codeFn (off + 3)).append (codeFn (off + 2))).append (codeFn (off + 1))).append (codeFn off) = hw32)
    (hnrvc : isRVC ((codeFn (off + 1)).append (codeFn off)) = false)
    (breg dst : Reg) (imm : BitVec 12)
    (hDec : (ext_decode hw32).run m = .ok (.Make_instruction_L (.LOAD (imm, .Regidx breg, .Regidx dst, false, 8))) m)
    (hWinL : RAMWindow (s.reg breg + imm.signExtend 64) 8)
    (hAlignL : (s.reg breg + imm.signExtend 64).toNat % 8 = 0)
    (hCanReadL : canReadSpan canRead (s.reg breg + imm.signExtend 64) 8 = true)
    (hStepEq : cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg breg + imm.signExtend 64)) =
      cpuStep s (.Make_instruction_L (.LOAD (imm, .Regidx breg, .Regidx dst, false, 8)))) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_L (.LOAD (imm, .Regidx breg, .Regidx dst, false, 8)))) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (.Make_instruction_L (.LOAD (imm, .Regidx breg, .Regidx dst, false, 8)))) := by
  let next := setNextPC m (cpuAdvance s 4).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hregsNext := hAgree.regs.next (cpuAdvance s 4).pc
  have hramNext := hAgree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s breg dst imm hboardNext hregsNext hramNext hWinL hAlignL hCanReadL
  exact step_base_gpr m s hBoard hAgree base textLen winLen codeFn off hoff hoff2 hle hWin hBase4 hSpan hCode hPc
    hw32 hcw hnrvc (.Make_instruction_L (.LOAD (imm, .Regidx breg, .Regidx dst, false, 8))) dst
    (read64Mem s.mem (s.reg breg + imm.signExtend 64)) hDec hexec hStepEq

private theorem step_base_auipc_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (textLen winLen : Nat) (codeFn : Nat → BitVec 8)
    (off : Nat) (hoff : off + 8 ≤ textLen) (hoff2 : off % 2 = 0) (hle : textLen ≤ winLen)
    (hWin : RAMWindow base winLen) (hBase4 : base.toNat % 4 = 0)
    (hSpan : ∀ d' off', off' + d' ≤ winLen → canReadSpan canRead (base + BitVec.ofNat 64 off') d' = true)
    (hCode : ∀ i < textLen, s.mem (base + BitVec.ofNat 64 i) = codeFn i)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hi : BitVec 20) (lo : BitVec 12) (calleeBase : Addr)
    (hcf0 : codeFn off = (auipcWord hi).extractLsb' 0 8)
    (hcf1 : codeFn (off + 1) = (auipcWord hi).extractLsb' 8 8)
    (hcf2 : codeFn (off + 2) = (auipcWord hi).extractLsb' 16 8)
    (hcf3 : codeFn (off + 3) = (auipcWord hi).extractLsb' 24 8)
    (hcf4 : codeFn (off + 4) = (jalrWord lo).extractLsb' 0 8)
    (hcf5 : codeFn (off + 5) = (jalrWord lo).extractLsb' 8 8)
    (hcf6 : codeFn (off + 6) = (jalrWord lo).extractLsb' 16 8)
    (hcf7 : codeFn (off + 7) = (jalrWord lo).extractLsb' 24 8)
    (hReach : base + BitVec.ofNat 64 off + hi.signExtend 64 <<< 12 + lo.signExtend 64 = calleeBase)
    (hCallee4 : calleeBase.toNat % 4 = 0) :
    let iA := fInst5 hi
    let iJ := fInst6 lo
    let s1 := cpuStep s iA
    let s2 := cpuStep s1 iJ
    ∃ m1 m2,
      stepScalar.run m = .ok (some iA) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 ∧
      stepScalar.run m1 = .ok (some iJ) m2 ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 s2 ∧
      s2.pc = calleeBase ∧
      s2.reg 1#5 = base + BitVec.ofNat 64 (off + 8) ∧
      (∀ r : Reg, r ≠ 1#5 → s2.reg r = s.reg r) ∧
      s2.mem = s.mem := by
  intro iA iJ s1 s2
  have hcwA : (((codeFn (off + 3)).append (codeFn (off + 2))).append (codeFn (off + 1))).append (codeFn off) = auipcWord hi := by
    rw [hcf0, hcf1, hcf2, hcf3, append4_extractLsb_word]
  have hnrA : isRVC ((codeFn (off + 1)).append (codeFn off)) = false := by
    rw [hcf0]; exact isRVC_of_low3 _ _ (auipc_low_mod4 hi)
  have hexA : (executeSupported iA).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) 1#5 (s.pc + (hi +++ 0#12).signExtend 64)) := by
    have hregsNext := hAgree.regs.next (cpuAdvance s 4).pc
    let next := setNextPC m (cpuAdvance s 4).pc
    have hpc := run_get_arch_pc next s hregsNext
    have hwr := run_writeGpr next 1#5 (s.pc + (hi +++ 0#12).signExtend 64)
    change (execute_UTYPE hi (.Regidx 1#5) .AUIPC).run next = _
    unfold execute_UTYPE
    simp only [EStateM.run] at hpc hwr
    simp only [EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      sign_extend, Sail.BitVec.signExtend, hpc, RETIRE_SUCCESS]
    rw [hwr]
  have hStepEqA : cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) = s1 := rfl
  obtain ⟨m1, hst1, hb1, ha1⟩ :=
    step_base_gpr m s hBoard hAgree base textLen winLen codeFn off (by omega) hoff2 hle hWin hBase4 hSpan hCode hPc
      (auipcWord hi) hcwA hnrA iA 1#5 (s.pc + (hi +++ 0#12).signExtend 64) (dec_auipc m hBoard hi) hexA hStepEqA
  have hs1_def : s1 = cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi +++ 0#12).signExtend 64) := hStepEqA.symm
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (off + 4) := by
    rw [hs1_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]
    rw [hPc, BitVec.add_assoc, show (4#64 : Addr) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    rfl
  have hs1_ra : s1.reg 1#5 = base + BitVec.ofNat 64 off + hi.signExtend 64 <<< 12 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hPc, signExtend_auipc_shift]
  have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; rfl
  have hTarget : s1.reg 1#5 + lo.signExtend 64 = calleeBase := by rw [hs1_ra]; exact hReach
  have hTarget2 : (s1.reg 1#5 + lo.signExtend 64).toNat % 2 = 0 := by rw [hTarget]; omega
  have hm2J : s1.pc.toNat % 2 = 0 := hs1_pc ▸ s_pc_mod2 hWin hBase4 (by omega) (by omega)
  have hW4J : RAMWindow s1.pc 4 := by
    simpa only [← hs1_pc] using hWin.offset (k := off + 4) (size := 4) (by omega)
  have hS4J : canReadSpan canRead s1.pc 4 = true := hs1_pc ▸ span_at hSpan (by omega)
  have hS2aJ : canReadSpan canRead s1.pc 2 = true := hs1_pc ▸ span_at hSpan (by omega)
  have hS2bJ : canReadSpan canRead (s1.pc + 2#64) 2 = true := by
    rw [hs1_pc, BitVec.add_assoc, show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
    exact span_at hSpan (by omega)
  have hCode1 : ∀ i < textLen, s1.mem (base + BitVec.ofNat 64 i) = codeFn i := hs1_mem ▸ hCode
  have hcwJ : (((codeFn ((off + 4) + 3)).append (codeFn ((off + 4) + 2))).append
      (codeFn ((off + 4) + 1))).append (codeFn (off + 4)) = jalrWord lo := by
    have h4 : off + 4 + 3 = off + 7 := by omega
    have h5 : off + 4 + 2 = off + 6 := by omega
    have h6 : off + 4 + 1 = off + 5 := by omega
    rw [h4, h5, h6, hcf4, hcf5, hcf6, hcf7, append4_extractLsb_word]
  have hrv4J : readValue s1.mem s1.pc 4 = jalrWord lo := by
    rw [hs1_pc, read32_code s1.mem base textLen codeFn (off + 4) (by omega) hCode1, hcwJ]
  have hrv2J : isRVC (readValue s1.mem s1.pc 2) = false := by
    rw [hs1_pc, read16_code s1.mem base textLen codeFn (off + 4) (by omega) hCode1,
      show off + 4 + 1 = off + 5 by omega, hcf4]
    exact isRVC_of_low3 _ _ (jalr_low_mod4 lo)
  obtain ⟨m2, hretJ, hb2, ha2⟩ := retire_jalr m1 s1 ha1 hb1 4 lo 1#5 1#5 hTarget2
  have hStepEqJ : { cpuPut s1 1#5 (cpuAdvance s1 4).pc with pc := s1.reg 1#5 + lo.signExtend 64 } = s2 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s1 iJ
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep, iJ]
    rw [sail_update_even _ hTarget2]
  have hst2 := stepScalar_base m1 m2 s1 ha1 hb1 hm2J hW4J (fun _ => hS4J) (fun _ => hS2aJ) (fun _ => hS2bJ)
    (jalrWord lo) hrv4J hrv2J iJ (dec_jalr m1 hb1 lo) hretJ
  refine ⟨m1, m2, hst1, hb1, ha1, hst2, hb2, hStepEqJ ▸ ha2, ?_, ?_, ?_, ?_⟩
  · rw [← hStepEqJ]; exact hTarget
  · rw [← hStepEqJ]
    change (writeRegCpu s1 1#5 (cpuAdvance s1 4).pc).reg 1#5 = base + BitVec.ofNat 64 (off + 8)
    rw [reg_writeRegCpu_self s1 (r := 1#5) (by decide), cpuAdvance_pc, hs1_pc, BitVec.add_assoc,
      show (4#64 : Addr) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  · intro r hr
    rw [← hStepEqJ]
    change (writeRegCpu s1 1#5 (cpuAdvance s1 4).pc).reg r = s.reg r
    rw [reg_writeRegCpu_other s1 hr, hs1_def, cpuPut_eq_writeRegCpu,
      reg_writeRegCpu_other (cpuAdvance s 4) hr, cpuAdvance_reg]
  · rw [← hStepEqJ, cpu_with_pc_mem, cpuPut_mem, hs1_mem]

private theorem regs_insert_idem_local (m : Std.ExtDHashMap Register RegisterType) (k : Register)
    (v1 v2 : RegisterType k) : (m.insert k v1).insert k v2 = m.insert k v2 := by
  apply Std.ExtDHashMap.ext_get?
  intro q
  simp only [Std.ExtDHashMap.get?_insert]
  split <;> rfl

private theorem step_c2_bgeu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (base : Addr) (hWin : RAMWindow base 20) (hBase4 : base.toNat % 4 = 0)
    (hSpan : ∀ d' off', off' + d' ≤ 20 → canReadSpan canRead (base + BitVec.ofNat 64 off') d' = true)
    (hCode : ∀ i < 20, s.mem (base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i)
    (hPc : s.pc = base + 6#64) :
    ∃ m', stepScalar.run m = .ok (some c2Inst3) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s c2Inst3) := by
  have hm2 : s.pc.toNat % 2 = 0 := hPc ▸ s_pc_mod2 hWin hBase4 (by decide) (by decide)
  have hW4 : RAMWindow s.pc 4 := by
    simpa only [← hPc] using hWin.offset (k := 6) (size := 4) (by decide)
  have hS4 : canReadSpan canRead s.pc 4 = true := hPc ▸ span_at hSpan (by decide)
  have hS2a : canReadSpan canRead s.pc 2 = true := hPc ▸ span_at hSpan (by decide)
  have hS2b : canReadSpan canRead (s.pc + 2#64) 2 = true := by
    rw [hPc, BitVec.add_assoc, show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
    exact span_at hSpan (by decide)
  have hrv4 : readValue s.mem s.pc 4 = 0x00d77463#32 := by
    rw [hPc, read32_code s.mem base 20 _ 6 (by decide) hCode]
    simp [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte]; decide
  have hrv2 : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_code s.mem base 20 _ 6 (by decide) hCode]
    simp [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte]; decide
  let pc4 := (cpuAdvance s 4).pc
  let next := setNextPC m pc4
  have hregsNext : RegistersAgree next s := hAgree.regs.next pc4
  have hboardNext : ScalarBoard next := hBoard.of_system (SystemRegistersAgree.setNextPC m pc4)
  have hpc := run_get_arch_pc next s hregsNext
  unfold get_arch_pc at hpc
  have hr1 := run_readGpr next s hregsNext 13#5
  have hr2 := run_readGpr next s hregsNext 14#5
  have hse : (8#13 : BitVec 13).signExtend 64 = 8#64 := rfl
  have hal8 : (s.pc + 8#64).toNat % 2 = 0 := by
    have hlt := hWin.noWrap
    rw [hPc, BitVec.add_assoc, show (6#64 : Addr) + 8#64 = BitVec.ofNat 64 14 from rfl,
      BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 14 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 14 < 2 ^ 64)]
    omega
  have hjmp := run_jump_to next (s.pc + 8#64) hboardNext.bare (access0_of_mod2_local hal8)
  have hsn : setNextPC next (s.pc + 8#64) = setNextPC m (s.pc + 8#64) := by
    unfold setNextPC; dsimp only [next]; unfold setNextPC; rw [regs_insert_idem_local]
  rw [hsn] at hjmp
  have hexec : (executeSupported c2Inst3).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 14#5 ≥ s.reg 13#5) = true then setNextPC next (s.pc + 8#64) else next) := by
    change (execute_BTYPE 8#13 (.Regidx 13#5) (.Regidx 14#5) .BGEU).run next = _
    unfold execute_BTYPE
    simp only [EStateM.run] at hpc hr1 hr2 hjmp
    by_cases hge : (s.reg 13#5).toNat ≤ (s.reg 14#5).toNat
    · have hge_bv : s.reg 14#5 ≥ s.reg 13#5 := BitVec.le_def.mpr hge
      have hble : ((s.reg 13#5).toNat ≤b (s.reg 14#5).toNat) = true := Nat.ble_eq.mpr hge
      simp only [hge_bv, decide_true, ↓reduceIte, hsn]
      simp [EStateM.run, bind, EStateM.bind, pure, EStateM.pure, hr1, hr2, hpc, zopz0zKzJ_u,
        Sail.BitVec.toNatInt, sign_extend, Sail.BitVec.signExtend, hse, hble, hjmp]
    · have hge_bv : ¬(s.reg 14#5 ≥ s.reg 13#5) := fun h => hge (BitVec.le_def.mp h)
      have hble : ((s.reg 13#5).toNat ≤b (s.reg 14#5).toNat) = false :=
        Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hge)
      simp only [hge_bv, decide_false]
      simp [EStateM.run, bind, EStateM.bind, pure, EStateM.pure, hr1, hr2,
        zopz0zKzJ_u, Sail.BitVec.toNatInt, hble, RETIRE_SUCCESS]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch m s hAgree hBoard 4 c2Inst3 (decide (s.reg 14#5 ≥ s.reg 13#5)) (s.pc + 8#64) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hW4 (fun _ => hS4) (fun _ => hS2a) (fun _ => hS2b)
    0x00d77463#32 hrv4 hrv2 c2Inst3 (dec_c2_3 m hBoard) hret
  have hstep_eq : ({ s with pc := if decide (s.reg 14#5 ≥ s.reg 13#5) = true then s.pc + 8#64 else (cpuAdvance s 4).pc } : CPU) =
      cpuStep s c2Inst3 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s c2Inst3
    dsimp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep]
    by_cases hge : s.reg 14#5 ≥ s.reg 13#5
    · have hle : (s.reg 13#5).toNat ≤ (s.reg 14#5).toNat := BitVec.le_def.mp hge
      have hnotlt : ¬(s.reg 14#5 < s.reg 13#5) := fun h => by rw [BitVec.lt_def] at h; omega
      simp [hge, hnotlt]
    · have hlt : s.reg 14#5 < s.reg 13#5 := by
        rw [BitVec.lt_def]; have : ¬((s.reg 13#5).toNat ≤ (s.reg 14#5).toNat) := fun h => hge (BitVec.le_def.mpr h); omega
      simp [hge, hlt]; rfl
  exact ⟨m', hstep, hboard', hstep_eq ▸ hagree'⟩

/-! ## Memory & Callee Execution (`c3`, `c1`, `c2`, `c0`) -/

private theorem addr_add_toNat {a : Addr} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem cpu_with_pc_reg (s : CPU) (p : Addr) (r : Reg) :
    ({ s with pc := p } : CPU).reg r = s.reg r := rfl

private theorem addr_sub_sub_cancel (sp : Addr) (k : Nat) :
    (sp - BitVec.ofNat 64 k) + BitVec.ofNat 64 k = sp :=
  BitVec.sub_add_cancel sp (BitVec.ofNat 64 k)

private theorem ite_true_pf {c : Prop} [Decidable c] {α : Type} {t e : α} (h : c) :
    (if c then t else e) = t := by
  by_cases hc : c
  · simp [hc]
  · exact absurd h hc

private theorem ite_false_pf {c : Prop} [Decidable c] {α : Type} {t e : α} (h : ¬c) :
    (if c then t else e) = e := by
  by_cases hc : c
  · exact absurd hc h
  · simp [hc]

private theorem cpu_with_mem_reg (s : CPU) (mem' : Lantern.Reference.Memory) (r : Reg) :
    ({ s with mem := mem' } : CPU).reg r = s.reg r := rfl

private theorem memWrite64_outside_addr (mem : Lantern.Reference.Memory) (a v : Addr)
    (hNoWrap : a.toNat + 8 ≤ 2 ^ 64) (q : Addr) (hq : ¬Within a.toNat 8 q) :
    store64Mem mem a v q = mem q := by
  have neq : ∀ k, k < 8 → q ≠ a + BitVec.ofNat 64 k := fun k hk heq => by
    have h2 : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := addr_add_toNat (by omega)
    have h3 := congrArg BitVec.toNat heq
    rw [h2] at h3
    exact hq (by unfold Within; omega)
  simp only [store64Mem, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.store64Mem]
  have n7 := neq 7 (by decide); have n6 := neq 6 (by decide); have n5 := neq 5 (by decide)
  have n4 := neq 4 (by decide); have n3 := neq 3 (by decide); have n2 := neq 2 (by decide)
  have n1 := neq 1 (by decide); have n0 := neq 0 (by decide); rw [BitVec.add_zero] at n0
  simp [n7, n6, n5, n4, n3, n2, n1, n0]

private theorem store64Mem_byte (m : Lantern.Reference.Memory) (base : Addr) (v : BitVec 64)
    (hfit : base.toNat + 8 ≤ 2 ^ 64) (j : Nat) (hj : j < 8) :
    store64Mem m base v (base + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hnat : ∀ k < 8, (base + BitVec.ofNat 64 k).toNat = base.toNat + k :=
    fun k hk => addr_add_toNat (by omega)
  have hne : ∀ k < 8, k ≠ j → base + BitVec.ofNat 64 j ≠ base + BitVec.ofNat 64 k := fun k hk hne heq => by
    have h1 := congrArg BitVec.toNat heq
    rw [hnat j hj, hnat k hk] at h1
    omega
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [store64Mem, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.store64Mem] <;> omega

private theorem read64Mem_store64Mem_self (m : Lantern.Reference.Memory) (a v : Addr)
    (hWin : RAMWindow a 8) :
    read64Mem (store64Mem m a v) a = v := by
  have hfit := hWin.noWrap
  have h0 : store64Mem m a v a = v.extractLsb' 0 8 := by
    simpa [BitVec.add_zero] using store64Mem_byte m a v hfit 0 (by decide)
  have h1 := store64Mem_byte m a v hfit 1 (by decide)
  have h2 := store64Mem_byte m a v hfit 2 (by decide)
  have h3 := store64Mem_byte m a v hfit 3 (by decide)
  have h4 := store64Mem_byte m a v hfit 4 (by decide)
  have h5 := store64Mem_byte m a v hfit 5 (by decide)
  have h6 := store64Mem_byte m a v hfit 6 (by decide)
  have h7 := store64Mem_byte m a v hfit 7 (by decide)
  simp only [read64Mem, h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (((((((v.extractLsb' (8 * 7) 8 ++ v.extractLsb' (8 * 6) 8) ++ v.extractLsb' (8 * 5) 8) ++
      v.extractLsb' (8 * 4) 8) ++ v.extractLsb' (8 * 3) 8) ++ v.extractLsb' (8 * 2) 8) ++
      v.extractLsb' (8 * 1) 8) ++ v.extractLsb' 0 8).getLsbD k = v.getLsbD k
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases (by omega : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64)) with
    h | h | h | h | h | h | h | h <;>
  · repeat' first | rw [ite_true_pf (by omega)] | rw [ite_false_pf (by omega)]
    try simp only [Nat.mul_one,
      show (8 * 2 : Nat) = 16 from rfl, show (8 * 3 : Nat) = 24 from rfl,
      show (8 * 4 : Nat) = 32 from rfl, show (8 * 5 : Nat) = 40 from rfl,
      show (8 * 6 : Nat) = 48 from rfl, show (8 * 7 : Nat) = 56 from rfl]
    try rw [ite_true_pf (by omega)]
    try (rw [decide_eq_true (by omega), Bool.true_and])
    exact congrArg v.getLsbD (by omega)

private theorem comp_memRead64_eq (m : Lantern.Reference.Memory) (a : Addr) :
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead64 m a = read64Mem m a := by
  simp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead64,
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead32,
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead16, read64Mem]
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by rw [BitVec.add_assoc]; rfl
  have h5 : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
  have h6 : a + 4#64 + 2#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
  have h7 : a + 4#64 + 2#64 + 1#64 = a + 7#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [h3, h5, h7, h6]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (((m (a + 7#64) ++ m (a + 6#64)) ++ (m (a + 5#64) ++ m (a + 4#64))) ++
      ((m (a + 3#64) ++ m (a + 2#64)) ++ (m (a + 1#64) ++ m a))).getLsbD k =
    (((((((m (a + 7#64) ++ m (a + 6#64)) ++ m (a + 5#64)) ++ m (a + 4#64)) ++
      m (a + 3#64)) ++ m (a + 2#64)) ++ m (a + 1#64)) ++ m a).getLsbD k
  simp only [BitVec.getLsbD_append]
  rcases (by omega : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64)) with
    h | h | h | h | h | h | h | h <;>
  · repeat' first | rw [ite_true_pf (by omega)] | rw [ite_false_pf (by omega)]
    try (exact congrArg (BitVec.getLsbD _) (by omega))

private theorem comp_memWrite64_eq (m : Lantern.Reference.Memory) (a v : Addr) (hNoWrap : a.toNat + 8 ≤ 2 ^ 64) :
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite64 m a v = store64Mem m a v := by
  funext p
  have hnat : ∀ k < 8, BitVec.ofNat 64 (a.toNat + k) = a + BitVec.ofNat 64 k := fun k hk => by
    apply BitVec.eq_of_toNat_eq
    rw [addr_add_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite64,
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.writeByteList,
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.storeBytes,
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite8,
    store64Mem, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.store64Mem,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
    Nat.add_assoc, Nat.reduceAdd, Nat.mul_zero, Nat.mul_add, Nat.mul_one, Nat.reduceMul,
    List.foldl_cons, List.foldl_nil,
    hnat 1 (by omega), hnat 2 (by omega), hnat 3 (by omega),
    hnat 4 (by omega), hnat 5 (by omega), hnat 6 (by omega), hnat 7 (by omega),
    Nat.add_zero, BitVec.ofNat_toNat]
  rfl

private theorem sp_sub_toNat {sp : Addr} {bound k : Nat} (h : bound ≤ sp.toNat) (hk : k ≤ bound) :
    (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
  have hlt := sp.isLt
  have hklt : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt]

private theorem stkWin8 {sp : Addr} {bound k : Nat}
    (hSp : 0x80000000 + bound ≤ sp.toNat ∧ sp.toNat ≤ 0x100000000)
    (hk1 : 8 ≤ k) (hk2 : k ≤ bound) :
    RAMWindow (sp - BitVec.ofNat 64 k) 8 := by
  have hsub := sp_sub_toNat (by omega : bound ≤ sp.toNat) hk2
  unfold RAMWindow; rw [hsub]; omega

private theorem stkAlign8 {sp : Addr} {k : Nat}
    (hSp16 : sp.toNat % 16 = 0) (hk0 : k % 8 = 0) (hle : k ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have hlt := sp.isLt
  have hklt : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt]
  omega

private theorem stkCanRead8 {canRead : Addr → Nat → Bool} {sp : Addr} {bound k : Nat}
    (hSp : 0x80000000 + bound ≤ sp.toNat ∧ sp.toNat ≤ 0x100000000)
    (hCR : ∀ q, sp.toNat - bound ≤ q → q < sp.toNat → canRead (addr q) 1 = true)
    (hk1 : 8 ≤ k) (hk2 : k ≤ bound) :
    canReadSpan canRead (sp - BitVec.ofNat 64 k) 8 = true := by
  apply canReadSpan_of; intro j hj
  have hsub := sp_sub_toNat (by omega : bound ≤ sp.toNat) hk2
  have hlt := sp.isLt
  have hadd : ((sp - BitVec.ofNat 64 k) + BitVec.ofNat 64 j).toNat = sp.toNat - k + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [show (sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) = addr (sp.toNat - k + j) from by
    apply BitVec.eq_of_toNat_eq; rw [hadd]; simp [addr]; omega]
  exact hCR _ (by omega) (by omega)

private theorem read64Mem_outside (mem : Lantern.Reference.Memory) (wAddr : Addr) (v : BitVec 64)
    (hNoWrap : wAddr.toNat + 8 ≤ 2 ^ 64) (rAddr : Addr)
    (hDisj : ∀ j < 8, ¬Within wAddr.toNat 8 (rAddr + BitVec.ofNat 64 j)) :
    read64Mem (store64Mem mem wAddr v) rAddr = read64Mem mem rAddr := by
  simp only [read64Mem]
  have h0 : store64Mem mem wAddr v rAddr = mem rAddr :=
    memWrite64_outside_addr mem wAddr v hNoWrap rAddr (by simpa using hDisj 0 (by decide))
  have h1 := memWrite64_outside_addr mem wAddr v hNoWrap (rAddr + 1#64) (hDisj 1 (by decide))
  have h2 := memWrite64_outside_addr mem wAddr v hNoWrap (rAddr + 2#64) (hDisj 2 (by decide))
  have h3 := memWrite64_outside_addr mem wAddr v hNoWrap (rAddr + 3#64) (hDisj 3 (by decide))
  have h4 := memWrite64_outside_addr mem wAddr v hNoWrap (rAddr + 4#64) (hDisj 4 (by decide))
  have h5 := memWrite64_outside_addr mem wAddr v hNoWrap (rAddr + 5#64) (hDisj 5 (by decide))
  have h6 := memWrite64_outside_addr mem wAddr v hNoWrap (rAddr + 6#64) (hDisj 6 (by decide))
  have h7 := memWrite64_outside_addr mem wAddr v hNoWrap (rAddr + 7#64) (hDisj 7 (by decide))
  rw [h7, h6, h5, h4, h3, h2, h1, h0]

private theorem code_after_store64 (mem : Lantern.Reference.Memory) (base wAddr : Addr) (v : BitVec 64)
    (n : Nat) (codeFn : Nat → BitVec 8)
    (hWinW : RAMWindow wAddr 8)
    (hCode : ∀ i < n, mem (base + BitVec.ofNat 64 i) = codeFn i)
    (hDisj : ∀ k < n, ∀ j < 8, base + BitVec.ofNat 64 k ≠ wAddr + BitVec.ofNat 64 j) :
    ∀ i < n, store64Mem mem wAddr v (base + BitVec.ofNat 64 i) = codeFn i := by
  intro i hi
  have hns : ¬Within wAddr.toNat 8 (base + BitVec.ofNat 64 i) := by
    intro hw; unfold Within at hw
    have hltW := hWinW.noWrap
    have hltB := (base + BitVec.ofNat 64 i).isLt
    let x := (base + BitVec.ofNat 64 i).toNat
    let d := x - wAddr.toNat
    have hd : d < 8 := by omega
    exact hDisj i hi d hd (by
      apply BitVec.eq_of_toNat_eq
      rw [addr_add_toNat (a := wAddr) (k := d) (by omega)]
      change x = wAddr.toNat + d
      omega)
  rw [memWrite64_outside_addr _ _ _ hWinW.noWrap _ hns]
  exact hCode i hi

private theorem cpuStep_c3_0 (s : CPU) : cpuStep s c3Inst0 =
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU c3Inst0 s := rfl

private theorem cpuStep_c3_2 (s : CPU) : cpuStep s c3Inst2 =
    _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU c3Inst2 s := rfl

private theorem c3_run {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (p : Preset) (c3Base : Addr)
    (hB0 : ScalarBoard m0) (hA0 : StateAgrees canRead m0 s0)
    (hWin3 : RAMWindow c3Base 12) (hAlign3 : c3Base.toNat % 4 = 0)
    (hCR3 : ∀ j < 12, canRead (c3Base + BitVec.ofNat 64 j) 1 = true)
    (hCode3 : ∀ i < 10, s0.mem (c3Base + BitVec.ofNat 64 i) = (CompBytes p)[i]!.toBitVec)
    (hPc0 : s0.pc = c3Base) (hRa2 : (s0.reg 1#5).toNat % 2 = 0)
    (hA0Win : RAMWindow (s0.reg 10#5) 8) (hA0Align : (s0.reg 10#5).toNat % 8 = 0)
    (hA0CR : canReadSpan canRead (s0.reg 10#5) 8 = true)
    (hA1Win : RAMWindow (s0.reg 11#5) 8) (hA1Align : (s0.reg 11#5).toNat % 8 = 0)
    (hDisj : ∀ k < 10, ∀ j < 8, c3Base + BitVec.ofNat 64 k ≠ s0.reg 11#5 + BitVec.ofNat 64 j) :
    let slotVal := read64Mem s0.mem (s0.reg 10#5)
    let sh : Nat := if p = .mainnet then 5 else 3
    let epochVal := slotVal >>> sh
    ∃ fc3Sail fc3Cpu evsC3,
      (∀ d mPost sPost evsPost,
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead (d + 1) fc3Sail fc3Cpu mPost sPost evsPost →
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead (d + 1 + 1) m0 s0 mPost sPost (evsC3 ++ evsPost)) ∧
      (∀ d mPost sPost evsPost,
        SailDWalk canRead (d + 1) fc3Sail fc3Cpu mPost sPost evsPost →
        SailDWalk canRead (d + 1 + 1) m0 s0 mPost sPost (evsC3 ++ evsPost)) ∧
      ScalarBoard fc3Sail ∧
      StateAgrees canRead fc3Sail fc3Cpu ∧
      fc3Cpu.pc = s0.reg 1#5 ∧
      fc3Cpu.reg 2#5 = s0.reg 2#5 ∧
      fc3Cpu.reg 10#5 = 0#64 ∧
      fc3Cpu.mem = store64Mem s0.mem (s0.reg 11#5) epochVal ∧
      evsC3.length = 5 ∧
      (∀ ev ∈ evsC3, ev.sp = s0.reg 2#5) ∧
      evsC3.filterMap Event.target = [] ∧
      ((evsC3.flatMap Event.accesses).filter fun da => !da.write) = [⟨false, s0.reg 10#5, 8⟩] ∧
      ((evsC3.flatMap Event.accesses).filter fun da => da.write) = [⟨true, s0.reg 11#5, 8⟩] := by
  intro slotVal sh epochVal
  let codeFn : Nat → BitVec 8 := fun i => (CompBytes p)[i]!.toBitVec
  have hSpan3 : ∀ d' off', off' + d' ≤ 12 → canReadSpan canRead (c3Base + BitVec.ofNat 64 off') d' = true :=
    fun d' off' hd => by
      apply canReadSpan_of; intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hCR3 (off' + j) (by omega)
  -- Step 0: c.ld a2, 0(a0) at 0
  have hcw0 : (codeFn (0 + 1)).append (codeFn 0) = 0x6110#16 := by cases p <;> decide
  have hexp0 : (executeSupported c3Inst0).run (setNextPC m0 (cpuAdvance s0 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, false, 8))))
        (setNextPC m0 (cpuAdvance s0 2).pc) := rfl
  have ha0z : s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64 = s0.reg 10#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hSeq0 : cpuPut (cpuAdvance s0 2) 12#5 (read64Mem s0.mem (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64)) =
      cpuStep s0 c3Inst0 := by
    rw [cpuStep_c3_0]
    dsimp only [c3Inst0, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut]
    rw [comp_memRead64_eq]
    have hz : zero_extend (0#5 +++ 0#3) = (0#64 : Addr) := rfl
    rw [ha0z, hz, BitVec.add_zero,
      show (creg2reg_idx (cregidx.Cregidx 4#3)).1 = 12#5 from rfl,
      show (creg2reg_idx (cregidx.Cregidx 2#3)).1 = 10#5 from rfl]
    rfl
  obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_load8 m0 s0 hB0 hA0 c3Base 10 12 codeFn 0 (by decide) (by decide) (by decide)
    hWin3 hAlign3 hSpan3 hCode3 (by rw [hPc0, BitVec.add_zero]) 0x6110#16 hcw0 (by decide)
    c3Inst0 10#5 12#5 0#12 (fun _ => by decide) (dec_rvc_ld_a2_a0 m0 hB0) hexp0
    (by rwa [ha0z]) (by rwa [ha0z]) (by rwa [ha0z]) hSeq0
  obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep s0 c3Inst0 := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance s0 2) 12#5 (read64Mem s0.mem (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64)) :=
    hs1_val.trans hSeq0.symm
  have hs1_pc : s1.pc = c3Base + 2#64 := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPc0]
  have hs1_sp : s1.reg 2#5 = s0.reg 2#5 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_ra : s1.reg 1#5 = s0.reg 1#5 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_a1 : s1.reg 11#5 = s0.reg 11#5 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_a2 : s1.reg 12#5 = slotVal := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), ha0z]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def]; rfl
  have ha1' : StateAgrees canRead m1 s1 := hs1_val ▸ ha1
  -- Step 1: c.srli a2, sh at 2
  have hcw1 : (codeFn (2 + 1)).append (codeFn 2) = if p = .mainnet then 0x8215#16 else 0x820d#16 := by
    cases p <;> decide
  have hrvc1 : isRVC (if p = .mainnet then 0x8215#16 else 0x820d#16) = true := by
    cases p <;> decide
  have hdec1 : (ext_decode_compressed (if p = .mainnet then 0x8215#16 else 0x820d#16)).run m1 =
      .ok (c3Inst1 p) m1 := by
    cases p
    · exact dec_rvc_srli_main m1 hb1
    · exact dec_rvc_srli_min m1 hb1
  let exp1 : instruction :=
    .Make_instruction_S (.SHIFTIOP ((if p = .mainnet then 5#6 else 3#6), .Regidx 12#5, .Regidx 12#5, .SRLI))
  have hexp1 : (executeSupported (c3Inst1 p)).run (setNextPC m1 (cpuAdvance s1 2).pc) =
      .ok (.ExecuteAs exp1) (setNextPC m1 (cpuAdvance s1 2).pc) := by
    cases p <;> rfl
  have hexec1 : (executeSupported exp1).run (setNextPC m1 (cpuAdvance s1 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m1 (cpuAdvance s1 2).pc) 12#5 (s1.reg 12#5 >>> sh)) := by
    have hregsNext := ha1'.regs.next (cpuAdvance s1 2).pc
    have h1 := exec_SHIFTIOP (setNextPC m1 (cpuAdvance s1 2).pc) s1 hregsNext
      (if p = .mainnet then 5#6 else 3#6) 12#5 12#5 .SRLI
    cases p <;> simpa [exp1, sh] using h1
  have hSeq1 : cpuPut (cpuAdvance s1 2) 12#5 (s1.reg 12#5 >>> sh) = cpuStep s1 (c3Inst1 p) := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s1 (c3Inst1 p)
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut]
    cases p <;> rfl
  obtain ⟨m2, hm2, hb2, ha2⟩ := step_rvc_gpr m1 s1 hb1 ha1' c3Base 10 12 codeFn 2 (by decide) (by decide) (by decide)
    hWin3 hAlign3 hSpan3 (hs1_mem ▸ hCode3) hs1_pc _ hcw1 hrvc1 (c3Inst1 p) exp1 12#5 (s1.reg 12#5 >>> sh)
    (fun h => by omega) hdec1 hexp1 hexec1 hSeq1
  obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 (c3Inst1 p) := ⟨_, rfl⟩
  have hs2_def : s2 = cpuPut (cpuAdvance s1 2) 12#5 (s1.reg 12#5 >>> sh) := hs2_val.trans hSeq1.symm
  have hs2_pc : s2.pc = c3Base + 4#64 := by
    rw [hs2_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_sp : s2.reg 2#5 = s0.reg 2#5 := by
    rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs1_sp]
  have hs2_ra : s2.reg 1#5 = s0.reg 1#5 := by
    rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs1_ra]
  have hs2_a1 : s2.reg 11#5 = s0.reg 11#5 := by
    rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs1_a1]
  have hs2_a2 : s2.reg 12#5 = epochVal := by
    rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs1_a2]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, ← hs1_mem]; rfl
  have ha2' : StateAgrees canRead m2 s2 := hs2_val ▸ ha2
  -- Step 2: c.sd a2, 0(a1) at 4
  have hcw2 : (codeFn (4 + 1)).append (codeFn 4) = 0xe190#16 := by cases p <;> decide
  have hexp2 : (executeSupported c3Inst2).run (setNextPC m2 (cpuAdvance s2 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8))))
        (setNextPC m2 (cpuAdvance s2 2).pc) := rfl
  have ha1z : s2.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s0.reg 11#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs2_a1]
  have hSeq2 : { cpuAdvance s2 2 with
      mem := store64Mem s2.mem (s2.reg 11#5 + (0#12 : BitVec 12).signExtend 64) (s2.reg 12#5) } =
      cpuStep s2 c3Inst2 := by
    rw [cpuStep_c3_2]
    dsimp only [c3Inst2, _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg]
    have hz : zero_extend (0#5 +++ 0#3) = (0#64 : Addr) := rfl
    rw [hz, BitVec.add_zero, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero,
      comp_memWrite64_eq _ _ _ (hs2_a1 ▸ hA1Win.noWrap),
      show (creg2reg_idx (cregidx.Cregidx 3#3)).1 = 11#5 from rfl,
      show (creg2reg_idx (cregidx.Cregidx 4#3)).1 = 12#5 from rfl]
    rfl
  obtain ⟨m3, hm3, hb3, ha3⟩ := step_rvc_store8 m2 s2 hb2 ha2' c3Base 10 12 codeFn 4 (by decide) (by decide) (by decide)
    hWin3 hAlign3 hSpan3 (hs2_mem ▸ hCode3) hs2_pc 0xe190#16 hcw2 (by decide) c3Inst2 12#5 11#5 0#12
    (fun _ => by decide) (dec_rvc_sd_a2_a1 m2 hb2) hexp2
    (by rwa [ha1z]) (by rwa [ha1z]) hSeq2
  obtain ⟨s3, hs3_val⟩ : ∃ s3, s3 = cpuStep s2 c3Inst2 := ⟨_, rfl⟩
  have hs3_def : s3 = { cpuAdvance s2 2 with
      mem := store64Mem s2.mem (s2.reg 11#5 + (0#12 : BitVec 12).signExtend 64) (s2.reg 12#5) } :=
    hs3_val.trans hSeq2.symm
  have hs3_pc : s3.pc = c3Base + 6#64 := by
    rw [hs3_def]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_sp : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg, hs2_sp]
  have hs3_ra : s3.reg 1#5 = s0.reg 1#5 := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg, hs2_ra]
  have hs3_mem : s3.mem = store64Mem s0.mem (s0.reg 11#5) epochVal := by
    rw [hs3_def, hs2_mem, ha1z, hs2_a2]
  have ha3' : StateAgrees canRead m3 s3 := hs3_val ▸ ha3
  have hCode3' : ∀ i < 10, s3.mem (c3Base + BitVec.ofNat 64 i) = codeFn i :=
    hs3_mem ▸ code_after_store64 s0.mem c3Base (s0.reg 11#5) epochVal 10 codeFn hA1Win hCode3 hDisj
  -- Step 3: c.li a0, 0 at 6
  have hcw3 : (codeFn (6 + 1)).append (codeFn 6) = 0x4501#16 := by cases p <;> decide
  have hexp3 : (executeSupported c3Inst3).run (setNextPC m3 (cpuAdvance s3 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI))))
        (setNextPC m3 (cpuAdvance s3 2).pc) := rfl
  have hexec3 : (executeSupported (.Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI)))).run
      (setNextPC m3 (cpuAdvance s3 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m3 (cpuAdvance s3 2).pc) 10#5 0#64) := by
    have hregsNext := ha3'.regs.next (cpuAdvance s3 2).pc
    have hz3 : s3.reg 0#5 = 0#64 := Option.some.inj (ha3'.regs.gprs 0#5).symm
    simpa [zreg_eq, hz3] using exec_ITYPE (setNextPC m3 (cpuAdvance s3 2).pc) s3 hregsNext 0#12 0#5 10#5 .ADDI
  have hSeq3 : cpuPut (cpuAdvance s3 2) 10#5 0#64 = cpuStep s3 c3Inst3 := rfl
  obtain ⟨m4, hm4, hb4, ha4⟩ := step_rvc_gpr m3 s3 hb3 ha3' c3Base 10 12 codeFn 6 (by decide) (by decide) (by decide)
    hWin3 hAlign3 hSpan3 hCode3' hs3_pc 0x4501#16 hcw3 (by decide) c3Inst3 _ 10#5 0#64
    (fun h => by omega) (dec_rvc_li_a0_0 m3 hb3) hexp3 hexec3 hSeq3
  obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = cpuStep s3 c3Inst3 := ⟨_, rfl⟩
  have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 10#5 0#64 := hs4_val.trans hSeq3.symm
  have hs4_pc : s4.pc = c3Base + 8#64 := by
    rw [hs4_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
  have hs4_sp : s4.reg 2#5 = s0.reg 2#5 := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs3_sp]
  have hs4_ra : s4.reg 1#5 = s0.reg 1#5 := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs3_ra]
  have hs4_a0 : s4.reg 10#5 = 0#64 := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
  have hs4_mem : s4.mem = store64Mem s0.mem (s0.reg 11#5) epochVal := by rw [hs4_def, ← hs3_mem]; rfl
  have ha4' : StateAgrees canRead m4 s4 := hs4_val ▸ ha4
  have hCode4 : ∀ i < 10, s4.mem (c3Base + BitVec.ofNat 64 i) = codeFn i := by
    intro i hi; rw [hs4_mem, ← hs3_mem]; exact hCode3' i hi
  -- Step 4: c.jr ra at 8
  have hcw4 : (codeFn (8 + 1)).append (codeFn 8) = 0x8082#16 := by cases p <;> decide
  obtain ⟨m5, hm5, hb5, ha5⟩ := step_rvc_jr m4 s4 hb4 ha4' c3Base 10 12 codeFn 8 (by decide) (by decide) (by decide)
    hWin3 hAlign3 hSpan3 hCode4 hs4_pc hcw4 (fun _ => by decide) (hs4_ra ▸ hRa2)
  obtain ⟨s5, hs5_val⟩ : ∃ s5, s5 = cpuStep s4 c3Inst4 := ⟨_, rfl⟩
  have hs5_def : s5 = { s4 with pc := s4.reg 1#5 } := hs5_val
  have hs5_pc : s5.pc = s0.reg 1#5 := by rw [hs5_def]; exact hs4_ra
  have hs5_sp : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5_def]; exact hs4_sp
  have hs5_a0 : s5.reg 10#5 = 0#64 := by rw [hs5_def]; exact hs4_a0
  have hs5_mem : s5.mem = store64Mem s0.mem (s0.reg 11#5) epochVal := by rw [hs5_def]; exact hs4_mem
  have ha5' : StateAgrees canRead m5 s5 := hs5_val ▸ ha5
  let ev0 := mkEvent s0 c3Inst0
  let ev1 := mkEvent s1 (c3Inst1 p)
  let ev2 := mkEvent s2 c3Inst2
  let ev3 := mkEvent s3 c3Inst3
  let ev4 := mkEvent s4 c3Inst4
  let evs := [ev0, ev1, ev2, ev3, ev4]
  have hLiftPrev : ∀ d mPost sPost evsPost,
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead (d + 1) m5 s5 mPost sPost evsPost →
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead (d + 1 + 1) m0 s0 mPost sPost (evs ++ evsPost) := by
    intro d mPost sPost evsPost hPost
    exact
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm1 hs1_val ha1' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by cases p <;> decide) (by cases p <;> decide) hm2 hs2_val ha2' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm3 hs3_val ha3' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm4 hs4_val ha4' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.ret (by decide) hm5 hs5_val ha5' hPost))))
  have hLiftFin : ∀ d mPost sPost evsPost,
      SailDWalk canRead (d + 1) m5 s5 mPost sPost evsPost →
      SailDWalk canRead (d + 1 + 1) m0 s0 mPost sPost (evs ++ evsPost) := by
    intro d mPost sPost evsPost hPost
    exact
      SailDWalk.step (by decide) (by decide) hm1 hs1_val ha1' (
      SailDWalk.step (by cases p <;> decide) (by cases p <;> decide) hm2 hs2_val ha2' (
      SailDWalk.step (by decide) (by decide) hm3 hs3_val ha3' (
      SailDWalk.step (by decide) (by decide) hm4 hs4_val ha4' (
      SailDWalk.ret (by decide) hm5 hs5_val ha5' hPost))))
  have hda0 : dataAccessesAt s0 c3Inst0 = [⟨false, s0.reg 10#5, 8⟩] := by
    simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg]
    rw [show (creg2reg_idx (cregidx.Cregidx 2#3)).1 = 10#5 from rfl,
      show zero_extend 0#8 = (0#64 : Addr) from rfl, BitVec.add_zero]
  have hda1 : dataAccessesAt s1 (c3Inst1 p) = [] := by cases p <;> rfl
  have hda2 : dataAccessesAt s2 c3Inst2 = [⟨true, s0.reg 11#5, 8⟩] := by
    simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg]
    rw [show (creg2reg_idx (cregidx.Cregidx 3#3)).1 = 11#5 from rfl,
      show zero_extend 0#8 = (0#64 : Addr) from rfl, BitVec.add_zero, hs2_a1]
  have hda3 : dataAccessesAt s3 c3Inst3 = [] := rfl
  have hda4 : dataAccessesAt s4 c3Inst4 = [] := rfl
  refine ⟨m5, s5, evs, hLiftPrev, hLiftFin, hb5, ha5', hs5_pc, hs5_sp, hs5_a0, hs5_mem, rfl, ?_, ?_, ?_, ?_⟩
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact hs1_sp
    · exact hs2_sp
    · exact hs3_sp
    · exact hs4_sp
  · dsimp only [evs, ev0, ev1, ev2, ev3, ev4, mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.targetAt,
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.targetAt,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt]
    cases p <;> rfl
  · simp [evs, ev0, ev1, ev2, ev3, ev4, mkEvent, hda0, hda1, hda2, hda3, hda4]
  · simp [evs, ev0, ev1, ev2, ev3, ev4, mkEvent, hda0, hda1, hda2, hda3, hda4]

private theorem c1_run {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (p : Preset) (c1Base c3Base : Addr)
    (hi3 : BitVec 20) (lo3 : BitVec 12)
    (hB0 : ScalarBoard m0) (hA0 : StateAgrees canRead m0 s0)
    (hWin1 : RAMWindow c1Base 24) (hAlign1 : c1Base.toNat % 4 = 0)
    (hCR1 : ∀ j < 24, canRead (c1Base + BitVec.ofNat 64 j) 1 = true)
    (hCode1 : ∀ i < 22, s0.mem (c1Base + BitVec.ofNat 64 i) =
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i)
    (hReach3 : c1Base + 8#64 + hi3.signExtend 64 <<< 12 + lo3.signExtend 64 = c3Base)
    (hWin3 : RAMWindow c3Base 12) (hAlign3 : c3Base.toNat % 4 = 0)
    (hCR3 : ∀ j < 12, canRead (c3Base + BitVec.ofNat 64 j) 1 = true)
    (hCode3 : ∀ i < 10, s0.mem (c3Base + BitVec.ofNat 64 i) = (CompBytes p)[i]!.toBitVec)
    (hPc0 : s0.pc = c1Base) (hRa2 : (s0.reg 1#5).toNat % 2 = 0)
    (hSp : 0x80000000 + 16 ≤ (s0.reg 2#5).toNat ∧ (s0.reg 2#5).toNat ≤ 0x100000000)
    (hSp16 : (s0.reg 2#5).toNat % 16 = 0)
    (hSpCR : ∀ q, (s0.reg 2#5).toNat - 16 ≤ q → q < (s0.reg 2#5).toNat → canRead (addr q) 1 = true)
    (hSlotWin : RAMWindow (s0.reg 10#5 + 48#64) 8)
    (hSlotAlign : (s0.reg 10#5 + 48#64).toNat % 8 = 0)
    (hSlotCR : canReadSpan canRead (s0.reg 10#5 + 48#64) 8 = true)
    (hSlotDisjSp : ∀ j < 8, ¬Within (s0.reg 2#5 - 16#64).toNat 8 ((s0.reg 10#5 + 48#64) + BitVec.ofNat 64 j))
    (hOutWin : RAMWindow (s0.reg 11#5) 8) (hOutAlign : (s0.reg 11#5).toNat % 8 = 0)
    (hOutDisjSp : ∀ j < 8, ¬Within (s0.reg 11#5).toNat 8 ((s0.reg 2#5 - 16#64) + BitVec.ofNat 64 j))
    (hDisj1_sp : ∀ k < 22, ∀ j < 8, c1Base + BitVec.ofNat 64 k ≠ (s0.reg 2#5 - 16#64) + BitVec.ofNat 64 j)
    (hDisj3_sp : ∀ k < 10, ∀ j < 8, c3Base + BitVec.ofNat 64 k ≠ (s0.reg 2#5 - 16#64) + BitVec.ofNat 64 j)
    (hDisj1_out : ∀ k < 22, ∀ j < 8, c1Base + BitVec.ofNat 64 k ≠ s0.reg 11#5 + BitVec.ofNat 64 j)
    (hDisj3_out : ∀ k < 10, ∀ j < 8, c3Base + BitVec.ofNat 64 k ≠ s0.reg 11#5 + BitVec.ofNat 64 j) :
    let slotVal := read64Mem s0.mem (s0.reg 10#5 + 48#64)
    let sh : Nat := if p = .mainnet then 5 else 3
    let epochVal := slotVal >>> sh
    ∃ fc1Sail fc1Cpu evsC1,
      (∀ d mPost sPost evsPost,
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead d fc1Sail fc1Cpu mPost sPost evsPost →
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead (d + 1) m0 s0 mPost sPost (evsC1 ++ evsPost)) ∧
      (∀ d mPost sPost evsPost,
        SailDWalk canRead d fc1Sail fc1Cpu mPost sPost evsPost →
        SailDWalk canRead (d + 1) m0 s0 mPost sPost (evsC1 ++ evsPost)) ∧
      ScalarBoard fc1Sail ∧
      StateAgrees canRead fc1Sail fc1Cpu ∧
      fc1Cpu.pc = s0.reg 1#5 ∧
      fc1Cpu.reg 2#5 = s0.reg 2#5 ∧
      fc1Cpu.reg 10#5 = 0#64 ∧
      fc1Cpu.mem = store64Mem (store64Mem s0.mem (s0.reg 2#5 - 16#64) (s0.reg 1#5)) (s0.reg 11#5) epochVal ∧
      evsC1.length = 13 ∧
      (∀ ev ∈ evsC1, ev.sp = s0.reg 2#5 ∨ ev.sp = s0.reg 2#5 - 16#64) ∧
      evsC1.filterMap Event.target = [c3Base] ∧
      ((evsC1.flatMap Event.accesses).filter fun da => !da.write) =
        [⟨false, s0.reg 10#5 + 48#64, 8⟩, ⟨false, s0.reg 2#5 - 16#64, 8⟩] ∧
      ((evsC1.flatMap Event.accesses).filter fun da => da.write) =
        [⟨true, s0.reg 2#5 - 16#64, 8⟩, ⟨true, s0.reg 11#5, 8⟩] := by
  intro slotVal sh epochVal
  let codeFn : Nat → BitVec 8 := _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3
  have hSpan1 : ∀ d' off', off' + d' ≤ 24 → canReadSpan canRead (c1Base + BitVec.ofNat 64 off') d' = true :=
    fun d' off' hd => by
      apply canReadSpan_of; intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hCR1 (off' + j) (by omega)
  have hSub16 : s0.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64 = s0.reg 2#5 - 16#64 := by
    rw [show (0x30#6 : BitVec 6).signExtend 64 = (-16#64 : BitVec 64) from by decide, ← BitVec.sub_eq_add_neg]
  -- Step c1.0: c.addi sp, -16 at 0
  have hcw0 : (codeFn 1).append (codeFn 0) = 0x1141#16 := by
    simp [codeFn, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide
  let exp0 : instruction := .Make_instruction_I (.ITYPE ((0x30#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp0 : (executeSupported c1Inst0).run (setNextPC m0 (cpuAdvance s0 2).pc) =
      .ok (.ExecuteAs exp0) (setNextPC m0 (cpuAdvance s0 2).pc) := rfl
  have hexec0 : (executeSupported exp0).run (setNextPC m0 (cpuAdvance s0 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m0 (cpuAdvance s0 2).pc) 2#5 (s0.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64)) := by
    have h := exec_ITYPE (setNextPC m0 (cpuAdvance s0 2).pc) s0 (hA0.regs.next _) ((0x30#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
    rw [show ((0x30#6 : BitVec 6).signExtend 12).signExtend 64 = (0x30#6 : BitVec 6).signExtend 64 from by decide] at h
    exact h
  have hSeq0 : cpuPut (cpuAdvance s0 2) 2#5 (s0.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) = cpuStep s0 c1Inst0 := rfl
  obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_gpr m0 s0 hB0 hA0 c1Base 22 24 codeFn 0 (by decide) (by decide) (by decide)
    hWin1 hAlign1 hSpan1 hCode1 (by rw [hPc0, BitVec.add_zero]) 0x1141#16 hcw0 (by decide)
    c1Inst0 exp0 2#5 _ (fun _ => by decide) (dec_rvc_addi_sp_neg16 m0 hB0) hexp0 hexec0 hSeq0
  obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep s0 c1Inst0 := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance s0 2) 2#5 (s0.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) :=
    hs1_val.trans hSeq0.symm
  have hs1_pc : s1.pc = c1Base + 2#64 := by
    rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPc0]
  have hs1_sp : s1.reg 2#5 = s0.reg 2#5 - 16#64 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]; exact hSub16
  have hs1_ra : s1.reg 1#5 = s0.reg 1#5 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_a0 : s1.reg 10#5 = s0.reg 10#5 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_a1 : s1.reg 11#5 = s0.reg 11#5 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def]; rfl
  have ha1' : StateAgrees canRead m1 s1 := hs1_val ▸ ha1
  -- Step c1.1: c.sdsp ra, 0(sp) at 2
  have hcw1 : (codeFn 3).append (codeFn 2) = 0xe006#16 := by
    simp [codeFn, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide
  have hexp1 : (executeSupported c1Inst1).run (setNextPC m1 (cpuAdvance s1 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 1#5, .Regidx 2#5, 8))))
        (setNextPC m1 (cpuAdvance s1 2).pc) := rfl
  have hsp0z : s1.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s0.reg 2#5 - 16#64 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs1_sp]
  have hWinSp16 : RAMWindow (s0.reg 2#5 - 16#64) 8 := stkWin8 hSp (by decide) (by decide)
  have hAlignSp16 : (s0.reg 2#5 - 16#64).toNat % 8 = 0 := stkAlign8 hSp16 (by decide) (by omega)
  have hSeq1 : { cpuAdvance s1 2 with
      mem := store64Mem s1.mem (s1.reg 2#5 + (0#12 : BitVec 12).signExtend 64) (s1.reg 1#5) } =
      cpuStep s1 c1Inst1 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s1 c1Inst1
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep]
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    rfl
  obtain ⟨m2, hm2, hb2, ha2⟩ := step_rvc_store8 m1 s1 hb1 ha1' c1Base 22 24 codeFn 2 (by decide) (by decide) (by decide)
    hWin1 hAlign1 hSpan1 (hs1_mem ▸ hCode1) hs1_pc 0xe006#16 hcw1 (by decide) c1Inst1 1#5 2#5 0#12
    (fun h => by omega) (dec_rvc_sdsp_ra_0 m1 hb1) hexp1 (by rwa [hsp0z]) (by rwa [hsp0z]) hSeq1
  obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 c1Inst1 := ⟨_, rfl⟩
  have hs2_def : s2 = { cpuAdvance s1 2 with
      mem := store64Mem s1.mem (s1.reg 2#5 + (0#12 : BitVec 12).signExtend 64) (s1.reg 1#5) } :=
    hs2_val.trans hSeq1.symm
  have hs2_pc : s2.pc = c1Base + 4#64 := by
    rw [hs2_def]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_sp : s2.reg 2#5 = s0.reg 2#5 - 16#64 := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg, hs1_sp]
  have hs2_a0 : s2.reg 10#5 = s0.reg 10#5 := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg, hs1_a0]
  have hs2_a1 : s2.reg 11#5 = s0.reg 11#5 := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg, hs1_a1]
  have hs2_mem : s2.mem = store64Mem s0.mem (s0.reg 2#5 - 16#64) (s0.reg 1#5) := by
    rw [hs2_def, hs1_mem, hsp0z, hs1_ra]
  have ha2' : StateAgrees canRead m2 s2 := hs2_val ▸ ha2
  have hCode2_1 : ∀ i < 22, s2.mem (c1Base + BitVec.ofNat 64 i) = codeFn i :=
    hs2_mem ▸ code_after_store64 s0.mem c1Base (s0.reg 2#5 - 16#64) (s0.reg 1#5) 22 codeFn hWinSp16 hCode1 hDisj1_sp
  have hCode2_3 : ∀ i < 10, s2.mem (c3Base + BitVec.ofNat 64 i) = (CompBytes p)[i]!.toBitVec :=
    hs2_mem ▸ code_after_store64 s0.mem c3Base (s0.reg 2#5 - 16#64) (s0.reg 1#5) 10 _ hWinSp16 hCode3 hDisj3_sp
  -- Step c1.2: addi a0, a0, 48 at 4
  have hcw2 : (((codeFn 7).append (codeFn 6)).append (codeFn 5)).append (codeFn 4) = 0x03050513#32 := by
    simp [codeFn, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide
  have hnr2 : isRVC ((codeFn 5).append (codeFn 4)) = false := by
    simp [codeFn, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide
  have hexec2 : (executeSupported c1Inst2).run (setNextPC m2 (cpuAdvance s2 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m2 (cpuAdvance s2 4).pc) 10#5 (s2.reg 10#5 + 48#64)) := by
    simpa [c1Inst2] using exec_ITYPE (setNextPC m2 (cpuAdvance s2 4).pc) s2 (ha2'.regs.next _) 0x030#12 10#5 10#5 .ADDI
  have hSeq2 : cpuPut (cpuAdvance s2 4) 10#5 (s2.reg 10#5 + 48#64) = cpuStep s2 c1Inst2 := rfl
  obtain ⟨m3, hm3, hb3, ha3⟩ := step_base_gpr m2 s2 hb2 ha2' c1Base 22 24 codeFn 4 (by decide) (by decide) (by decide)
    hWin1 hAlign1 hSpan1 hCode2_1 hs2_pc 0x03050513#32 hcw2 hnr2 c1Inst2 10#5 (s2.reg 10#5 + 48#64)
    (dec_c1_2 m2 hb2) hexec2 hSeq2
  obtain ⟨s3, hs3_val⟩ : ∃ s3, s3 = cpuStep s2 c1Inst2 := ⟨_, rfl⟩
  have hs3_def : s3 = cpuPut (cpuAdvance s2 4) 10#5 (s2.reg 10#5 + 48#64) := hs3_val.trans hSeq2.symm
  have hs3_pc : s3.pc = c1Base + 8#64 := by
    rw [hs3_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_sp : s3.reg 2#5 = s0.reg 2#5 - 16#64 := by
    rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs2_sp]
  have hs3_a0 : s3.reg 10#5 = s0.reg 10#5 + 48#64 := by
    rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs2_a0]
  have hs3_a1 : s3.reg 11#5 = s0.reg 11#5 := by
    rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs2_a1]
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_def]; rfl
  have ha3' : StateAgrees canRead m3 s3 := hs3_val ▸ ha3
  -- Steps c1.3, c1.4: auipc + jalr to c3Base at 8
  obtain ⟨m4, m5, hm4, hb4, ha4, hm5, hb5, ha5, hs5_pc, hs5_ra, hs5_other, hs5_mem⟩ :=
    step_base_auipc_jalr m3 s3 hb3 ha3' c1Base 22 24 codeFn 8 (by decide) (by decide) (by decide)
      hWin1 hAlign1 hSpan1 (hs3_mem ▸ hCode2_1) hs3_pc hi3 lo3 c3Base
      rfl rfl rfl rfl rfl rfl rfl rfl hReach3 hAlign3
  obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = cpuStep s3 (c1Inst3 hi3) := ⟨_, rfl⟩
  have ha4' : StateAgrees canRead m4 s4 := hs4_val ▸ ha4
  obtain ⟨s5, hs5_val⟩ : ∃ s5, s5 = cpuStep s4 (c1Inst4 lo3) := ⟨_, rfl⟩
  have hs5_pc' : s5.pc = c3Base := hs5_val ▸ hs4_val ▸ hs5_pc
  have hs5_ra' : s5.reg 1#5 = c1Base + 16#64 := hs5_val ▸ hs4_val ▸ hs5_ra
  have hs5_sp : s5.reg 2#5 = s0.reg 2#5 - 16#64 := (hs5_val ▸ hs4_val ▸ hs5_other 2#5 (by decide)).trans hs3_sp
  have hs5_a0 : s5.reg 10#5 = s0.reg 10#5 + 48#64 := (hs5_val ▸ hs4_val ▸ hs5_other 10#5 (by decide)).trans hs3_a0
  have hs5_a1 : s5.reg 11#5 = s0.reg 11#5 := (hs5_val ▸ hs4_val ▸ hs5_other 11#5 (by decide)).trans hs3_a1
  have hs5_mem' : s5.mem = s2.mem := (hs5_val ▸ hs4_val ▸ hs5_mem).trans hs3_mem
  have ha5' : StateAgrees canRead m5 s5 := hs5_val ▸ hs4_val ▸ ha5
  have hSlotMem : read64Mem s5.mem (s5.reg 10#5) = slotVal := by
    rw [hs5_mem', hs5_a0, hs2_mem]
    exact read64Mem_outside s0.mem (s0.reg 2#5 - 16#64) (s0.reg 1#5) hWinSp16.noWrap (s0.reg 10#5 + 48#64) hSlotDisjSp
  have hRa5_2 : (s5.reg 1#5).toNat % 2 = 0 := by
    rw [hs5_ra']; exact s_pc_mod2 hWin1 hAlign1 (by decide) (by decide)
  obtain ⟨fc3Sail, fc3Cpu, evsC3, hPrevC3, hFinC3, hfc3_b, hfc3_a, hfc3_pc, hfc3_sp, hfc3_a0, hfc3_mem, hLenC3, hSpC3, hTgtC3, hRdC3, hWrC3⟩ :=
    c3_run m5 s5 p c3Base hb5 ha5' hWin3 hAlign3 hCR3 (hs5_mem' ▸ hCode2_3) hs5_pc' hRa5_2
      (hs5_a0 ▸ hSlotWin) (hs5_a0 ▸ hSlotAlign) (hs5_a0 ▸ hSlotCR)
      (hs5_a1 ▸ hOutWin) (hs5_a1 ▸ hOutAlign) (hs5_a1 ▸ hDisj3_out)
  have hfc3_pc' : fc3Cpu.pc = c1Base + 16#64 := hfc3_pc.trans hs5_ra'
  have hfc3_sp' : fc3Cpu.reg 2#5 = s0.reg 2#5 - 16#64 := hfc3_sp.trans hs5_sp
  have hfc3_mem' : fc3Cpu.mem = store64Mem s2.mem (s0.reg 11#5) epochVal := by
    rw [hfc3_mem, hSlotMem, hs5_mem', hs5_a1]
  have hCode6_1 : ∀ i < 22, fc3Cpu.mem (c1Base + BitVec.ofNat 64 i) = codeFn i :=
    hfc3_mem' ▸ code_after_store64 s2.mem c1Base (s0.reg 11#5) epochVal 22 codeFn hOutWin hCode2_1 hDisj1_out
  -- Step c1.5: c.ldsp ra, 0(sp) at 16
  have hcw5 : (codeFn 17).append (codeFn 16) = 0x6082#16 := by
    simp [codeFn, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide
  have hexp5 : (executeSupported c1Inst5).run (setNextPC fc3Sail (cpuAdvance fc3Cpu 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx 2#5, .Regidx 1#5, false, 8))))
        (setNextPC fc3Sail (cpuAdvance fc3Cpu 2).pc) := rfl
  have hfc3_sp0 : fc3Cpu.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s0.reg 2#5 - 16#64 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hfc3_sp']
  have hSpCR16 : canReadSpan canRead (s0.reg 2#5 - 16#64) 8 = true := stkCanRead8 hSp hSpCR (by decide) (by decide)
  have hReadRa : read64Mem fc3Cpu.mem (fc3Cpu.reg 2#5 + (0#12 : BitVec 12).signExtend 64) = s0.reg 1#5 := by
    rw [hfc3_sp0, hfc3_mem', hs2_mem, read64Mem_outside _ _ _ hOutWin.noWrap _ hOutDisjSp,
      read64Mem_store64Mem_self _ _ _ hWinSp16]
  have hSeq5 : cpuPut (cpuAdvance fc3Cpu 2) 1#5 (read64Mem fc3Cpu.mem (fc3Cpu.reg 2#5 + (0#12 : BitVec 12).signExtend 64)) =
      cpuStep fc3Cpu c1Inst5 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep fc3Cpu c1Inst5
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep]
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    rfl
  obtain ⟨m6, hm6, hb6, ha6⟩ := step_rvc_load8 fc3Sail fc3Cpu hfc3_b hfc3_a c1Base 22 24 codeFn 16 (by decide) (by decide) (by decide)
    hWin1 hAlign1 hSpan1 hCode6_1 hfc3_pc' 0x6082#16 hcw5 (by decide) c1Inst5 2#5 1#5 0#12
    (fun _ => by decide) (dec_rvc_ldsp_ra_0 fc3Sail hfc3_b) hexp5
    (by rwa [hfc3_sp0]) (by rwa [hfc3_sp0]) (by rwa [hfc3_sp0]) hSeq5
  obtain ⟨s6, hs6_val⟩ : ∃ s6, s6 = cpuStep fc3Cpu c1Inst5 := ⟨_, rfl⟩
  have hs6_def : s6 = cpuPut (cpuAdvance fc3Cpu 2) 1#5 (read64Mem fc3Cpu.mem (fc3Cpu.reg 2#5 + (0#12 : BitVec 12).signExtend 64)) :=
    hs6_val.trans hSeq5.symm
  have hs6_pc : s6.pc = c1Base + 18#64 := by
    rw [hs6_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hfc3_pc', BitVec.add_assoc]; rfl
  have hs6_sp : s6.reg 2#5 = s0.reg 2#5 - 16#64 := by
    rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hfc3_sp']
  have hs6_ra : s6.reg 1#5 = s0.reg 1#5 := by
    rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hReadRa]
  have hs6_a0 : s6.reg 10#5 = 0#64 := by
    rw [hs6_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hfc3_a0]
  have hs6_mem : s6.mem = fc3Cpu.mem := by rw [hs6_def]; rfl
  have ha6' : StateAgrees canRead m6 s6 := hs6_val ▸ ha6
  -- Step c1.6: c.addi sp, 16 at 18
  have hcw6 : (codeFn 19).append (codeFn 18) = 0x0141#16 := by
    simp [codeFn, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide
  let exp6 : instruction := .Make_instruction_I (.ITYPE ((0x10#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp6 : (executeSupported c1Inst6).run (setNextPC m6 (cpuAdvance s6 2).pc) =
      .ok (.ExecuteAs exp6) (setNextPC m6 (cpuAdvance s6 2).pc) := rfl
  have hexec6 : (executeSupported exp6).run (setNextPC m6 (cpuAdvance s6 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m6 (cpuAdvance s6 2).pc) 2#5 (s6.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64)) := by
    have h := exec_ITYPE (setNextPC m6 (cpuAdvance s6 2).pc) s6 (ha6'.regs.next _) ((0x10#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
    rw [show ((0x10#6 : BitVec 6).signExtend 12).signExtend 64 = (0x10#6 : BitVec 6).signExtend 64 from by decide] at h
    exact h
  have hSeq6 : cpuPut (cpuAdvance s6 2) 2#5 (s6.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) = cpuStep s6 c1Inst6 := rfl
  obtain ⟨m7, hm7, hb7, ha7⟩ := step_rvc_gpr m6 s6 hb6 ha6' c1Base 22 24 codeFn 18 (by decide) (by decide) (by decide)
    hWin1 hAlign1 hSpan1 (hs6_mem ▸ hCode6_1) hs6_pc 0x0141#16 hcw6 (by decide)
    c1Inst6 exp6 2#5 _ (fun h => by omega) (dec_rvc_addi_sp_16 m6 hb6) hexp6 hexec6 hSeq6
  obtain ⟨s7, hs7_val⟩ : ∃ s7, s7 = cpuStep s6 c1Inst6 := ⟨_, rfl⟩
  have hs7_def : s7 = cpuPut (cpuAdvance s6 2) 2#5 (s6.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) :=
    hs7_val.trans hSeq6.symm
  have hs7_pc : s7.pc = c1Base + 20#64 := by
    rw [hs7_def]; dsimp only [cpuPut, writeRegCpu, cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]; rfl
  have hs7_sp : s7.reg 2#5 = s0.reg 2#5 := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs6_sp,
      show (0x10#6 : BitVec 6).signExtend 64 = 16#64 from by decide]
    exact addr_sub_sub_cancel _ 16
  have hs7_ra : s7.reg 1#5 = s0.reg 1#5 := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs6_ra]
  have hs7_a0 : s7.reg 10#5 = 0#64 := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs6_a0]
  have hs7_mem : s7.mem = fc3Cpu.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem, hs6_mem]
  have ha7' : StateAgrees canRead m7 s7 := hs7_val ▸ ha7
  -- Step c1.7: c.jr ra at 20
  have hcw7 : (codeFn 21).append (codeFn 20) = 0x8082#16 := by
    simp [codeFn, _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte]; decide
  obtain ⟨m8, hm8, hb8, ha8⟩ := step_rvc_jr m7 s7 hb7 ha7' c1Base 22 24 codeFn 20 (by decide) (by decide) (by decide)
    hWin1 hAlign1 hSpan1 (hs7_mem ▸ hCode6_1) hs7_pc hcw7 (fun _ => by decide) (hs7_ra ▸ hRa2)
  obtain ⟨s8, hs8_val⟩ : ∃ s8, s8 = cpuStep s7 c1Inst7 := ⟨_, rfl⟩
  have hs8_def : s8 = { s7 with pc := s7.reg 1#5 } := hs8_val
  have hs8_pc : s8.pc = s0.reg 1#5 := by rw [hs8_def]; exact hs7_ra
  have hs8_sp : s8.reg 2#5 = s0.reg 2#5 := by rw [hs8_def]; exact hs7_sp
  have hs8_a0 : s8.reg 10#5 = 0#64 := by rw [hs8_def, cpu_with_pc_reg, hs7_a0]
  have hs8_mem : s8.mem = store64Mem (store64Mem s0.mem (s0.reg 2#5 - 16#64) (s0.reg 1#5)) (s0.reg 11#5) epochVal := by
    rw [hs8_def, hs7_mem, hfc3_mem', hs2_mem]
  have ha8' : StateAgrees canRead m8 s8 := hs8_val ▸ ha8
  let ev0 := mkEvent s0 c1Inst0
  let ev1 := mkEvent s1 c1Inst1
  let ev2 := mkEvent s2 c1Inst2
  let ev3 := mkEvent s3 (c1Inst3 hi3)
  let ev4 := mkEvent s4 (c1Inst4 lo3)
  let ev5 := mkEvent fc3Cpu c1Inst5
  let ev6 := mkEvent s6 c1Inst6
  let ev7 := mkEvent s7 c1Inst7
  let evsC1 := [ev0, ev1, ev2, ev3, ev4] ++ evsC3 ++ [ev5, ev6, ev7]
  have hLiftPrev : ∀ d mPost sPost evsPost,
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead d m8 s8 mPost sPost evsPost →
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead (d + 1) m0 s0 mPost sPost (evsC1 ++ evsPost) := by
    intro d mPost sPost evsPost hPost
    have hTail : _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead (d + 1) fc3Sail fc3Cpu mPost sPost
        ([ev5, ev6, ev7] ++ evsPost) :=
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm6 hs6_val ha6' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm7 hs7_val ha7' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.ret (by decide) hm8 hs8_val ha8' hPost))
    have hMid := hPrevC3 d mPost sPost ([ev5, ev6, ev7] ++ evsPost) hTail
    have hWalk : _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead (d + 1) m0 s0 mPost sPost
        ([ev0, ev1, ev2, ev3, ev4] ++ (evsC3 ++ ([ev5, ev6, ev7] ++ evsPost))) :=
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm1 hs1_val ha1' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm2 hs2_val ha2' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm3 hs3_val ha3' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step rfl rfl hm4 hs4_val ha4' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.call rfl hm5 hs5_val ha5' hMid))))
    simpa only [evsC1, List.append_assoc] using hWalk
  have hLiftFin : ∀ d mPost sPost evsPost,
      SailDWalk canRead d m8 s8 mPost sPost evsPost →
      SailDWalk canRead (d + 1) m0 s0 mPost sPost (evsC1 ++ evsPost) := by
    intro d mPost sPost evsPost hPost
    have hTail : SailDWalk canRead (d + 1) fc3Sail fc3Cpu mPost sPost ([ev5, ev6, ev7] ++ evsPost) :=
      SailDWalk.step (by decide) (by decide) hm6 hs6_val ha6' (
      SailDWalk.step (by decide) (by decide) hm7 hs7_val ha7' (
      SailDWalk.ret (by decide) hm8 hs8_val ha8' hPost))
    have hMid := hFinC3 d mPost sPost ([ev5, ev6, ev7] ++ evsPost) hTail
    have hWalk : SailDWalk canRead (d + 1) m0 s0 mPost sPost
        ([ev0, ev1, ev2, ev3, ev4] ++ (evsC3 ++ ([ev5, ev6, ev7] ++ evsPost))) :=
      SailDWalk.step (by decide) (by decide) hm1 hs1_val ha1' (
      SailDWalk.step (by decide) (by decide) hm2 hs2_val ha2' (
      SailDWalk.step (by decide) (by decide) hm3 hs3_val ha3' (
      SailDWalk.step rfl rfl hm4 hs4_val ha4' (
      SailDWalk.call rfl hm5 hs5_val ha5' hMid))))
    simpa only [evsC1, List.append_assoc] using hWalk
  have hs4_def' : s4 = cpuPut (cpuAdvance s3 4) 1#5 (s3.pc + (hi3 +++ 0#12).signExtend 64) := hs4_val
  have hs4_sp : s4.reg 2#5 = s0.reg 2#5 - 16#64 := by
    rw [hs4_def', cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs3_sp]
  have hs4_ra : s4.reg 1#5 = c1Base + 8#64 + hi3.signExtend 64 <<< 12 := by
    rw [hs4_def', cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs3_pc, signExtend_auipc_shift]
  have hda0 : dataAccessesAt s0 c1Inst0 = [] := rfl
  have hda1 : dataAccessesAt s1 c1Inst1 = [⟨true, s0.reg 2#5 - 16#64, 8⟩] := by
    simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt, c1Inst1, hs1_sp]
  have hda2 : dataAccessesAt s2 c1Inst2 = [] := rfl
  have hda3 : dataAccessesAt s3 (c1Inst3 hi3) = [] := rfl
  have hda4 : dataAccessesAt s4 (c1Inst4 lo3) = [] := rfl
  have hda5 : dataAccessesAt fc3Cpu c1Inst5 = [⟨false, s0.reg 2#5 - 16#64, 8⟩] := by
    simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt, c1Inst5, hfc3_sp']
  have hda6 : dataAccessesAt s6 c1Inst6 = [] := rfl
  have hda7 : dataAccessesAt s7 c1Inst7 = [] := rfl
  refine ⟨m8, s8, evsC1, hLiftPrev, hLiftFin, hb8, ha8', hs8_pc, hs8_sp, hs8_a0, hs8_mem, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evsC1, hLenC3]
  · intro ev hev
    simp only [evsC1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (((rfl | rfl | rfl | rfl | rfl) | hc3) | (rfl | rfl | rfl))
    · exact Or.inl rfl
    · exact Or.inr hs1_sp
    · exact Or.inr hs2_sp
    · exact Or.inr hs3_sp
    · exact Or.inr hs4_sp
    · exact Or.inr ((hSpC3 ev hc3).trans hs5_sp)
    · exact Or.inr hfc3_sp'
    · exact Or.inr hs6_sp
    · exact Or.inl hs7_sp
  · have ht4 : targetAt s4 (c1Inst4 lo3) = some (Sail.BitVec.update (s4.reg 1#5 + lo3.signExtend 64) 0 0#1) := rfl
    have hTgt : s4.reg 1#5 + lo3.signExtend 64 = c3Base := by rw [hs4_ra]; exact hReach3
    have hTgt2 : (s4.reg 1#5 + lo3.signExtend 64).toNat % 2 = 0 := by rw [hTgt]; omega
    dsimp only [evsC1]
    rw [List.filterMap_append, List.filterMap_append, hTgtC3]
    dsimp only [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, mkEvent]
    rw [ht4, sail_update_even _ hTgt2, hTgt]; rfl
  · simp only [evsC1, List.flatMap_append, List.filter_append, hRdC3, hs5_a0]
    simp [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, mkEvent, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7]
  · simp only [evsC1, List.flatMap_append, List.filter_append, hWrC3, hs5_a1]
    simp [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, mkEvent, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7]

private theorem prev_isCall_not_isRet {i : instruction}
    (hc : _root_.Lantern.RISCV64.lantern_get_previous_epoch.isCall i = true) :
    _root_.Lantern.RISCV64.lantern_get_previous_epoch.isRet i = false := by
  cases i with
  | Make_instruction_C c =>
    simp [_root_.Lantern.RISCV64.lantern_get_previous_epoch.isCall,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.isCall] at hc
  | Make_instruction_J j =>
    simp [_root_.Lantern.RISCV64.lantern_get_previous_epoch.isRet,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.isRet]
  | _ =>
    simp [_root_.Lantern.RISCV64.lantern_get_previous_epoch.isRet,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.isRet]

private theorem prev_sailDWalk_unique {canRead : Addr → Nat → Bool} {d : Nat}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead d m s m₁' s₁' evs₁)
    (w₂ : _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead d m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | done hRet₁ hRun₁ hCpu₁ _ =>
    cases w₂ with
    | done _ hRun₂ hCpu₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact ⟨(EStateM.Result.ok.inj hRun₂).2, hCpu₁.trans hCpu₂.symm, rfl⟩
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [prev_isCall_not_isRet hCall₂] at hRet₁; cases hRet₁
    | step _ hNotRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hNotRet₂; cases hNotRet₂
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
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [prev_isCall_not_isRet hCall₂] at hRet₁; cases hRet₁
    | step _ hNotRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hNotRet₂; cases hNotRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [prev_isCall_not_isRet hCall₁] at hRet₂; cases hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [prev_isCall_not_isRet hCall₁] at hRet₂; cases hRet₂
    | call _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩
    | step hNot₁ _ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hCall₁] at hNot₁; cases hNot₁
  | step hNot₁ hNotRet₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNotRet₁] at hRet₂; cases hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNotRet₁] at hRet₂; cases hRet₂
    | call hCall₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂; obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hNot₁] at hCall₂; cases hCall₂
    | step _ _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩

private theorem c2_run {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (c2Base : Addr)
    (hB0 : ScalarBoard m0) (hA0 : StateAgrees canRead m0 s0)
    (hWin2 : RAMWindow c2Base 20) (hAlign2 : c2Base.toNat % 4 = 0)
    (hCR2 : ∀ j < 20, canRead (c2Base + BitVec.ofNat 64 j) 1 = true)
    (hCode2 : ∀ i < 20, s0.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i)
    (hPc0 : s0.pc = c2Base) (hRa2 : (s0.reg 1#5).toNat % 2 = 0)
    (hAWin : RAMWindow (s0.reg 10#5) 8) (hAAlign : (s0.reg 10#5).toNat % 8 = 0)
    (hACR : canReadSpan canRead (s0.reg 10#5) 8 = true)
    (hBWin : RAMWindow (s0.reg 11#5) 8) (hBAlign : (s0.reg 11#5).toNat % 8 = 0)
    (hBCR : canReadSpan canRead (s0.reg 11#5) 8 = true)
    (hOutWin : RAMWindow (s0.reg 12#5) 8) (hOutAlign : (s0.reg 12#5).toNat % 8 = 0)
    (hDisj : ∀ k < 20, ∀ j < 8, c2Base + BitVec.ofNat 64 k ≠ s0.reg 12#5 + BitVec.ofNat 64 j) :
    let aVal := read64Mem s0.mem (s0.reg 10#5)
    let bVal := read64Mem s0.mem (s0.reg 11#5)
    let resVal := if bVal < aVal then aVal - bVal else 0#64
    ∃ fc2Sail fc2Cpu evsC2,
      (∀ d mPost sPost evsPost,
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead d fc2Sail fc2Cpu mPost sPost evsPost →
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead (d + 1) m0 s0 mPost sPost (evsC2 ++ evsPost)) ∧
      (∀ d mPost sPost evsPost,
        SailDWalk canRead d fc2Sail fc2Cpu mPost sPost evsPost →
        SailDWalk canRead (d + 1) m0 s0 mPost sPost (evsC2 ++ evsPost)) ∧
      ScalarBoard fc2Sail ∧
      StateAgrees canRead fc2Sail fc2Cpu ∧
      fc2Cpu.pc = s0.reg 1#5 ∧
      fc2Cpu.reg 2#5 = s0.reg 2#5 ∧
      fc2Cpu.reg 10#5 = 0#64 ∧
      fc2Cpu.mem = store64Mem s0.mem (s0.reg 12#5) resVal ∧
      evsC2.length = (if bVal < aVal then 8 else 7) ∧
      (∀ ev ∈ evsC2, ev.sp = s0.reg 2#5) ∧
      evsC2.filterMap Event.target = [] ∧
      ((evsC2.flatMap Event.accesses).filter fun da => !da.write) =
        [⟨false, s0.reg 10#5, 8⟩, ⟨false, s0.reg 11#5, 8⟩] ∧
      ((evsC2.flatMap Event.accesses).filter fun da => da.write) =
        [⟨true, s0.reg 12#5, 8⟩] := by
  intro aVal bVal resVal
  let codeFn : Nat → BitVec 8 := _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte
  have hSpan2 : ∀ d' off', off' + d' ≤ 20 → canReadSpan canRead (c2Base + BitVec.ofNat 64 off') d' = true :=
    fun d' off' hd => by
      apply canReadSpan_of; intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hCR2 (off' + j) (by omega)
  -- Step c2.0: c.ld a3, 0(a0) at 0
  have hcw0 : (codeFn 1).append (codeFn 0) = 0x6114#16 := by
    dsimp only [codeFn]
    rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_1,
        _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_0]; rfl
  have hexp0 : (executeSupported c2Inst0).run (setNextPC m0 (cpuAdvance s0 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 13#5, false, 8))))
        (setNextPC m0 (cpuAdvance s0 2).pc) := by
    dsimp only [executeSupported, executeScalar, c2Inst0, _root_.Lantern.RISCV64.lantern_saturating_sub.i0]; rfl
  have ha0z : s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64 = s0.reg 10#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hSeq0 : cpuPut (cpuAdvance s0 2) 13#5 (read64Mem s0.mem (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64)) =
      cpuStep s0 c2Inst0 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s0 c2Inst0
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, c2Inst0,
      _root_.Lantern.RISCV64.lantern_saturating_sub.i0, ha0z]
  obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_load8 m0 s0 hB0 hA0 c2Base 20 20 codeFn 0 (by decide) (by decide) (by decide)
    hWin2 hAlign2 hSpan2 hCode2 (by rw [hPc0, BitVec.add_zero]) 0x6114#16 hcw0 (by decide)
    c2Inst0 10#5 13#5 0#12 (fun _ => by decide) (dec_rvc_ld_a3_a0 m0 hB0) hexp0
    (by rwa [ha0z]) (by rwa [ha0z]) (by rwa [ha0z]) hSeq0
  obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep s0 c2Inst0 := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance s0 2) 13#5 (read64Mem s0.mem (s0.reg 10#5 + (0#12 : BitVec 12).signExtend 64)) :=
    hs1_val.trans hSeq0.symm
  have hs1_pc : s1.pc = c2Base + 2#64 := by rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPc0]
  have hs1_sp : s1.reg 2#5 = s0.reg 2#5 := by rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_ra : s1.reg 1#5 = s0.reg 1#5 := by rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_a1 : s1.reg 11#5 = s0.reg 11#5 := by rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_a2 : s1.reg 12#5 = s0.reg 12#5 := by rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_a3 : s1.reg 13#5 = aVal := by rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), ha0z]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def]; rfl
  have ha1' : StateAgrees canRead m1 s1 := hs1_val ▸ ha1
  -- Step c2.1: c.ld a4, 0(a1) at 2
  have hcw1 : (codeFn 3).append (codeFn 2) = 0x6198#16 := by
    dsimp only [codeFn]
    rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_3,
        _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_2]; rfl
  have hexp1 : (executeSupported c2Inst1).run (setNextPC m1 (cpuAdvance s1 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 14#5, false, 8))))
        (setNextPC m1 (cpuAdvance s1 2).pc) := by
    dsimp only [executeSupported, executeScalar, c2Inst1, _root_.Lantern.RISCV64.lantern_saturating_sub.i1]; rfl
  have ha1z : s1.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s0.reg 11#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs1_a1]
  have hSeq1 : cpuPut (cpuAdvance s1 2) 14#5 (read64Mem s1.mem (s1.reg 11#5 + (0#12 : BitVec 12).signExtend 64)) =
      cpuStep s1 c2Inst1 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s1 c2Inst1
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, c2Inst1,
      _root_.Lantern.RISCV64.lantern_saturating_sub.i1]
    rw [ha1z, hs1_a1]
  obtain ⟨m2, hm2, hb2, ha2⟩ := step_rvc_load8 m1 s1 hb1 ha1' c2Base 20 20 codeFn 2 (by decide) (by decide) (by decide)
    hWin2 hAlign2 hSpan2 (hs1_mem ▸ hCode2) hs1_pc 0x6198#16 hcw1 (by decide)
    c2Inst1 11#5 14#5 0#12 (fun _ => by decide) (dec_rvc_ld_a4_a1 m1 hb1) hexp1
    (by rwa [ha1z]) (by rwa [ha1z]) (by rwa [ha1z]) hSeq1
  obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 c2Inst1 := ⟨_, rfl⟩
  have hs2_def : s2 = cpuPut (cpuAdvance s1 2) 14#5 (read64Mem s1.mem (s1.reg 11#5 + (0#12 : BitVec 12).signExtend 64)) :=
    hs2_val.trans hSeq1.symm
  have hs2_pc : s2.pc = c2Base + 4#64 := by
    rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_sp : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs1_sp]
  have hs2_ra : s2.reg 1#5 = s0.reg 1#5 := by rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs1_ra]
  have hs2_a2 : s2.reg 12#5 = s0.reg 12#5 := by rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs1_a2]
  have hs2_a3 : s2.reg 13#5 = aVal := by rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs1_a3]
  have hs2_a4 : s2.reg 14#5 = bVal := by rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), ha1z, hs1_mem]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_def]; exact hs1_mem
  have ha2' : StateAgrees canRead m2 s2 := hs2_val ▸ ha2
  -- Step c2.2: c.li a5, 0 at 4
  have hcw2 : (codeFn 5).append (codeFn 4) = 0x4781#16 := by
    dsimp only [codeFn]
    rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_5,
        _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_4]; rfl
  let exp2 : instruction := .Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 15#5, .ADDI))
  have hexp2 : (executeSupported c2Inst2).run (setNextPC m2 (cpuAdvance s2 2).pc) =
      .ok (.ExecuteAs exp2) (setNextPC m2 (cpuAdvance s2 2).pc) := by
    dsimp only [executeSupported, executeScalar, c2Inst2, _root_.Lantern.RISCV64.lantern_saturating_sub.i2]; rfl
  have hexec2 : (executeSupported exp2).run (setNextPC m2 (cpuAdvance s2 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m2 (cpuAdvance s2 2).pc) 15#5 0#64) := by
    have hregsNext := ha2'.regs.next (cpuAdvance s2 2).pc
    have hz2 : s2.reg 0#5 = 0#64 := Option.some.inj (ha2'.regs.gprs 0#5).symm
    simpa [hz2] using exec_ITYPE (setNextPC m2 (cpuAdvance s2 2).pc) s2 hregsNext 0#12 0#5 15#5 .ADDI
  have hSeq2 : cpuPut (cpuAdvance s2 2) 15#5 0#64 = cpuStep s2 c2Inst2 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s2 c2Inst2
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, c2Inst2,
      _root_.Lantern.RISCV64.lantern_saturating_sub.i2]
  obtain ⟨m3, hm3, hb3, ha3⟩ := step_rvc_gpr m2 s2 hb2 ha2' c2Base 20 20 codeFn 4 (by decide) (by decide) (by decide)
    hWin2 hAlign2 hSpan2 (hs2_mem ▸ hCode2) hs2_pc 0x4781#16 hcw2 (by decide)
    c2Inst2 exp2 15#5 0#64 (fun _ => by decide) (dec_rvc_li_a5_0 m2 hb2) hexp2 hexec2 hSeq2
  obtain ⟨s3, hs3_val⟩ : ∃ s3, s3 = cpuStep s2 c2Inst2 := ⟨_, rfl⟩
  have hs3_def : s3 = cpuPut (cpuAdvance s2 2) 15#5 0#64 := hs3_val.trans hSeq2.symm
  have hs3_pc : s3.pc = c2Base + 6#64 := by
    rw [hs3_def, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
  have hs3_sp : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs2_sp]
  have hs3_ra : s3.reg 1#5 = s0.reg 1#5 := by rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs2_ra]
  have hs3_a2 : s3.reg 12#5 = s0.reg 12#5 := by rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs2_a2]
  have hs3_a3 : s3.reg 13#5 = aVal := by rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs2_a3]
  have hs3_a4 : s3.reg 14#5 = bVal := by rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs2_a4]
  have hs3_a5 : s3.reg 15#5 = 0#64 := by rw [hs3_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_def]; exact hs2_mem
  have ha3' : StateAgrees canRead m3 s3 := hs3_val ▸ ha3
  -- Step c2.3: bgeu a4, a3, +8 at 6
  obtain ⟨m4, hm4, hb4, ha4⟩ := step_c2_bgeu m3 s3 hb3 ha3' c2Base hWin2 hAlign2 hSpan2 (hs3_mem ▸ hCode2) hs3_pc
  obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = cpuStep s3 c2Inst3 := ⟨_, rfl⟩
  have hs4_def : s4 = if !(s3.reg 14#5 < s3.reg 13#5) then { s3 with pc := s3.pc + 8#64 } else cpuAdvance s3 4 := by
    rw [hs4_val]; rfl
  have hs4_sp : s4.reg 2#5 = s0.reg 2#5 := by
    rw [hs4_def]; split
    · rw [cpu_with_pc_reg, hs3_sp]
    · rw [cpuAdvance_reg, hs3_sp]
  have hs4_ra : s4.reg 1#5 = s0.reg 1#5 := by
    rw [hs4_def]; split
    · rw [cpu_with_pc_reg, hs3_ra]
    · rw [cpuAdvance_reg, hs3_ra]
  have hs4_a2 : s4.reg 12#5 = s0.reg 12#5 := by
    rw [hs4_def]; split
    · rw [cpu_with_pc_reg, hs3_a2]
    · rw [cpuAdvance_reg, hs3_a2]
  have hs4_a3 : s4.reg 13#5 = aVal := by
    rw [hs4_def]; split
    · rw [cpu_with_pc_reg, hs3_a3]
    · rw [cpuAdvance_reg, hs3_a3]
  have hs4_a4 : s4.reg 14#5 = bVal := by
    rw [hs4_def]; split
    · rw [cpu_with_pc_reg, hs3_a4]
    · rw [cpuAdvance_reg, hs3_a4]
  have hs4_a5 : s4.reg 15#5 = 0#64 := by
    rw [hs4_def]; split
    · rw [cpu_with_pc_reg, hs3_a5]
    · rw [cpuAdvance_reg, hs3_a5]
  have hs4_mem : s4.mem = s0.mem := by
    rw [hs4_def]; split
    · rw [cpu_with_pc_mem, hs3_mem]
    · rw [cpuAdvance_mem, hs3_mem]
  have ha4' : StateAgrees canRead m4 s4 := hs4_val ▸ ha4
  -- Shared tail helper starting at pc = c2Base + 14#64
  have c2_tail : ∀ (mT : SailMachine) (sT : CPU) (resV : Addr),
      ScalarBoard mT → StateAgrees canRead mT sT →
      sT.pc = c2Base + 14#64 → sT.reg 1#5 = s0.reg 1#5 → sT.reg 2#5 = s0.reg 2#5 →
      sT.reg 12#5 = s0.reg 12#5 → sT.reg 15#5 = resV → sT.mem = s0.mem →
      ∃ fc2Sail fc2Cpu evsT,
        (∀ d mPost sPost evsPost,
          _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead d fc2Sail fc2Cpu mPost sPost evsPost →
          _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead (d + 1) mT sT mPost sPost (evsT ++ evsPost)) ∧
        (∀ d mPost sPost evsPost,
          SailDWalk canRead d fc2Sail fc2Cpu mPost sPost evsPost →
          SailDWalk canRead (d + 1) mT sT mPost sPost (evsT ++ evsPost)) ∧
        ScalarBoard fc2Sail ∧ StateAgrees canRead fc2Sail fc2Cpu ∧
        fc2Cpu.pc = s0.reg 1#5 ∧ fc2Cpu.reg 2#5 = s0.reg 2#5 ∧ fc2Cpu.reg 10#5 = 0#64 ∧
        fc2Cpu.mem = store64Mem s0.mem (s0.reg 12#5) resV ∧
        evsT.length = 3 ∧
        (∀ ev ∈ evsT, ev.sp = s0.reg 2#5) ∧
        evsT.filterMap Event.target = [] ∧
        ((evsT.flatMap Event.accesses).filter fun da => !da.write) = [] ∧
        ((evsT.flatMap Event.accesses).filter fun da => da.write) = [⟨true, s0.reg 12#5, 8⟩] := by
    intro mT sT resV hbT haT hPcT hRaT hSpT hOutT hResT hMemT
    -- c2.5: c.sd a5, 0(a2) at 14
    have hcw5 : (codeFn 15).append (codeFn 14) = 0xe21c#16 := by
      dsimp only [codeFn]
      rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_15,
          _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_14]; rfl
    have hexp5 : (executeSupported c2Inst5).run (setNextPC mT (cpuAdvance sT 2).pc) =
        .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 15#5, .Regidx 12#5, 8))))
          (setNextPC mT (cpuAdvance sT 2).pc) := by
      dsimp only [executeSupported, executeScalar, c2Inst5, _root_.Lantern.RISCV64.lantern_saturating_sub.i5]; rfl
    have ha2z : sT.reg 12#5 + (0#12 : BitVec 12).signExtend 64 = s0.reg 12#5 := by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hOutT]
    have hSeq5 : { cpuAdvance sT 2 with
        mem := store64Mem sT.mem (sT.reg 12#5 + (0#12 : BitVec 12).signExtend 64) (sT.reg 15#5) } =
        cpuStep sT c2Inst5 := by
      change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep sT c2Inst5
      simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, c2Inst5,
        _root_.Lantern.RISCV64.lantern_saturating_sub.i5]
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; rfl
    obtain ⟨mT1, hmT1, hbT1, haT1⟩ := step_rvc_store8 mT sT hbT haT c2Base 20 20 codeFn 14 (by decide) (by decide) (by decide)
      hWin2 hAlign2 hSpan2 (hMemT ▸ hCode2) hPcT 0xe21c#16 hcw5 (by decide) c2Inst5 15#5 12#5 0#12
      (fun _ => by decide) (dec_rvc_sd_a5_a2 mT hbT) hexp5 (by rwa [ha2z]) (by rwa [ha2z]) hSeq5
    obtain ⟨sT1, hsT1_val⟩ : ∃ sT1, sT1 = cpuStep sT c2Inst5 := ⟨_, rfl⟩
    have hsT1_def : sT1 = { cpuAdvance sT 2 with
        mem := store64Mem sT.mem (sT.reg 12#5 + (0#12 : BitVec 12).signExtend 64) (sT.reg 15#5) } :=
      hsT1_val.trans hSeq5.symm
    have hsT1_pc : sT1.pc = c2Base + 16#64 := by
      rw [hsT1_def]; dsimp only [cpuAdvance]; rw [hPcT, BitVec.add_assoc]; rfl
    have hsT1_sp : sT1.reg 2#5 = s0.reg 2#5 := by rw [hsT1_def, cpu_with_mem_reg, cpuAdvance_reg, hSpT]
    have hsT1_ra : sT1.reg 1#5 = s0.reg 1#5 := by rw [hsT1_def, cpu_with_mem_reg, cpuAdvance_reg, hRaT]
    have hsT1_mem : sT1.mem = store64Mem s0.mem (s0.reg 12#5) resV := by
      rw [hsT1_def, hMemT, ha2z, hResT]
    have haT1' : StateAgrees canRead mT1 sT1 := hsT1_val ▸ haT1
    have hCodeT1 : ∀ i < 20, sT1.mem (c2Base + BitVec.ofNat 64 i) = codeFn i :=
      hsT1_mem ▸ code_after_store64 s0.mem c2Base (s0.reg 12#5) resV 20 codeFn hOutWin hCode2 hDisj
    -- c2.6: c.li a0, 0 at 16
    have hcw6 : (codeFn 17).append (codeFn 16) = 0x4501#16 := by
      dsimp only [codeFn]
      rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_17,
          _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_16]; rfl
    let exp6 : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI))
    have hexp6 : (executeSupported c2Inst6).run (setNextPC mT1 (cpuAdvance sT1 2).pc) =
        .ok (.ExecuteAs exp6) (setNextPC mT1 (cpuAdvance sT1 2).pc) := by
      dsimp only [executeSupported, executeScalar, c2Inst6, _root_.Lantern.RISCV64.lantern_saturating_sub.i6]; rfl
    have hexec6 : (executeSupported exp6).run (setNextPC mT1 (cpuAdvance sT1 2).pc) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC mT1 (cpuAdvance sT1 2).pc) 10#5 0#64) := by
      have hregsNext := haT1'.regs.next (cpuAdvance sT1 2).pc
      have hzT1 : sT1.reg 0#5 = 0#64 := Option.some.inj (haT1'.regs.gprs 0#5).symm
      simpa [exp6, zreg_eq, hzT1] using exec_ITYPE (setNextPC mT1 (cpuAdvance sT1 2).pc) sT1 hregsNext 0#12 0#5 10#5 .ADDI
    have hSeq6 : cpuPut (cpuAdvance sT1 2) 10#5 0#64 = cpuStep sT1 c2Inst6 := by
      change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep sT1 c2Inst6
      simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, c2Inst6,
        _root_.Lantern.RISCV64.lantern_saturating_sub.i6]
    obtain ⟨mT2, hmT2, hbT2, haT2⟩ := step_rvc_gpr mT1 sT1 hbT1 haT1' c2Base 20 20 codeFn 16 (by decide) (by decide) (by decide)
      hWin2 hAlign2 hSpan2 hCodeT1 hsT1_pc 0x4501#16 hcw6 (by decide)
      c2Inst6 exp6 10#5 0#64 (fun _ => by decide) (dec_rvc_li_a0_0 mT1 hbT1) hexp6 hexec6 hSeq6
    obtain ⟨sT2, hsT2_val⟩ : ∃ sT2, sT2 = cpuStep sT1 c2Inst6 := ⟨_, rfl⟩
    have hsT2_def : sT2 = cpuPut (cpuAdvance sT1 2) 10#5 0#64 := hsT2_val.trans hSeq6.symm
    have hsT2_pc : sT2.pc = c2Base + 18#64 := by
      rw [hsT2_def, cpuPut_pc, cpuAdvance_pc, hsT1_pc, BitVec.add_assoc]; rfl
    have hsT2_sp : sT2.reg 2#5 = s0.reg 2#5 := by rw [hsT2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hsT1_sp]
    have hsT2_ra : sT2.reg 1#5 = s0.reg 1#5 := by rw [hsT2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hsT1_ra]
    have hsT2_a0 : sT2.reg 10#5 = 0#64 := by rw [hsT2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
    have hsT2_mem : sT2.mem = store64Mem s0.mem (s0.reg 12#5) resV := by rw [hsT2_def]; exact hsT1_mem
    have haT2' : StateAgrees canRead mT2 sT2 := hsT2_val ▸ haT2
    -- c2.7: c.jr ra at 18
    have hcw7 : (codeFn 19).append (codeFn 18) = 0x8082#16 := by
      dsimp only [codeFn]
      rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_19,
          _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_18]; rfl
    obtain ⟨mT3, hmT3, hbT3, haT3⟩ := step_rvc_jr mT2 sT2 hbT2 haT2' c2Base 20 20 codeFn 18 (by decide) (by decide) (by decide)
      hWin2 hAlign2 hSpan2 (fun i hi => by rw [hsT2_mem, ← hsT1_mem]; exact hCodeT1 i hi) hsT2_pc hcw7 (fun h => by omega) (hsT2_ra ▸ hRa2)
    obtain ⟨sT3, hsT3_val⟩ : ∃ sT3, sT3 = cpuStep sT2 c2Inst7 := ⟨_, rfl⟩
    have hsT3_def : sT3 = { sT2 with pc := sT2.reg 1#5 } := hsT3_val
    have hsT3_pc : sT3.pc = s0.reg 1#5 := by rw [hsT3_def]; exact hsT2_ra
    have hsT3_sp : sT3.reg 2#5 = s0.reg 2#5 := by rw [hsT3_def, cpu_with_pc_reg, hsT2_sp]
    have hsT3_a0 : sT3.reg 10#5 = 0#64 := by rw [hsT3_def, cpu_with_pc_reg, hsT2_a0]
    have hsT3_mem : sT3.mem = store64Mem s0.mem (s0.reg 12#5) resV := by rw [hsT3_def]; exact hsT2_mem
    have haT3' : StateAgrees canRead mT3 sT3 := hsT3_val ▸ haT3
    let evT0 := mkEvent sT c2Inst5
    let evT1 := mkEvent sT1 c2Inst6
    let evT2 := mkEvent sT2 c2Inst7
    let evsT := [evT0, evT1, evT2]
    have hda5 : dataAccessesAt sT c2Inst5 = [⟨true, s0.reg 12#5, 8⟩] := by
      simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
        show _root_.Lantern.RISCV64.lantern_saturating_sub.cregReg ⟨4#3⟩ = 12#5 from rfl, hOutT]
    have hda6 : dataAccessesAt sT1 c2Inst6 = [] := rfl
    have hda7 : dataAccessesAt sT2 c2Inst7 = [] := rfl
    refine ⟨mT3, sT3, evsT, ?_, ?_, hbT3, haT3', hsT3_pc, hsT3_sp, hsT3_a0, hsT3_mem, rfl, ?_, ?_, ?_, ?_⟩
    · intro d mPost sPost evsPost hPost
      exact
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hmT1 hsT1_val haT1' (
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hmT2 hsT2_val haT2' (
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.ret (by decide) hmT3 hsT3_val haT3' hPost))
    · intro d mPost sPost evsPost hPost
      exact
        SailDWalk.step (by decide) (by decide) hmT1 hsT1_val haT1' (
        SailDWalk.step (by decide) (by decide) hmT2 hsT2_val haT2' (
        SailDWalk.ret (by decide) hmT3 hsT3_val haT3' hPost))
    · intro ev hev
      simp only [evsT, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · exact hSpT
      · exact hsT1_sp
      · exact hsT2_sp
    · dsimp only [evsT, evT0, evT1, evT2, mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.targetAt,
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.targetAt,
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt]; rfl
    · simp [evsT, evT0, evT1, evT2, mkEvent, hda5, hda6, hda7]
    · simp [evsT, evT0, evT1, evT2, mkEvent, hda5, hda6, hda7]
  -- Split on bVal < aVal
  by_cases hlt : bVal < aVal
  · have hlt3 : s3.reg 14#5 < s3.reg 13#5 := by rw [hs3_a3, hs3_a4]; exact hlt
    have hs4_pc : s4.pc = c2Base + 10#64 := by
      rw [hs4_def]; simp [hlt3, cpuAdvance, hs3_pc, BitVec.add_assoc]
    -- c2.4: sub a5, a3, a4 at 10
    have hcw4 : (((codeFn 13).append (codeFn 12)).append (codeFn 11)).append (codeFn 10) = 0x40e687b3#32 := by
      dsimp only [codeFn]
      rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_13,
          _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_12,
          _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_11,
          _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_10]; rfl
    have hnr4 : isRVC ((codeFn 11).append (codeFn 10)) = false := by
      dsimp only [codeFn]
      rw [_root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_11,
          _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte_val_10]; rfl
    have hexec4 : (executeSupported c2Inst4).run (setNextPC m4 (cpuAdvance s4 4).pc) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m4 (cpuAdvance s4 4).pc) 15#5 (s4.reg 13#5 - s4.reg 14#5)) := by
      simpa [c2Inst4, _root_.Lantern.RISCV64.lantern_saturating_sub.i4] using
        exec_RTYPE (setNextPC m4 (cpuAdvance s4 4).pc) s4 (ha4'.regs.next _) 14#5 13#5 15#5 .SUB
    have hSeq4 : cpuPut (cpuAdvance s4 4) 15#5 (s4.reg 13#5 - s4.reg 14#5) = cpuStep s4 c2Inst4 := by
      change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s4 c2Inst4
      simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, c2Inst4,
        _root_.Lantern.RISCV64.lantern_saturating_sub.i4]
    obtain ⟨m5, hm5, hb5, ha5⟩ := step_base_gpr m4 s4 hb4 ha4' c2Base 20 20 codeFn 10 (by decide) (by decide) (by decide)
      hWin2 hAlign2 hSpan2 (hs4_mem ▸ hCode2) hs4_pc 0x40e687b3#32 hcw4 hnr4 c2Inst4 15#5 (s4.reg 13#5 - s4.reg 14#5)
      (dec_c2_4 m4 hb4) hexec4 hSeq4
    obtain ⟨s5, hs5_val⟩ : ∃ s5, s5 = cpuStep s4 c2Inst4 := ⟨_, rfl⟩
    have hs5_def : s5 = cpuPut (cpuAdvance s4 4) 15#5 (s4.reg 13#5 - s4.reg 14#5) := hs5_val.trans hSeq4.symm
    have hs5_pc : s5.pc = c2Base + 14#64 := by
      rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
    have hs5_ra : s5.reg 1#5 = s0.reg 1#5 := by rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_ra]
    have hs5_sp : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_sp]
    have hs5_a2 : s5.reg 12#5 = s0.reg 12#5 := by rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_a2]
    have hs5_a5 : s5.reg 15#5 = aVal - bVal := by rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs4_a3, hs4_a4]
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_def]; exact hs4_mem
    have ha5' : StateAgrees canRead m5 s5 := hs5_val ▸ ha5
    obtain ⟨fc2Sail, fc2Cpu, evsT, hPrevT, hFinT, hbT, haT, hPcT, hSpT, hA0T, hMemT, hLenT, hSpEvT, hTgtEvT, hRdT, hWrT⟩ :=
      c2_tail m5 s5 (aVal - bVal) hb5 ha5' hs5_pc hs5_ra hs5_sp hs5_a2 hs5_a5 hs5_mem
    let evsC2 := [mkEvent s0 c2Inst0, mkEvent s1 c2Inst1, mkEvent s2 c2Inst2, mkEvent s3 c2Inst3, mkEvent s4 c2Inst4] ++ evsT
    have hda0 : dataAccessesAt s0 c2Inst0 = [⟨false, s0.reg 10#5, 8⟩] := by
      simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
        show _root_.Lantern.RISCV64.lantern_saturating_sub.cregReg ⟨2#3⟩ = 10#5 from rfl]
    have hda1 : dataAccessesAt s1 c2Inst1 = [⟨false, s0.reg 11#5, 8⟩] := by
      simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
        show _root_.Lantern.RISCV64.lantern_saturating_sub.cregReg ⟨3#3⟩ = 11#5 from rfl, hs1_a1]
    have hda2 : dataAccessesAt s2 c2Inst2 = [] := rfl
    have hda3 : dataAccessesAt s3 c2Inst3 = [] := rfl
    have hda4 : dataAccessesAt s4 c2Inst4 = [] := rfl
    refine ⟨fc2Sail, fc2Cpu, evsC2, ?_, ?_, hbT, haT, hPcT, hSpT, hA0T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d mPost sPost evsPost hPost
      have hMid := hPrevT d mPost sPost evsPost hPost
      have hWalk :=
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm1 hs1_val ha1' (
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm2 hs2_val ha2' (
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm3 hs3_val ha3' (
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm4 hs4_val ha4' (
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm5 hs5_val ha5' hMid))))
      simp only [evsC2, List.cons_append, List.nil_append]
      exact hWalk
    · intro d mPost sPost evsPost hPost
      have hMid := hFinT d mPost sPost evsPost hPost
      have hWalk :=
        SailDWalk.step (by decide) (by decide) hm1 hs1_val ha1' (
        SailDWalk.step (by decide) (by decide) hm2 hs2_val ha2' (
        SailDWalk.step (by decide) (by decide) hm3 hs3_val ha3' (
        SailDWalk.step (by decide) (by decide) hm4 hs4_val ha4' (
        SailDWalk.step (by decide) (by decide) hm5 hs5_val ha5' hMid))))
      simp only [evsC2, List.cons_append, List.nil_append]
      exact hWalk
    · simpa [resVal, hlt] using hMemT
    · simp [evsC2, hLenT, hlt]
    · intro ev hev
      simp only [evsC2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | ht
      · rfl
      · exact hs1_sp
      · exact hs2_sp
      · exact hs3_sp
      · exact hs4_sp
      · exact hSpEvT ev ht
    · dsimp only [evsC2]
      rw [List.filterMap_append, hTgtEvT]
      dsimp only [mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.targetAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.targetAt,
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt]; rfl
    · simp only [evsC2, List.flatMap_append, List.filter_append, hRdT, List.append_nil]
      simp [mkEvent, hda0, hda1, hda2, hda3, hda4]
    · simp only [evsC2, List.flatMap_append, List.filter_append, hWrT]
      simp [mkEvent, hda0, hda1, hda2, hda3, hda4]
  · have hlt3 : ¬(s3.reg 14#5 < s3.reg 13#5) := by rw [hs3_a3, hs3_a4]; exact hlt
    have hs4_pc : s4.pc = c2Base + 14#64 := by
      rw [hs4_def]; simp [hlt3, hs3_pc, BitVec.add_assoc]
    obtain ⟨fc2Sail, fc2Cpu, evsT, hPrevT, hFinT, hbT, haT, hPcT, hSpT, hA0T, hMemT, hLenT, hSpEvT, hTgtEvT, hRdT, hWrT⟩ :=
      c2_tail m4 s4 0#64 hb4 ha4' hs4_pc hs4_ra hs4_sp hs4_a2 hs4_a5 hs4_mem
    let evsC2 := [mkEvent s0 c2Inst0, mkEvent s1 c2Inst1, mkEvent s2 c2Inst2, mkEvent s3 c2Inst3] ++ evsT
    have hda0 : dataAccessesAt s0 c2Inst0 = [⟨false, s0.reg 10#5, 8⟩] := by
      simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
        show _root_.Lantern.RISCV64.lantern_saturating_sub.cregReg ⟨2#3⟩ = 10#5 from rfl]
    have hda1 : dataAccessesAt s1 c2Inst1 = [⟨false, s0.reg 11#5, 8⟩] := by
      simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
        show _root_.Lantern.RISCV64.lantern_saturating_sub.cregReg ⟨3#3⟩ = 11#5 from rfl, hs1_a1]
    have hda2 : dataAccessesAt s2 c2Inst2 = [] := rfl
    have hda3 : dataAccessesAt s3 c2Inst3 = [] := rfl
    refine ⟨fc2Sail, fc2Cpu, evsC2, ?_, ?_, hbT, haT, hPcT, hSpT, hA0T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d mPost sPost evsPost hPost
      have hMid := hPrevT d mPost sPost evsPost hPost
      have hWalk :=
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm1 hs1_val ha1' (
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm2 hs2_val ha2' (
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm3 hs3_val ha3' (
        _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm4 hs4_val ha4' hMid)))
      simp only [evsC2, List.cons_append, List.nil_append]
      exact hWalk
    · intro d mPost sPost evsPost hPost
      have hMid := hFinT d mPost sPost evsPost hPost
      have hWalk :=
        SailDWalk.step (by decide) (by decide) hm1 hs1_val ha1' (
        SailDWalk.step (by decide) (by decide) hm2 hs2_val ha2' (
        SailDWalk.step (by decide) (by decide) hm3 hs3_val ha3' (
        SailDWalk.step (by decide) (by decide) hm4 hs4_val ha4' hMid)))
      simp only [evsC2, List.cons_append, List.nil_append]
      exact hWalk
    · simpa [resVal, hlt] using hMemT
    · simp [evsC2, hLenT, hlt]
    · intro ev hev
      simp only [evsC2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | ht
      · rfl
      · exact hs1_sp
      · exact hs2_sp
      · exact hs3_sp
      · exact hSpEvT ev ht
    · dsimp only [evsC2]
      rw [List.filterMap_append, hTgtEvT]
      dsimp only [mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.targetAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.targetAt,
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt]; rfl
    · simp only [evsC2, List.flatMap_append, List.filter_append, hRdT, List.append_nil]
      simp [mkEvent, hda0, hda1, hda2, hda3]
    · simp only [evsC2, List.flatMap_append, List.filter_append, hWrT]
      simp [mkEvent, hda0, hda1, hda2, hda3]

private theorem disj_code_of_within (cBase : Addr) (cLen : Nat) (hWinC : RAMWindow cBase cLen)
    (wBase : Addr) (wLen : Nat) (hWinW : RAMWindow wBase wLen)
    (hDisj : ∀ q, Within wBase.toNat wLen q → ¬Within cBase.toNat cLen q) :
    ∀ k < cLen, ∀ j < wLen, cBase + BitVec.ofNat 64 k ≠ wBase + BitVec.ofNat 64 j := by
  intro k hk j hj heq
  have hc : Within cBase.toNat cLen (cBase + BitVec.ofNat 64 k) := by
    unfold Within; have := hWinC.noWrap
    rw [addr_add_toNat (by omega)]; omega
  have hw : Within wBase.toNat wLen (wBase + BitVec.ofNat 64 j) := by
    unfold Within; have := hWinW.noWrap
    rw [addr_add_toNat (by omega)]; omega
  exact hDisj _ hw (heq ▸ hc)

private theorem disj_win8_of_apart (a b : Addr) (_hWinA : RAMWindow a 8) (hWinB : RAMWindow b 8)
    (hDisj : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    ∀ j < 8, ¬Within a.toNat 8 (b + BitVec.ofNat 64 j) := by
  intro j hj hw
  unfold Within at hw
  have := hWinB.noWrap
  rw [addr_add_toNat (by omega)] at hw
  omega

private theorem c0_run {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (p : Preset)
    (c0Base c1Base c2Base c3Base : Addr)
    (hi1 hi2 hi3 : BitVec 20) (lo1 lo2 lo3 : BitVec 12)
    (hB0 : ScalarBoard m0) (hA0 : StateAgrees canRead m0 s0)
    (hWin0 : RAMWindow c0Base 40) (hAlign0 : c0Base.toNat % 4 = 0)
    (hCR0 : ∀ j < 40, canRead (c0Base + BitVec.ofNat 64 j) 1 = true)
    (hCode0 : ∀ i < 40, s0.mem (c0Base + BitVec.ofNat 64 i) =
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte hi1 lo1 hi2 lo2 i)
    (hReach1 : c0Base + 8#64 + hi1.signExtend 64 <<< 12 + lo1.signExtend 64 = c1Base)
    (hReach2 : c0Base + 26#64 + hi2.signExtend 64 <<< 12 + lo2.signExtend 64 = c2Base)
    (hReach3 : c1Base + 8#64 + hi3.signExtend 64 <<< 12 + lo3.signExtend 64 = c3Base)
    (hWin1 : RAMWindow c1Base 24) (hAlign1 : c1Base.toNat % 4 = 0)
    (hCR1 : ∀ j < 24, canRead (c1Base + BitVec.ofNat 64 j) 1 = true)
    (hCode1 : ∀ i < 22, s0.mem (c1Base + BitVec.ofNat 64 i) =
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i)
    (hWin3 : RAMWindow c3Base 12) (hAlign3 : c3Base.toNat % 4 = 0)
    (hCR3 : ∀ j < 12, canRead (c3Base + BitVec.ofNat 64 j) 1 = true)
    (hCode3 : ∀ i < 10, s0.mem (c3Base + BitVec.ofNat 64 i) = (CompBytes p)[i]!.toBitVec)
    (hWin2 : RAMWindow c2Base 20) (hAlign2 : c2Base.toNat % 4 = 0)
    (hCR2 : ∀ j < 20, canRead (c2Base + BitVec.ofNat 64 j) 1 = true)
    (hCode2 : ∀ i < 20, s0.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i)
    (hPc0 : s0.pc = c0Base) (hRa2 : (s0.reg 1#5).toNat % 2 = 0)
    (hSp : 0x80000000 + 64 ≤ (s0.reg 2#5).toNat ∧ (s0.reg 2#5).toNat ≤ 0x100000000)
    (hSp16 : (s0.reg 2#5).toNat % 16 = 0)
    (hSpCR : ∀ q, (s0.reg 2#5).toNat - 64 ≤ q → q < (s0.reg 2#5).toNat → canRead (addr q) 1 = true)
    (hSlotWin : RAMWindow (s0.reg 10#5 + 48#64) 8)
    (hSlotAlign : (s0.reg 10#5 + 48#64).toNat % 8 = 0)
    (hSlotCR : canReadSpan canRead (s0.reg 10#5 + 48#64) 8 = true)
    (hSlotDisjStk : ∀ q, Within ((s0.reg 2#5).toNat - 64) 64 q → ¬Within (s0.reg 10#5 + 48#64).toNat 8 q)
    (hOutWin : RAMWindow (s0.reg 11#5) 8) (hOutAlign : (s0.reg 11#5).toNat % 8 = 0)
    (hOutDisjStk : ∀ q, Within ((s0.reg 2#5).toNat - 64) 64 q → ¬Within (s0.reg 11#5).toNat 8 q)
    (hDisjStk : ∀ q, Within ((s0.reg 2#5).toNat - 64) 64 q →
      ¬Within c0Base.toNat 40 q ∧ ¬Within c1Base.toNat 24 q ∧
      ¬Within c2Base.toNat 20 q ∧ ¬Within c3Base.toNat 10 q)
    (hDisjOut : ∀ q, Within (s0.reg 11#5).toNat 8 q →
      ¬Within c0Base.toNat 40 q ∧ ¬Within c1Base.toNat 24 q ∧
      ¬Within c2Base.toNat 20 q ∧ ¬Within c3Base.toNat 10 q) :
    let slotVal := read64Mem s0.mem (s0.reg 10#5 + 48#64)
    let sh : Nat := if p = .mainnet then 5 else 3
    let epochVal := slotVal >>> sh
    ∃ fc0Sail fc0Cpu evsC0,
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead 0 m0 s0 fc0Sail fc0Cpu evsC0 ∧
      (∀ d mPost sPost evsPost,
        SailDWalk canRead d fc0Sail fc0Cpu mPost sPost evsPost →
        SailDWalk canRead (d + 1) m0 s0 mPost sPost (evsC0 ++ evsPost)) ∧
      ScalarBoard fc0Sail ∧
      StateAgrees canRead fc0Sail fc0Cpu ∧
      fc0Cpu.pc = s0.reg 1#5 ∧
      fc0Cpu.reg 2#5 = s0.reg 2#5 ∧
      fc0Cpu.reg 10#5 = 0#64 ∧
      evsC0.length = (if 1#64 < epochVal then 37 else 36) ∧
      (∀ ev ∈ evsC0, ev.sp = s0.reg 2#5 ∨ ev.sp = s0.reg 2#5 - 48#64 ∨ ev.sp = s0.reg 2#5 - 64#64) ∧
      evsC0.filterMap Event.target = [c1Base, c3Base, c2Base] ∧
      ((evsC0.flatMap Event.accesses).filter fun da => !da.write) =
        [⟨false, s0.reg 10#5 + 48#64, 8⟩, ⟨false, s0.reg 2#5 - 64#64, 8⟩,
         ⟨false, s0.reg 2#5 - 48#64, 8⟩, ⟨false, s0.reg 2#5 - 40#64, 8⟩,
         ⟨false, s0.reg 2#5 - 32#64, 8⟩, ⟨false, s0.reg 2#5 - 16#64, 8⟩] ∧
      ((evsC0.flatMap Event.accesses).filter fun da => da.write) =
        [⟨true, s0.reg 2#5 - 16#64, 8⟩, ⟨true, s0.reg 2#5 - 48#64, 8⟩,
         ⟨true, s0.reg 2#5 - 64#64, 8⟩, ⟨true, s0.reg 2#5 - 40#64, 8⟩,
         ⟨true, s0.reg 2#5 - 32#64, 8⟩, ⟨true, s0.reg 11#5, 8⟩] := by
  intro slotVal sh epochVal
  let codeFn : Nat → BitVec 8 := _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte hi1 lo1 hi2 lo2
  have hSpan0 : ∀ d' off', off' + d' ≤ 40 → canReadSpan canRead (c0Base + BitVec.ofNat 64 off') d' = true :=
    fun d' off' hd => by
      apply canReadSpan_of; intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hCR0 (off' + j) (by omega)
  let tmp1Addr := s0.reg 2#5 - 40#64
  let tmp2Addr := s0.reg 2#5 - 32#64
  have hWin16 : RAMWindow (s0.reg 2#5 - 16#64) 8 := stkWin8 hSp (by decide) (by decide)
  have hWin32 : RAMWindow tmp2Addr 8 := stkWin8 hSp (by decide) (by decide)
  have hWin40 : RAMWindow tmp1Addr 8 := stkWin8 hSp (by decide) (by decide)
  have hWin48 : RAMWindow (s0.reg 2#5 - 48#64) 8 := stkWin8 hSp (by decide) (by decide)
  have hWin64 : RAMWindow (s0.reg 2#5 - 64#64) 8 := stkWin8 hSp (by decide) (by decide)
  have hAlign16 : (s0.reg 2#5 - 16#64).toNat % 8 = 0 := stkAlign8 hSp16 (by decide) (by omega)
  have hAlign32 : tmp2Addr.toNat % 8 = 0 := stkAlign8 hSp16 (by decide) (by omega)
  have hAlign40 : tmp1Addr.toNat % 8 = 0 := stkAlign8 hSp16 (by decide) (by omega)
  have hAlign48 : (s0.reg 2#5 - 48#64).toNat % 8 = 0 := stkAlign8 hSp16 (by decide) (by omega)
  have hCR16 : canReadSpan canRead (s0.reg 2#5 - 16#64) 8 = true := stkCanRead8 hSp hSpCR (by decide) (by decide)
  have hCR40 : canReadSpan canRead tmp1Addr 8 = true := stkCanRead8 hSp hSpCR (by decide) (by decide)
  have hCR32 : canReadSpan canRead tmp2Addr 8 = true := stkCanRead8 hSp hSpCR (by decide) (by decide)
  have hCR48 : canReadSpan canRead (s0.reg 2#5 - 48#64) 8 = true := stkCanRead8 hSp hSpCR (by decide) (by decide)
  have hStkWithin : ∀ k, 8 ≤ k → k ≤ 64 → ∀ q, Within (s0.reg 2#5 - BitVec.ofNat 64 k).toNat 8 q →
      Within ((s0.reg 2#5).toNat - 64) 64 q := fun k hk1 hk2 q hq => by
    unfold Within at hq ⊢; rw [sp_sub_toNat (by omega) hk2] at hq; omega
  have hDisj0_stk : ∀ k, 8 ≤ k → k ≤ 64 → ∀ i < 40, ∀ j < 8,
      c0Base + BitVec.ofNat 64 i ≠ (s0.reg 2#5 - BitVec.ofNat 64 k) + BitVec.ofNat 64 j :=
    fun k hk1 hk2 => disj_code_of_within c0Base 40 hWin0 _ 8 (stkWin8 hSp hk1 hk2)
      (fun q hq => (hDisjStk q (hStkWithin k hk1 hk2 q hq)).1)
  have hDisj1_stk : ∀ k, 8 ≤ k → k ≤ 64 → ∀ i < 22, ∀ j < 8,
      c1Base + BitVec.ofNat 64 i ≠ (s0.reg 2#5 - BitVec.ofNat 64 k) + BitVec.ofNat 64 j :=
    fun k hk1 hk2 i hi => disj_code_of_within c1Base 24 hWin1 _ 8 (stkWin8 hSp hk1 hk2)
      (fun q hq => (hDisjStk q (hStkWithin k hk1 hk2 q hq)).2.1) i (by omega)
  have hDisj2_stk : ∀ k, 8 ≤ k → k ≤ 64 → ∀ i < 20, ∀ j < 8,
      c2Base + BitVec.ofNat 64 i ≠ (s0.reg 2#5 - BitVec.ofNat 64 k) + BitVec.ofNat 64 j :=
    fun k hk1 hk2 => disj_code_of_within c2Base 20 hWin2 _ 8 (stkWin8 hSp hk1 hk2)
      (fun q hq => (hDisjStk q (hStkWithin k hk1 hk2 q hq)).2.2.1)
  have hWin3_10 : RAMWindow c3Base 10 := ⟨hWin3.1, by have := hWin3.2; omega⟩
  have hDisj3_stk : ∀ k, 8 ≤ k → k ≤ 64 → ∀ i < 10, ∀ j < 8,
      c3Base + BitVec.ofNat 64 i ≠ (s0.reg 2#5 - BitVec.ofNat 64 k) + BitVec.ofNat 64 j :=
    fun k hk1 hk2 => disj_code_of_within c3Base 10 hWin3_10 _ 8 (stkWin8 hSp hk1 hk2)
      (fun q hq => (hDisjStk q (hStkWithin k hk1 hk2 q hq)).2.2.2)
  have hDisj0_out : ∀ i < 40, ∀ j < 8, c0Base + BitVec.ofNat 64 i ≠ s0.reg 11#5 + BitVec.ofNat 64 j :=
    disj_code_of_within c0Base 40 hWin0 _ 8 hOutWin (fun q hq => (hDisjOut q hq).1)
  have hDisj2_out : ∀ i < 20, ∀ j < 8, c2Base + BitVec.ofNat 64 i ≠ s0.reg 11#5 + BitVec.ofNat 64 j :=
    disj_code_of_within c2Base 20 hWin2 _ 8 hOutWin (fun q hq => (hDisjOut q hq).2.2.1)
  have h48_neg : s0.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64 = s0.reg 2#5 - 48#64 := by
    rw [show (0xfd0#12 : BitVec 12).signExtend 64 = (-48#64 : BitVec 64) from by decide, ← BitVec.sub_eq_add_neg]
  have h48_add32 : (s0.reg 2#5 - 48#64) + 32#64 = s0.reg 2#5 - 16#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-48#64 : BitVec 64) + 32#64 = -16#64 from by decide, ← BitVec.sub_eq_add_neg]
  have h48_add16 : (s0.reg 2#5 - 48#64) + 16#64 = tmp2Addr := by
    dsimp only [tmp2Addr]
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-48#64 : BitVec 64) + 16#64 = -32#64 from by decide, ← BitVec.sub_eq_add_neg]
  have h48_add8 : (s0.reg 2#5 - 48#64) + 8#64 = tmp1Addr := by
    dsimp only [tmp1Addr]
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-48#64 : BitVec 64) + 8#64 = -40#64 from by decide, ← BitVec.sub_eq_add_neg]
  have h48_add48 : (s0.reg 2#5 - 48#64) + 48#64 = s0.reg 2#5 := addr_sub_sub_cancel _ 48
  -- Step p0: +0x00 c.addi16sp sp, -48
  have hcw0 : (codeFn 1).append (codeFn 0) = 0x7179#16 := by
    simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte]; decide
  let exp0 : instruction := .Make_instruction_I (.ITYPE (0xfd0#12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp0 : (executeSupported pInst0).run (setNextPC m0 (cpuAdvance s0 2).pc) =
      .ok (.ExecuteAs exp0) (setNextPC m0 (cpuAdvance s0 2).pc) := rfl
  have hexec0 : (executeSupported exp0).run (setNextPC m0 (cpuAdvance s0 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m0 (cpuAdvance s0 2).pc) 2#5 (s0.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64)) :=
    exec_ITYPE (setNextPC m0 (cpuAdvance s0 2).pc) s0 (hA0.regs.next _) 0xfd0#12 2#5 2#5 .ADDI
  have hSeq0 : cpuPut (cpuAdvance s0 2) 2#5 (s0.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64) = cpuStep s0 pInst0 := rfl
  obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_gpr m0 s0 hB0 hA0 c0Base 40 40 codeFn 0 (by decide) (by decide) (by decide)
    hWin0 hAlign0 hSpan0 hCode0 (by rw [hPc0, BitVec.add_zero]) 0x7179#16 hcw0 (by decide)
    pInst0 exp0 2#5 _ (fun _ => by decide) (dec_rvc_addi16sp_61 m0 hB0) hexp0 hexec0 hSeq0
  obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep s0 pInst0 := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance s0 2) 2#5 (s0.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64) :=
    hs1_val.trans hSeq0.symm
  have hs1_pc : s1.pc = c0Base + 2#64 := by rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPc0]
  have hs1_sp : s1.reg 2#5 = s0.reg 2#5 - 48#64 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]; exact h48_neg
  have hs1_ra : s1.reg 1#5 = s0.reg 1#5 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_a0 : s1.reg 10#5 = s0.reg 10#5 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_a1 : s1.reg 11#5 = s0.reg 11#5 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def]; rfl
  have ha1' : StateAgrees canRead m1 s1 := hs1_val ▸ ha1
  -- Step p1: +0x02 c.sdsp ra, 32(sp) -> writes sp0 - 16
  have hcw1 : (codeFn 3).append (codeFn 2) = 0xf006#16 := by
    simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte]; decide
  have hexp1 : (executeSupported pInst1).run (setNextPC m1 (cpuAdvance s1 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (32#12, .Regidx 1#5, .Regidx 2#5, 8))))
        (setNextPC m1 (cpuAdvance s1 2).pc) := rfl
  have hsp1_32 : s1.reg 2#5 + (32#12 : BitVec 12).signExtend 64 = s0.reg 2#5 - 16#64 := by
    rw [hs1_sp, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, h48_add32]
  have hSeq1 : { cpuAdvance s1 2 with
      mem := store64Mem s1.mem (s1.reg 2#5 + (32#12 : BitVec 12).signExtend 64) (s1.reg 1#5) } =
      cpuStep s1 pInst1 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s1 pInst1
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, pInst1]
    rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl]; rfl
  obtain ⟨m2, hm2, hb2, ha2⟩ := step_rvc_store8 m1 s1 hb1 ha1' c0Base 40 40 codeFn 2 (by decide) (by decide) (by decide)
    hWin0 hAlign0 hSpan0 (hs1_mem ▸ hCode0) hs1_pc 0xf006#16 hcw1 (by decide) pInst1 1#5 2#5 32#12
    (fun h => by omega) (dec_rvc_sdsp_ra32 m1 hb1) hexp1 (by rwa [hsp1_32]) (by rwa [hsp1_32]) hSeq1
  obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 pInst1 := ⟨_, rfl⟩
  have hs2_def : s2 = { cpuAdvance s1 2 with
      mem := store64Mem s1.mem (s1.reg 2#5 + (32#12 : BitVec 12).signExtend 64) (s1.reg 1#5) } :=
    hs2_val.trans hSeq1.symm
  have hs2_pc : s2.pc = c0Base + 4#64 := by rw [hs2_def]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_sp : s2.reg 2#5 = s0.reg 2#5 - 48#64 := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg, hs1_sp]
  have hs2_a0 : s2.reg 10#5 = s0.reg 10#5 := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg, hs1_a0]
  have hs2_a1 : s2.reg 11#5 = s0.reg 11#5 := by rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg, hs1_a1]
  have hs2_mem : s2.mem = store64Mem s0.mem (s0.reg 2#5 - 16#64) (s0.reg 1#5) := by
    rw [hs2_def, hs1_mem, hsp1_32, hs1_ra]
  have ha2' : StateAgrees canRead m2 s2 := hs2_val ▸ ha2
  have hCode2_0 : ∀ i < 40, s2.mem (c0Base + BitVec.ofNat 64 i) = codeFn i :=
    hs2_mem ▸ code_after_store64 s0.mem c0Base _ _ 40 codeFn hWin16 hCode0 (hDisj0_stk 16 (by decide) (by decide))
  have hCode2_1 : ∀ i < 22, s2.mem (c1Base + BitVec.ofNat 64 i) =
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i :=
    hs2_mem ▸ code_after_store64 s0.mem c1Base _ _ 22 _ hWin16 hCode1 (hDisj1_stk 16 (by decide) (by decide))
  have hCode2_3 : ∀ i < 10, s2.mem (c3Base + BitVec.ofNat 64 i) = (CompBytes p)[i]!.toBitVec :=
    hs2_mem ▸ code_after_store64 s0.mem c3Base _ _ 10 _ hWin16 hCode3 (hDisj3_stk 16 (by decide) (by decide))
  have hCode2_2 : ∀ i < 20, s2.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i :=
    hs2_mem ▸ code_after_store64 s0.mem c2Base _ _ 20 _ hWin16 hCode2 (hDisj2_stk 16 (by decide) (by decide))
  -- Step p2: +0x04 c.sdsp a1, 0(sp) -> writes sp0 - 48
  have hcw2 : (codeFn 5).append (codeFn 4) = 0xe02e#16 := by
    simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte]; decide
  have hexp2 : (executeSupported pInst2).run (setNextPC m2 (cpuAdvance s2 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 11#5, .Regidx 2#5, 8))))
        (setNextPC m2 (cpuAdvance s2 2).pc) := rfl
  have hsp2_0 : s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s0.reg 2#5 - 48#64 := by
    rw [hs2_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hSeq2 : { cpuAdvance s2 2 with
      mem := store64Mem s2.mem (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64) (s2.reg 11#5) } =
      cpuStep s2 pInst2 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s2 pInst2
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, pInst2]
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; rfl
  obtain ⟨m3, hm3, hb3, ha3⟩ := step_rvc_store8 m2 s2 hb2 ha2' c0Base 40 40 codeFn 4 (by decide) (by decide) (by decide)
    hWin0 hAlign0 hSpan0 hCode2_0 hs2_pc 0xe02e#16 hcw2 (by decide) pInst2 11#5 2#5 0#12
    (fun _ => by decide) (dec_rvc_sdsp_a1_0 m2 hb2) hexp2 (by rwa [hsp2_0]) (by rwa [hsp2_0]) hSeq2
  obtain ⟨s3, hs3_val⟩ : ∃ s3, s3 = cpuStep s2 pInst2 := ⟨_, rfl⟩
  have hs3_def : s3 = { cpuAdvance s2 2 with
      mem := store64Mem s2.mem (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64) (s2.reg 11#5) } :=
    hs3_val.trans hSeq2.symm
  have hs3_pc : s3.pc = c0Base + 6#64 := by rw [hs3_def]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_sp : s3.reg 2#5 = s0.reg 2#5 - 48#64 := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg, hs2_sp]
  have hs3_a0 : s3.reg 10#5 = s0.reg 10#5 := by rw [hs3_def, cpu_with_mem_reg, cpuAdvance_reg, hs2_a0]
  have hs3_mem : s3.mem = store64Mem s2.mem (s0.reg 2#5 - 48#64) (s0.reg 11#5) := by
    rw [hs3_def, hsp2_0, hs2_a1]
  have ha3' : StateAgrees canRead m3 s3 := hs3_val ▸ ha3
  have hCode3_0 : ∀ i < 40, s3.mem (c0Base + BitVec.ofNat 64 i) = codeFn i :=
    hs3_mem ▸ code_after_store64 s2.mem c0Base _ _ 40 codeFn hWin48 hCode2_0 (hDisj0_stk 48 (by decide) (by decide))
  have hCode3_1 : ∀ i < 22, s3.mem (c1Base + BitVec.ofNat 64 i) =
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i :=
    hs3_mem ▸ code_after_store64 s2.mem c1Base _ _ 22 _ hWin48 hCode2_1 (hDisj1_stk 48 (by decide) (by decide))
  have hCode3_3 : ∀ i < 10, s3.mem (c3Base + BitVec.ofNat 64 i) = (CompBytes p)[i]!.toBitVec :=
    hs3_mem ▸ code_after_store64 s2.mem c3Base _ _ 10 _ hWin48 hCode2_3 (hDisj3_stk 48 (by decide) (by decide))
  have hCode3_2 : ∀ i < 20, s3.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i :=
    hs3_mem ▸ code_after_store64 s2.mem c2Base _ _ 20 _ hWin48 hCode2_2 (hDisj2_stk 48 (by decide) (by decide))
  -- Step p3: +0x06 c.addi4spn a1, sp, 8 -> a1 = tmp1Addr
  have hcw3 : (codeFn 7).append (codeFn 6) = 0x002c#16 := by
    simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte]; decide
  let exp3 : instruction := .Make_instruction_I (.ITYPE (8#12, .Regidx 2#5, .Regidx 11#5, .ADDI))
  have hexp3 : (executeSupported pInst3).run (setNextPC m3 (cpuAdvance s3 2).pc) =
      .ok (.ExecuteAs exp3) (setNextPC m3 (cpuAdvance s3 2).pc) := rfl
  have hexec3 : (executeSupported exp3).run (setNextPC m3 (cpuAdvance s3 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m3 (cpuAdvance s3 2).pc) 11#5 (s3.reg 2#5 + 8#64)) := by
    simpa [exp3] using exec_ITYPE (setNextPC m3 (cpuAdvance s3 2).pc) s3 (ha3'.regs.next _) 8#12 2#5 11#5 .ADDI
  have hSeq3 : cpuPut (cpuAdvance s3 2) 11#5 (s3.reg 2#5 + 8#64) = cpuStep s3 pInst3 := rfl
  obtain ⟨m4, hm4, hb4, ha4⟩ := step_rvc_gpr m3 s3 hb3 ha3' c0Base 40 40 codeFn 6 (by decide) (by decide) (by decide)
    hWin0 hAlign0 hSpan0 hCode3_0 hs3_pc 0x002c#16 hcw3 (by decide)
    pInst3 exp3 11#5 _ (fun h => by omega) (dec_rvc_addi4spn_a1_8 m3 hb3) hexp3 hexec3 hSeq3
  obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = cpuStep s3 pInst3 := ⟨_, rfl⟩
  have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 11#5 (s3.reg 2#5 + 8#64) := hs4_val.trans hSeq3.symm
  have hs4_pc : s4.pc = c0Base + 8#64 := by rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
  have hs4_sp : s4.reg 2#5 = s0.reg 2#5 - 48#64 := by rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs3_sp]
  have hs4_a0 : s4.reg 10#5 = s0.reg 10#5 := by rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs3_a0]
  have hs4_a1 : s4.reg 11#5 = tmp1Addr := by rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs3_sp, h48_add8]
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_def]; rfl
  have ha4' : StateAgrees canRead m4 s4 := hs4_val ▸ ha4
  -- Steps p4, p5: +0x08 auipc + jalr to c1Base
  obtain ⟨m5, m6, hm5, hb5, ha5, hm6, hb6, ha6, hs6_pc, hs6_ra, hs6_other, hs6_mem⟩ :=
    step_base_auipc_jalr m4 s4 hb4 ha4' c0Base 40 40 codeFn 8 (by decide) (by decide) (by decide)
      hWin0 hAlign0 hSpan0 (hs4_mem ▸ hCode3_0) hs4_pc hi1 lo1 c1Base
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.auipcWord, auipcWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.auipcWord, auipcWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.auipcWord, auipcWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.auipcWord, auipcWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.jalrWord, jalrWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.jalrWord, jalrWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.jalrWord, jalrWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.jalrWord, jalrWord])
      hReach1 hAlign1
  obtain ⟨s5, hs5_val⟩ : ∃ s5, s5 = cpuStep s4 (pInst4 hi1) := ⟨_, rfl⟩
  have ha5' : StateAgrees canRead m5 s5 := hs5_val ▸ ha5
  obtain ⟨s6, hs6_val⟩ : ∃ s6, s6 = cpuStep s5 (pInst5 lo1) := ⟨_, rfl⟩
  have hs6_pc' : s6.pc = c1Base := hs6_val ▸ hs5_val ▸ hs6_pc
  have hs6_ra' : s6.reg 1#5 = c0Base + 16#64 := hs6_val ▸ hs5_val ▸ hs6_ra
  have hs6_sp : s6.reg 2#5 = s0.reg 2#5 - 48#64 := (hs6_val ▸ hs5_val ▸ hs6_other 2#5 (by decide)).trans hs4_sp
  have hs6_a0 : s6.reg 10#5 = s0.reg 10#5 := (hs6_val ▸ hs5_val ▸ hs6_other 10#5 (by decide)).trans hs4_a0
  have hs6_a1 : s6.reg 11#5 = tmp1Addr := (hs6_val ▸ hs5_val ▸ hs6_other 11#5 (by decide)).trans hs4_a1
  have hs6_mem' : s6.mem = s3.mem := (hs6_val ▸ hs5_val ▸ hs6_mem).trans hs4_mem
  have ha6' : StateAgrees canRead m6 s6 := hs6_val ▸ hs5_val ▸ ha6
  have hs5_def' : s5 = cpuPut (cpuAdvance s4 4) 1#5 (s4.pc + (hi1 +++ 0#12).signExtend 64) := hs5_val
  have hs5_sp : s5.reg 2#5 = s0.reg 2#5 - 48#64 := by
    rw [hs5_def', cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_sp]
  have hs5_ra : s5.reg 1#5 = c0Base + 8#64 + hi1.signExtend 64 <<< 12 := by
    rw [hs5_def', cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs4_pc, signExtend_auipc_shift]
  -- Call c1_run at s6
  have hSp48_sub : (s0.reg 2#5 - 48#64).toNat = (s0.reg 2#5).toNat - 48 :=
    sp_sub_toNat (bound := 64) (by omega) (by decide)
  have hSp64_sub : (s0.reg 2#5 - 64#64).toNat = (s0.reg 2#5).toNat - 64 :=
    sp_sub_toNat (bound := 64) (by omega) (by decide)
  have hSp40_sub : tmp1Addr.toNat = (s0.reg 2#5).toNat - 40 :=
    sp_sub_toNat (bound := 64) (by omega) (by decide)
  have hSp32_sub : tmp2Addr.toNat = (s0.reg 2#5).toNat - 32 :=
    sp_sub_toNat (bound := 64) (by omega) (by decide)
  have hSp16_sub : (s0.reg 2#5 - 16#64).toNat = (s0.reg 2#5).toNat - 16 :=
    sp_sub_toNat (bound := 64) (by omega) (by decide)
  have hSpC1 : 0x80000000 + 16 ≤ (s6.reg 2#5).toNat ∧ (s6.reg 2#5).toNat ≤ 0x100000000 := by
    rw [hs6_sp, hSp48_sub]; omega
  have hSp16C1 : (s6.reg 2#5).toNat % 16 = 0 := by rw [hs6_sp, hSp48_sub]; omega
  have hSpCRC1 : ∀ q, (s6.reg 2#5).toNat - 16 ≤ q → q < (s6.reg 2#5).toNat → canRead (addr q) 1 = true := by
    intro q hq1 hq2; rw [hs6_sp, hSp48_sub] at hq1 hq2
    exact hSpCR q (by omega) (by omega)
  have hs6_sp16 : s6.reg 2#5 - 16#64 = s0.reg 2#5 - 64#64 := by
    rw [hs6_sp, BitVec.sub_sub]; rfl
  have hSlotDisjSpC1 : ∀ j < 8, ¬Within (s6.reg 2#5 - 16#64).toNat 8 ((s6.reg 10#5 + 48#64) + BitVec.ofNat 64 j) := by
    intro j hj hw
    rw [hs6_a0, hs6_sp16] at hw
    have hw0 : Within ((s0.reg 2#5).toNat - 64) 64 ((s0.reg 10#5 + 48#64) + BitVec.ofNat 64 j) := by
      unfold Within at hw ⊢; rw [hSp64_sub] at hw; omega
    have hjw : Within (s0.reg 10#5 + 48#64).toNat 8 ((s0.reg 10#5 + 48#64) + BitVec.ofNat 64 j) := by
      unfold Within; have := hSlotWin.noWrap; rw [addr_add_toNat (a := s0.reg 10#5 + 48#64) (k := j) (by omega)]; omega
    exact hSlotDisjStk _ hw0 hjw
  have hOutDisjSpC1 : ∀ j < 8, ¬Within (s6.reg 11#5).toNat 8 ((s6.reg 2#5 - 16#64) + BitVec.ofNat 64 j) := by
    rw [hs6_a1, hs6_sp16]
    apply disj_win8_of_apart tmp1Addr (s0.reg 2#5 - 64#64) hWin40 hWin64
    right; rw [hSp40_sub, hSp64_sub]; omega
  have hSlotMem6 : read64Mem s6.mem (s6.reg 10#5 + 48#64) = slotVal := by
    rw [hs6_a0, hs6_mem', hs3_mem]
    have hd48 : ∀ j < 8, ¬Within (s0.reg 2#5 - 48#64).toNat 8 ((s0.reg 10#5 + 48#64) + BitVec.ofNat 64 j) := by
      intro j hj hw; apply hSlotDisjStk _ (hStkWithin 48 (by decide) (by decide) _ hw)
      unfold Within; have := hSlotWin.noWrap; rw [addr_add_toNat (a := s0.reg 10#5 + 48#64) (k := j) (by omega)]; omega
    have hd16 : ∀ j < 8, ¬Within (s0.reg 2#5 - 16#64).toNat 8 ((s0.reg 10#5 + 48#64) + BitVec.ofNat 64 j) := by
      intro j hj hw; apply hSlotDisjStk _ (hStkWithin 16 (by decide) (by decide) _ hw)
      unfold Within; have := hSlotWin.noWrap; rw [addr_add_toNat (a := s0.reg 10#5 + 48#64) (k := j) (by omega)]; omega
    rw [read64Mem_outside _ _ _ hWin48.noWrap _ hd48, hs2_mem, read64Mem_outside _ _ _ hWin16.noWrap _ hd16]
  have hRa6_2 : (s6.reg 1#5).toNat % 2 = 0 := by rw [hs6_ra']; exact s_pc_mod2 hWin0 hAlign0 (by decide) (by decide)
  obtain ⟨fc1Sail, fc1Cpu, evsC1, hPrevC1, hFinC1, hfc1_b, hfc1_a, hfc1_pc, hfc1_sp, _, hfc1_mem, hLenC1, hSpC1_ev, hTgtC1, hRdC1, hWrC1⟩ :=
    c1_run m6 s6 p c1Base c3Base hi3 lo3 hb6 ha6' hWin1 hAlign1 hCR1 (hs6_mem' ▸ hCode3_1) hReach3
      hWin3 hAlign3 hCR3 (hs6_mem' ▸ hCode3_3) hs6_pc' hRa6_2 hSpC1 hSp16C1 hSpCRC1
      (hs6_a0 ▸ hSlotWin) (hs6_a0 ▸ hSlotAlign) (hs6_a0 ▸ hSlotCR) hSlotDisjSpC1
      (hs6_a1 ▸ hWin40) (hs6_a1 ▸ hAlign40) hOutDisjSpC1
      (hs6_sp16 ▸ hDisj1_stk 64 (by decide) (by decide))
      (hs6_sp16 ▸ hDisj3_stk 64 (by decide) (by decide))
      (hs6_a1 ▸ hDisj1_stk 40 (by decide) (by decide))
      (hs6_a1 ▸ hDisj3_stk 40 (by decide) (by decide))
  have hfc1_pc' : fc1Cpu.pc = c0Base + 16#64 := hfc1_pc.trans hs6_ra'
  have hfc1_sp' : fc1Cpu.reg 2#5 = s0.reg 2#5 - 48#64 := hfc1_sp.trans hs6_sp
  have hfc1_mem' : fc1Cpu.mem = store64Mem (store64Mem s3.mem (s0.reg 2#5 - 64#64) (c0Base + 16#64)) tmp1Addr epochVal := by
    rw [hfc1_mem, hSlotMem6, hs6_mem', hs6_sp16, hs6_ra', hs6_a1]
  have hCode7_0 : ∀ i < 40, fc1Cpu.mem (c0Base + BitVec.ofNat 64 i) = codeFn i := by
    have hA : ∀ i < 40, (store64Mem s3.mem (s0.reg 2#5 - 64#64) (c0Base + 16#64)) (c0Base + BitVec.ofNat 64 i) = codeFn i :=
      code_after_store64 s3.mem c0Base _ _ 40 codeFn hWin64 hCode3_0 (hDisj0_stk 64 (by decide) (by decide))
    exact hfc1_mem' ▸ code_after_store64 _ c0Base _ _ 40 codeFn hWin40 hA (hDisj0_stk 40 (by decide) (by decide))
  have hCode7_2 : ∀ i < 20, fc1Cpu.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i := by
    have hA : ∀ i < 20, (store64Mem s3.mem (s0.reg 2#5 - 64#64) (c0Base + 16#64)) (c2Base + BitVec.ofNat 64 i) =
        _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i :=
      code_after_store64 s3.mem c2Base _ _ 20 _ hWin64 hCode3_2 (hDisj2_stk 64 (by decide) (by decide))
    exact hfc1_mem' ▸ code_after_store64 _ c2Base _ _ 20 _ hWin40 hA (hDisj2_stk 40 (by decide) (by decide))
  -- Step p6: +0x10 c.li t0, 1
  have hcw6 : (codeFn 17).append (codeFn 16) = 0x4285#16 := by
    simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte]; decide
  let exp6 : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 0#5, .Regidx 5#5, .ADDI))
  have hexp6 : (executeSupported pInst6).run (setNextPC fc1Sail (cpuAdvance fc1Cpu 2).pc) =
      .ok (.ExecuteAs exp6) (setNextPC fc1Sail (cpuAdvance fc1Cpu 2).pc) := rfl
  have hexec6 : (executeSupported exp6).run (setNextPC fc1Sail (cpuAdvance fc1Cpu 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC fc1Sail (cpuAdvance fc1Cpu 2).pc) 5#5 1#64) := by
    have hz := Option.some.inj (hfc1_a.regs.gprs 0#5).symm
    simpa [exp6, hz] using exec_ITYPE (setNextPC fc1Sail (cpuAdvance fc1Cpu 2).pc) fc1Cpu (hfc1_a.regs.next _) 1#12 0#5 5#5 .ADDI
  have hSeq6 : cpuPut (cpuAdvance fc1Cpu 2) 5#5 1#64 = cpuStep fc1Cpu pInst6 := rfl
  obtain ⟨m7, hm7, hb7, ha7⟩ := step_rvc_gpr fc1Sail fc1Cpu hfc1_b hfc1_a c0Base 40 40 codeFn 16 (by decide) (by decide) (by decide)
    hWin0 hAlign0 hSpan0 hCode7_0 hfc1_pc' 0x4285#16 hcw6 (by decide)
    pInst6 exp6 5#5 1#64 (fun _ => by decide) (dec_rvc_li_t0_1 fc1Sail hfc1_b) hexp6 hexec6 hSeq6
  obtain ⟨s7, hs7_val⟩ : ∃ s7, s7 = cpuStep fc1Cpu pInst6 := ⟨_, rfl⟩
  have hs7_def : s7 = cpuPut (cpuAdvance fc1Cpu 2) 5#5 1#64 := hs7_val.trans hSeq6.symm
  have hs7_pc : s7.pc = c0Base + 18#64 := by rw [hs7_def, cpuPut_pc, cpuAdvance_pc, hfc1_pc', BitVec.add_assoc]; rfl
  have hs7_sp : s7.reg 2#5 = s0.reg 2#5 - 48#64 := by rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hfc1_sp']
  have hs7_t0 : s7.reg 5#5 = 1#64 := by rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
  have hs7_mem : s7.mem = fc1Cpu.mem := by rw [hs7_def]; rfl
  have ha7' : StateAgrees canRead m7 s7 := hs7_val ▸ ha7
  -- Step p7: +0x12 c.sdsp t0, 16(sp) -> writes tmp2Addr
  have hcw7 : (codeFn 19).append (codeFn 18) = 0xe816#16 := by
    simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte]; decide
  have hexp7 : (executeSupported pInst7).run (setNextPC m7 (cpuAdvance s7 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (16#12, .Regidx 5#5, .Regidx 2#5, 8))))
        (setNextPC m7 (cpuAdvance s7 2).pc) := rfl
  have hsp7_16 : s7.reg 2#5 + (16#12 : BitVec 12).signExtend 64 = tmp2Addr := by
    rw [hs7_sp, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, h48_add16]
  have hSeq7 : { cpuAdvance s7 2 with
      mem := store64Mem s7.mem (s7.reg 2#5 + (16#12 : BitVec 12).signExtend 64) (s7.reg 5#5) } =
      cpuStep s7 pInst7 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s7 pInst7
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, pInst7]
    rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl]; rfl
  obtain ⟨m8, hm8, hb8, ha8⟩ := step_rvc_store8 m7 s7 hb7 ha7' c0Base 40 40 codeFn 18 (by decide) (by decide) (by decide)
    hWin0 hAlign0 hSpan0 (hs7_mem ▸ hCode7_0) hs7_pc 0xe816#16 hcw7 (by decide) pInst7 5#5 2#5 16#12
    (fun h => by omega) (dec_rvc_sdsp_t0_16 m7 hb7) hexp7 (by rwa [hsp7_16]) (by rwa [hsp7_16]) hSeq7
  obtain ⟨s8, hs8_val⟩ : ∃ s8, s8 = cpuStep s7 pInst7 := ⟨_, rfl⟩
  have hs8_def : s8 = { cpuAdvance s7 2 with
      mem := store64Mem s7.mem (s7.reg 2#5 + (16#12 : BitVec 12).signExtend 64) (s7.reg 5#5) } :=
    hs8_val.trans hSeq7.symm
  have hs8_pc : s8.pc = c0Base + 20#64 := by rw [hs8_def]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc]; rfl
  have hs8_sp : s8.reg 2#5 = s0.reg 2#5 - 48#64 := by rw [hs8_def, cpu_with_mem_reg, cpuAdvance_reg, hs7_sp]
  have hs8_mem : s8.mem = store64Mem fc1Cpu.mem tmp2Addr 1#64 := by rw [hs8_def, hs7_mem, hsp7_16, hs7_t0]
  have ha8' : StateAgrees canRead m8 s8 := hs8_val ▸ ha8
  have hCode8_0 : ∀ i < 40, s8.mem (c0Base + BitVec.ofNat 64 i) = codeFn i :=
    hs8_mem ▸ code_after_store64 fc1Cpu.mem c0Base _ _ 40 codeFn hWin32 hCode7_0 (hDisj0_stk 32 (by decide) (by decide))
  have hCode8_2 : ∀ i < 20, s8.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i :=
    hs8_mem ▸ code_after_store64 fc1Cpu.mem c2Base _ _ 20 _ hWin32 hCode7_2 (hDisj2_stk 32 (by decide) (by decide))
  -- Step p8: +0x14 c.addi4spn a0, sp, 8 -> a0 = tmp1Addr
  have hcw8 : (codeFn 21).append (codeFn 20) = 0x0028#16 := by
    simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte]; decide
  let exp8 : instruction := .Make_instruction_I (.ITYPE (8#12, .Regidx 2#5, .Regidx 10#5, .ADDI))
  have hexp8 : (executeSupported pInst8).run (setNextPC m8 (cpuAdvance s8 2).pc) =
      .ok (.ExecuteAs exp8) (setNextPC m8 (cpuAdvance s8 2).pc) := rfl
  have hexec8 : (executeSupported exp8).run (setNextPC m8 (cpuAdvance s8 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m8 (cpuAdvance s8 2).pc) 10#5 (s8.reg 2#5 + 8#64)) := by
    simpa [exp8] using exec_ITYPE (setNextPC m8 (cpuAdvance s8 2).pc) s8 (ha8'.regs.next _) 8#12 2#5 10#5 .ADDI
  have hSeq8 : cpuPut (cpuAdvance s8 2) 10#5 (s8.reg 2#5 + 8#64) = cpuStep s8 pInst8 := rfl
  obtain ⟨m9, hm9, hb9, ha9⟩ := step_rvc_gpr m8 s8 hb8 ha8' c0Base 40 40 codeFn 20 (by decide) (by decide) (by decide)
    hWin0 hAlign0 hSpan0 hCode8_0 hs8_pc 0x0028#16 hcw8 (by decide)
    pInst8 exp8 10#5 _ (fun _ => by decide) (dec_rvc_addi4spn_a0_8 m8 hb8) hexp8 hexec8 hSeq8
  obtain ⟨s9, hs9_val⟩ : ∃ s9, s9 = cpuStep s8 pInst8 := ⟨_, rfl⟩
  have hs9_def : s9 = cpuPut (cpuAdvance s8 2) 10#5 (s8.reg 2#5 + 8#64) := hs9_val.trans hSeq8.symm
  have hs9_pc : s9.pc = c0Base + 22#64 := by rw [hs9_def, cpuPut_pc, cpuAdvance_pc, hs8_pc, BitVec.add_assoc]; rfl
  have hs9_sp : s9.reg 2#5 = s0.reg 2#5 - 48#64 := by rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs8_sp]
  have hs9_a0 : s9.reg 10#5 = tmp1Addr := by rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs8_sp, h48_add8]
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_def]; rfl
  have ha9' : StateAgrees canRead m9 s9 := hs9_val ▸ ha9
  -- Step p9: +0x16 c.addi4spn a1, sp, 16 -> a1 = tmp2Addr
  have hcw9 : (codeFn 23).append (codeFn 22) = 0x080c#16 := by
    simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte]; decide
  let exp9 : instruction := .Make_instruction_I (.ITYPE (16#12, .Regidx 2#5, .Regidx 11#5, .ADDI))
  have hexp9 : (executeSupported pInst9).run (setNextPC m9 (cpuAdvance s9 2).pc) =
      .ok (.ExecuteAs exp9) (setNextPC m9 (cpuAdvance s9 2).pc) := rfl
  have hexec9 : (executeSupported exp9).run (setNextPC m9 (cpuAdvance s9 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m9 (cpuAdvance s9 2).pc) 11#5 (s9.reg 2#5 + 16#64)) := by
    simpa [exp9] using exec_ITYPE (setNextPC m9 (cpuAdvance s9 2).pc) s9 (ha9'.regs.next _) 16#12 2#5 11#5 .ADDI
  have hSeq9 : cpuPut (cpuAdvance s9 2) 11#5 (s9.reg 2#5 + 16#64) = cpuStep s9 pInst9 := rfl
  obtain ⟨m10, hm10, hb10, ha10⟩ := step_rvc_gpr m9 s9 hb9 ha9' c0Base 40 40 codeFn 22 (by decide) (by decide) (by decide)
    hWin0 hAlign0 hSpan0 (hs9_mem ▸ hCode8_0) hs9_pc 0x080c#16 hcw9 (by decide)
    pInst9 exp9 11#5 _ (fun h => by omega) (dec_rvc_addi4spn_a1_16 m9 hb9) hexp9 hexec9 hSeq9
  obtain ⟨s10, hs10_val⟩ : ∃ s10, s10 = cpuStep s9 pInst9 := ⟨_, rfl⟩
  have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 11#5 (s9.reg 2#5 + 16#64) := hs10_val.trans hSeq9.symm
  have hs10_pc : s10.pc = c0Base + 24#64 := by rw [hs10_def, cpuPut_pc, cpuAdvance_pc, hs9_pc, BitVec.add_assoc]; rfl
  have hs10_sp : s10.reg 2#5 = s0.reg 2#5 - 48#64 := by rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_sp]
  have hs10_a0 : s10.reg 10#5 = tmp1Addr := by rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_a0]
  have hs10_a1 : s10.reg 11#5 = tmp2Addr := by rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs9_sp, h48_add16]
  have hs10_mem : s10.mem = s8.mem := by rw [hs10_def]; exact hs9_mem
  have ha10' : StateAgrees canRead m10 s10 := hs10_val ▸ ha10
  -- Step p10: +0x18 c.ldsp a2, 0(sp) -> a2 = s0.reg 11#5
  have hcw10 : (codeFn 25).append (codeFn 24) = 0x6602#16 := by
    simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte]; decide
  have hexp10 : (executeSupported pInst10).run (setNextPC m10 (cpuAdvance s10 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx 2#5, .Regidx 12#5, false, 8))))
        (setNextPC m10 (cpuAdvance s10 2).pc) := rfl
  have hsp10_0 : s10.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s0.reg 2#5 - 48#64 := by
    rw [hs10_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hReadOut : read64Mem s10.mem (s10.reg 2#5 + (0#12 : BitVec 12).signExtend 64) = s0.reg 11#5 := by
    rw [hsp10_0, hs10_mem, hs8_mem,
      read64Mem_outside _ _ _ hWin32.noWrap _ (disj_win8_of_apart tmp2Addr _ hWin32 hWin48 (by
        right; rw [hSp48_sub, hSp32_sub]; omega)),
      hfc1_mem',
      read64Mem_outside _ _ _ hWin40.noWrap _ (disj_win8_of_apart tmp1Addr _ hWin40 hWin48 (by
        right; rw [hSp48_sub, hSp40_sub]; omega)),
      read64Mem_outside _ _ _ hWin64.noWrap _ (disj_win8_of_apart (s0.reg 2#5 - 64#64) _ hWin64 hWin48 (by
        left; rw [hSp64_sub, hSp48_sub]; omega)),
      hs3_mem, read64Mem_store64Mem_self _ _ _ hWin48]
  have hSeq10 : cpuPut (cpuAdvance s10 2) 12#5 (read64Mem s10.mem (s10.reg 2#5 + (0#12 : BitVec 12).signExtend 64)) =
      cpuStep s10 pInst10 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s10 pInst10
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, pInst10]
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m11, hm11, hb11, ha11⟩ := step_rvc_load8 m10 s10 hb10 ha10' c0Base 40 40 codeFn 24 (by decide) (by decide) (by decide)
    hWin0 hAlign0 hSpan0 (hs10_mem ▸ hCode8_0) hs10_pc 0x6602#16 hcw10 (by decide) pInst10 2#5 12#5 0#12
    (fun _ => by decide) (dec_rvc_ldsp_a2_0 m10 hb10) hexp10 (by rwa [hsp10_0]) (by rwa [hsp10_0]) (by rwa [hsp10_0]) hSeq10
  obtain ⟨s11, hs11_val⟩ : ∃ s11, s11 = cpuStep s10 pInst10 := ⟨_, rfl⟩
  have hs11_def : s11 = cpuPut (cpuAdvance s10 2) 12#5 (read64Mem s10.mem (s10.reg 2#5 + (0#12 : BitVec 12).signExtend 64)) :=
    hs11_val.trans hSeq10.symm
  have hs11_pc : s11.pc = c0Base + 26#64 := by rw [hs11_def, cpuPut_pc, cpuAdvance_pc, hs10_pc, BitVec.add_assoc]; rfl
  have hs11_sp : s11.reg 2#5 = s0.reg 2#5 - 48#64 := by rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_sp]
  have hs11_a0 : s11.reg 10#5 = tmp1Addr := by rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_a0]
  have hs11_a1 : s11.reg 11#5 = tmp2Addr := by rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs10_a1]
  have hs11_a2 : s11.reg 12#5 = s0.reg 11#5 := by rw [hs11_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hReadOut]
  have hs11_mem : s11.mem = s8.mem := by rw [hs11_def]; exact hs10_mem
  have ha11' : StateAgrees canRead m11 s11 := hs11_val ▸ ha11
  -- Steps p11, p12: +0x1a auipc + jalr to c2Base
  obtain ⟨m12, m13, hm12, hb12, ha12, hm13, hb13, ha13, hs13_pc, hs13_ra, hs13_other, hs13_mem⟩ :=
    step_base_auipc_jalr m11 s11 hb11 ha11' c0Base 40 40 codeFn 26 (by decide) (by decide) (by decide)
      hWin0 hAlign0 hSpan0 (hs11_mem ▸ hCode8_0) hs11_pc hi2 lo2 c2Base
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.auipcWord, auipcWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.auipcWord, auipcWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.auipcWord, auipcWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.auipcWord, auipcWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.jalrWord, jalrWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.jalrWord, jalrWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.jalrWord, jalrWord])
      (by simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte, _root_.Lantern.RISCV64.lantern_get_previous_epoch.jalrWord, jalrWord])
      hReach2 hAlign2
  obtain ⟨s12, hs12_val⟩ : ∃ s12, s12 = cpuStep s11 (pInst11 hi2) := ⟨_, rfl⟩
  have ha12' : StateAgrees canRead m12 s12 := hs12_val ▸ ha12
  obtain ⟨s13, hs13_val⟩ : ∃ s13, s13 = cpuStep s12 (pInst12 lo2) := ⟨_, rfl⟩
  have hs13_pc' : s13.pc = c2Base := hs13_val ▸ hs12_val ▸ hs13_pc
  have hs13_ra' : s13.reg 1#5 = c0Base + 34#64 := hs13_val ▸ hs12_val ▸ hs13_ra
  have hs13_sp : s13.reg 2#5 = s0.reg 2#5 - 48#64 := (hs13_val ▸ hs12_val ▸ hs13_other 2#5 (by decide)).trans hs11_sp
  have hs13_a0 : s13.reg 10#5 = tmp1Addr := (hs13_val ▸ hs12_val ▸ hs13_other 10#5 (by decide)).trans hs11_a0
  have hs13_a1 : s13.reg 11#5 = tmp2Addr := (hs13_val ▸ hs12_val ▸ hs13_other 11#5 (by decide)).trans hs11_a1
  have hs13_a2 : s13.reg 12#5 = s0.reg 11#5 := (hs13_val ▸ hs12_val ▸ hs13_other 12#5 (by decide)).trans hs11_a2
  have hs13_mem' : s13.mem = s8.mem := (hs13_val ▸ hs12_val ▸ hs13_mem).trans hs11_mem
  have ha13' : StateAgrees canRead m13 s13 := hs13_val ▸ hs12_val ▸ ha13
  have hs12_def' : s12 = cpuPut (cpuAdvance s11 4) 1#5 (s11.pc + (hi2 +++ 0#12).signExtend 64) := hs12_val
  have hs12_sp : s12.reg 2#5 = s0.reg 2#5 - 48#64 := by
    rw [hs12_def', cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs11_sp]
  have hs12_ra : s12.reg 1#5 = c0Base + 26#64 + hi2.signExtend 64 <<< 12 := by
    rw [hs12_def', cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs11_pc, signExtend_auipc_shift]
  -- Call c2_run at s13
  have hReadTmp1 : read64Mem s13.mem (s13.reg 10#5) = epochVal := by
    rw [hs13_a0, hs13_mem', hs8_mem,
      read64Mem_outside _ _ _ hWin32.noWrap _ (disj_win8_of_apart tmp2Addr tmp1Addr hWin32 hWin40 (by
        right; rw [hSp40_sub, hSp32_sub]; omega)),
      hfc1_mem', read64Mem_store64Mem_self _ _ _ hWin40]
  have hReadTmp2 : read64Mem s13.mem (s13.reg 11#5) = 1#64 := by
    rw [hs13_a1, hs13_mem', hs8_mem, read64Mem_store64Mem_self _ _ _ hWin32]
  have hRa13_2 : (s13.reg 1#5).toNat % 2 = 0 := by rw [hs13_ra']; exact s_pc_mod2 hWin0 hAlign0 (by decide) (by decide)
  obtain ⟨fc2Sail, fc2Cpu, evsC2, hPrevC2, hFinC2, hfc2_b, hfc2_a, hfc2_pc, hfc2_sp, hfc2_a0, hfc2_mem, hLenC2, hSpC2_ev, hTgtC2, hRdC2, hWrC2⟩ :=
    c2_run m13 s13 c2Base hb13 ha13' hWin2 hAlign2 hCR2 (hs13_mem' ▸ hCode8_2) hs13_pc' hRa13_2
      (hs13_a0 ▸ hWin40) (hs13_a0 ▸ hAlign40) (hs13_a0 ▸ hCR40)
      (hs13_a1 ▸ hWin32) (hs13_a1 ▸ hAlign32) (hs13_a1 ▸ hCR32)
      (hs13_a2 ▸ hOutWin) (hs13_a2 ▸ hOutAlign) (hs13_a2 ▸ hDisj2_out)
  have hfc2_pc' : fc2Cpu.pc = c0Base + 34#64 := hfc2_pc.trans hs13_ra'
  have hfc2_sp' : fc2Cpu.reg 2#5 = s0.reg 2#5 - 48#64 := hfc2_sp.trans hs13_sp
  have hfc2_mem' : fc2Cpu.mem = store64Mem s8.mem (s0.reg 11#5) (if 1#64 < epochVal then epochVal - 1#64 else 0#64) := by
    rw [hfc2_mem, hReadTmp1, hReadTmp2, hs13_mem', hs13_a2]
  have hCode13_0 : ∀ i < 40, fc2Cpu.mem (c0Base + BitVec.ofNat 64 i) = codeFn i :=
    hfc2_mem' ▸ code_after_store64 s8.mem c0Base _ _ 40 codeFn hOutWin hCode8_0 hDisj0_out
  -- Step p13: +0x22 c.ldsp ra, 32(sp)
  have hcw13 : (codeFn 35).append (codeFn 34) = 0x7082#16 := by
    simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte]; decide
  have hexp13 : (executeSupported pInst13).run (setNextPC fc2Sail (cpuAdvance fc2Cpu 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (32#12, .Regidx 2#5, .Regidx 1#5, false, 8))))
        (setNextPC fc2Sail (cpuAdvance fc2Cpu 2).pc) := rfl
  have hfc2_sp32 : fc2Cpu.reg 2#5 + (32#12 : BitVec 12).signExtend 64 = s0.reg 2#5 - 16#64 := by
    rw [hfc2_sp', show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, h48_add32]
  have hReadRa13 : read64Mem fc2Cpu.mem (fc2Cpu.reg 2#5 + (32#12 : BitVec 12).signExtend 64) = s0.reg 1#5 := by
    have hd_out : ∀ j < 8, ¬Within (s0.reg 11#5).toNat 8 ((s0.reg 2#5 - 16#64) + BitVec.ofNat 64 j) := by
      intro j hj hw
      have hSub16 : Within ((s0.reg 2#5).toNat - 64) 64 ((s0.reg 2#5 - 16#64) + BitVec.ofNat 64 j) := by
        unfold Within; have := hWin16.noWrap
        rw [addr_add_toNat (a := s0.reg 2#5 - 16#64) (k := j) (by omega), hSp16_sub]; omega
      exact hOutDisjStk _ hSub16 hw
    rw [hfc2_sp32, hfc2_mem', read64Mem_outside _ _ _ hOutWin.noWrap _ hd_out, hs8_mem,
      read64Mem_outside _ _ _ hWin32.noWrap _ (disj_win8_of_apart tmp2Addr _ hWin32 hWin16 (by
        left; rw [hSp32_sub, hSp16_sub]; omega)),
      hfc1_mem',
      read64Mem_outside _ _ _ hWin40.noWrap _ (disj_win8_of_apart tmp1Addr _ hWin40 hWin16 (by
        left; rw [hSp40_sub, hSp16_sub]; omega)),
      read64Mem_outside _ _ _ hWin64.noWrap _ (disj_win8_of_apart (s0.reg 2#5 - 64#64) _ hWin64 hWin16 (by
        left; rw [hSp64_sub, hSp16_sub]; omega)),
      hs3_mem,
      read64Mem_outside _ _ _ hWin48.noWrap _ (disj_win8_of_apart (s0.reg 2#5 - 48#64) _ hWin48 hWin16 (by
        left; rw [hSp48_sub, hSp16_sub]; omega)),
      hs2_mem, read64Mem_store64Mem_self _ _ _ hWin16]
  have hSeq13 : cpuPut (cpuAdvance fc2Cpu 2) 1#5 (read64Mem fc2Cpu.mem (fc2Cpu.reg 2#5 + (32#12 : BitVec 12).signExtend 64)) =
      cpuStep fc2Cpu pInst13 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep fc2Cpu pInst13
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, pInst13]
    rfl
  obtain ⟨m14, hm14, hb14, ha14⟩ := step_rvc_load8 fc2Sail fc2Cpu hfc2_b hfc2_a c0Base 40 40 codeFn 34 (by decide) (by decide) (by decide)
    hWin0 hAlign0 hSpan0 hCode13_0 hfc2_pc' 0x7082#16 hcw13 (by decide) pInst13 2#5 1#5 32#12
    (fun h => by omega) (dec_rvc_ldsp_ra_32 fc2Sail hfc2_b) hexp13
    (hfc2_sp32 ▸ hWin16) (hfc2_sp32 ▸ hAlign16) (hfc2_sp32 ▸ hCR16) hSeq13
  obtain ⟨s14, hs14_val⟩ : ∃ s14, s14 = cpuStep fc2Cpu pInst13 := ⟨_, rfl⟩
  have hs14_def : s14 = cpuPut (cpuAdvance fc2Cpu 2) 1#5 (read64Mem fc2Cpu.mem (fc2Cpu.reg 2#5 + (32#12 : BitVec 12).signExtend 64)) :=
    hs14_val.trans hSeq13.symm
  have hs14_pc : s14.pc = c0Base + 36#64 := by rw [hs14_def, cpuPut_pc, cpuAdvance_pc, hfc2_pc', BitVec.add_assoc]; rfl
  have hs14_sp : s14.reg 2#5 = s0.reg 2#5 - 48#64 := by rw [hs14_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hfc2_sp']
  have hs14_ra : s14.reg 1#5 = s0.reg 1#5 := by rw [hs14_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hReadRa13]
  have hs14_a0 : s14.reg 10#5 = 0#64 := by rw [hs14_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hfc2_a0]
  have hs14_mem : s14.mem = fc2Cpu.mem := by rw [hs14_def]; rfl
  have ha14' : StateAgrees canRead m14 s14 := hs14_val ▸ ha14
  -- Step p14: +0x24 c.addi16sp sp, 48
  have hcw14 : (codeFn 37).append (codeFn 36) = 0x6145#16 := by
    simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte]; decide
  let exp14 : instruction := .Make_instruction_I (.ITYPE (0x030#12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp14 : (executeSupported pInst14).run (setNextPC m14 (cpuAdvance s14 2).pc) =
      .ok (.ExecuteAs exp14) (setNextPC m14 (cpuAdvance s14 2).pc) := rfl
  have hexec14 : (executeSupported exp14).run (setNextPC m14 (cpuAdvance s14 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m14 (cpuAdvance s14 2).pc) 2#5 (s14.reg 2#5 + (0x030#12 : BitVec 12).signExtend 64)) :=
    exec_ITYPE (setNextPC m14 (cpuAdvance s14 2).pc) s14 (ha14'.regs.next _) 0x030#12 2#5 2#5 .ADDI
  have hSeq14 : cpuPut (cpuAdvance s14 2) 2#5 (s14.reg 2#5 + (0x030#12 : BitVec 12).signExtend 64) = cpuStep s14 pInst14 := rfl
  obtain ⟨m15, hm15, hb15, ha15⟩ := step_rvc_gpr m14 s14 hb14 ha14' c0Base 40 40 codeFn 36 (by decide) (by decide) (by decide)
    hWin0 hAlign0 hSpan0 (hs14_mem ▸ hCode13_0) hs14_pc 0x6145#16 hcw14 (by decide)
    pInst14 exp14 2#5 _ (fun _ => by decide) (dec_rvc_addi16sp_3 m14 hb14) hexp14 hexec14 hSeq14
  obtain ⟨s15, hs15_val⟩ : ∃ s15, s15 = cpuStep s14 pInst14 := ⟨_, rfl⟩
  have hs15_def : s15 = cpuPut (cpuAdvance s14 2) 2#5 (s14.reg 2#5 + (0x030#12 : BitVec 12).signExtend 64) :=
    hs15_val.trans hSeq14.symm
  have hs15_pc : s15.pc = c0Base + 38#64 := by rw [hs15_def, cpuPut_pc, cpuAdvance_pc, hs14_pc, BitVec.add_assoc]; rfl
  have hs15_sp : s15.reg 2#5 = s0.reg 2#5 := by
    rw [hs15_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs14_sp,
      show (0x030#12 : BitVec 12).signExtend 64 = 48#64 from by decide, h48_add48]
  have hs15_ra : s15.reg 1#5 = s0.reg 1#5 := by rw [hs15_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs14_ra]
  have hs15_a0 : s15.reg 10#5 = 0#64 := by rw [hs15_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs14_a0]
  have hs15_mem : s15.mem = fc2Cpu.mem := by rw [hs15_def]; exact hs14_mem
  have ha15' : StateAgrees canRead m15 s15 := hs15_val ▸ ha15
  -- Step p15: +0x26 c.jr ra
  have hcw15 : (codeFn 39).append (codeFn 38) = 0x8082#16 := by
    simp [codeFn, _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte]; decide
  obtain ⟨m16, hm16, hb16, ha16⟩ := step_rvc_jr m15 s15 hb15 ha15' c0Base 40 40 codeFn 38 (by decide) (by decide) (by decide)
    hWin0 hAlign0 hSpan0 (hs15_mem ▸ hCode13_0) hs15_pc hcw15 (fun h => by omega) (hs15_ra ▸ hRa2)
  obtain ⟨s16, hs16_val⟩ : ∃ s16, s16 = cpuStep s15 pInst15 := ⟨_, rfl⟩
  have hs16_def : s16 = { s15 with pc := s15.reg 1#5 } := hs16_val
  have hs16_pc : s16.pc = s0.reg 1#5 := by rw [hs16_def]; exact hs15_ra
  have hs16_sp : s16.reg 2#5 = s0.reg 2#5 := by rw [hs16_def, cpu_with_pc_reg, hs15_sp]
  have hs16_a0 : s16.reg 10#5 = 0#64 := by rw [hs16_def, cpu_with_pc_reg, hs15_a0]
  have ha16' : StateAgrees canRead m16 s16 := hs16_val ▸ ha16
  let evPre := [mkEvent s0 pInst0, mkEvent s1 pInst1, mkEvent s2 pInst2, mkEvent s3 pInst3,
    mkEvent s4 (pInst4 hi1), mkEvent s5 (pInst5 lo1)]
  let evMid := [mkEvent fc1Cpu pInst6, mkEvent s7 pInst7, mkEvent s8 pInst8, mkEvent s9 pInst9,
    mkEvent s10 pInst10, mkEvent s11 (pInst11 hi2), mkEvent s12 (pInst12 lo2)]
  let evPost := [mkEvent fc2Cpu pInst13, mkEvent s14 pInst14, mkEvent s15 pInst15]
  let evsC0 := evPre ++ evsC1 ++ evMid ++ evsC2 ++ evPost
  have hWalkPrev : _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead 0 m0 s0 m16 s16 evsC0 := by
    have hT : _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead 0 fc2Sail fc2Cpu m16 s16 evPost :=
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm14 hs14_val ha14' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm15 hs15_val ha15' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.done (by decide) hm16 hs16_val ha16'))
    have hM2 := hPrevC2 0 m16 s16 evPost hT
    have hM1 : _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead 0 fc1Sail fc1Cpu m16 s16
        (evMid ++ (evsC2 ++ evPost)) :=
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm7 hs7_val ha7' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm8 hs8_val ha8' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm9 hs9_val ha9' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm10 hs10_val ha10' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm11 hs11_val ha11' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step rfl rfl hm12 hs12_val ha12' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.call rfl hm13 hs13_val ha13' hM2))))))
    have hM0 := hPrevC1 0 m16 s16 (evMid ++ (evsC2 ++ evPost)) hM1
    have hAll :=
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm1 hs1_val ha1' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm2 hs2_val ha2' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm3 hs3_val ha3' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step (by decide) (by decide) hm4 hs4_val ha4' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.step rfl rfl hm5 hs5_val ha5' (
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk.call rfl hm6 hs6_val ha6' hM0)))))
    simp only [evsC0, evPre, evMid, evPost, List.append_assoc, List.cons_append, List.nil_append]
    exact hAll
  have hLiftFin : ∀ d mPost sPost evsPost,
      SailDWalk canRead d m16 s16 mPost sPost evsPost →
      SailDWalk canRead (d + 1) m0 s0 mPost sPost (evsC0 ++ evsPost) := by
    intro d mPost sPost evsPost hPost
    have hT : SailDWalk canRead (d + 1) fc2Sail fc2Cpu mPost sPost (evPost ++ evsPost) :=
      SailDWalk.step (by decide) (by decide) hm14 hs14_val ha14' (
      SailDWalk.step (by decide) (by decide) hm15 hs15_val ha15' (
      SailDWalk.ret (by decide) hm16 hs16_val ha16' hPost))
    have hM2 := hFinC2 (d + 1) mPost sPost (evPost ++ evsPost) hT
    have hM1 : SailDWalk canRead (d + 1) fc1Sail fc1Cpu mPost sPost (evMid ++ (evsC2 ++ (evPost ++ evsPost))) :=
      SailDWalk.step (by decide) (by decide) hm7 hs7_val ha7' (
      SailDWalk.step (by decide) (by decide) hm8 hs8_val ha8' (
      SailDWalk.step (by decide) (by decide) hm9 hs9_val ha9' (
      SailDWalk.step (by decide) (by decide) hm10 hs10_val ha10' (
      SailDWalk.step (by decide) (by decide) hm11 hs11_val ha11' (
      SailDWalk.step rfl rfl hm12 hs12_val ha12' (
      SailDWalk.call rfl hm13 hs13_val ha13' hM2))))))
    have hM0 := hFinC1 (d + 1) mPost sPost (evMid ++ (evsC2 ++ (evPost ++ evsPost))) hM1
    have hAll :=
      SailDWalk.step (by decide) (by decide) hm1 hs1_val ha1' (
      SailDWalk.step (by decide) (by decide) hm2 hs2_val ha2' (
      SailDWalk.step (by decide) (by decide) hm3 hs3_val ha3' (
      SailDWalk.step (by decide) (by decide) hm4 hs4_val ha4' (
      SailDWalk.step rfl rfl hm5 hs5_val ha5' (
      SailDWalk.call rfl hm6 hs6_val ha6' hM0)))))
    simp only [evsC0, evPre, evMid, evPost, List.append_assoc, List.cons_append, List.nil_append]
    exact hAll
  refine ⟨m16, s16, evsC0, hWalkPrev, hLiftFin, hb16, ha16', hs16_pc, hs16_sp, hs16_a0, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evsC0, evPre, evMid, evPost, hLenC1, hLenC2, hReadTmp1, hReadTmp2]
    split <;> omega
  · intro ev hev
    simp only [evsC0, evPre, evMid, evPost, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (((((rfl | rfl | rfl | rfl | rfl | rfl) | hc1) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | hc2) | (rfl | rfl | rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hs1_sp)
    · exact Or.inr (Or.inl hs2_sp)
    · exact Or.inr (Or.inl hs3_sp)
    · exact Or.inr (Or.inl hs4_sp)
    · exact Or.inr (Or.inl hs5_sp)
    · rcases hSpC1_ev ev hc1 with h | h
      · exact Or.inr (Or.inl (h.trans hs6_sp))
      · exact Or.inr (Or.inr (by rw [h, hs6_sp16]))
    · exact Or.inr (Or.inl hfc1_sp')
    · exact Or.inr (Or.inl hs7_sp)
    · exact Or.inr (Or.inl hs8_sp)
    · exact Or.inr (Or.inl hs9_sp)
    · exact Or.inr (Or.inl hs10_sp)
    · exact Or.inr (Or.inl hs11_sp)
    · exact Or.inr (Or.inl hs12_sp)
    · exact Or.inr (Or.inl ((hSpC2_ev ev hc2).trans hs13_sp))
    · exact Or.inr (Or.inl hfc2_sp')
    · exact Or.inr (Or.inl hs14_sp)
    · exact Or.inl hs15_sp
  · have hTgt1 : s5.reg 1#5 + lo1.signExtend 64 = c1Base := by rw [hs5_ra]; exact hReach1
    have hTgt1_2 : (s5.reg 1#5 + lo1.signExtend 64).toNat % 2 = 0 := by rw [hTgt1]; omega
    have hTgt2 : s12.reg 1#5 + lo2.signExtend 64 = c2Base := by rw [hs12_ra]; exact hReach2
    have hTgt2_2 : (s12.reg 1#5 + lo2.signExtend 64).toNat % 2 = 0 := by rw [hTgt2]; omega
    simp only [evsC0, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      hTgtC1, hTgtC2, evPre, evMid, evPost, mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.targetAt,
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.targetAt,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt,
      pInst4, pInst5, pInst11, pInst12]
    rw [sail_update_even _ hTgt1_2, hTgt1, sail_update_even _ hTgt2_2, hTgt2]
    rfl
  · have hda_p1 : dataAccessesAt s1 pInst1 = [⟨true, s0.reg 2#5 - 16#64, 8⟩] := by
      simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt, pInst1, hs1_sp, h48_add32]
    have hda_p2 : dataAccessesAt s2 pInst2 = [⟨true, s0.reg 2#5 - 48#64, 8⟩] := by
      simp [dataAccessesAt, pInst2, hs2_sp]
    have hda_p7 : dataAccessesAt s7 pInst7 = [⟨true, s0.reg 2#5 - 32#64, 8⟩] := by
      simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt, pInst7, hs7_sp, h48_add16, tmp2Addr]
    have hda_p10 : dataAccessesAt s10 pInst10 = [⟨false, s0.reg 2#5 - 48#64, 8⟩] := by
      simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt, pInst10, hs10_sp]
    have hda_p13 : dataAccessesAt fc2Cpu pInst13 = [⟨false, s0.reg 2#5 - 16#64, 8⟩] := by
      simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt, pInst13, hfc2_sp', h48_add32]
    simp only [evsC0, List.flatMap_append, List.filter_append, hRdC1, hRdC2,
      hs6_a0, hs6_sp16, hs13_a0, hs13_a1, tmp1Addr, tmp2Addr]
    simp only [evPre, evMid, evPost, mkEvent, hda_p1, hda_p2, hda_p7, hda_p10, hda_p13]
    simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      pInst0, pInst3, pInst4, pInst5, pInst6, pInst8, pInst9, pInst11, pInst12, pInst14, pInst15]
  · have hda_p1 : dataAccessesAt s1 pInst1 = [⟨true, s0.reg 2#5 - 16#64, 8⟩] := by
      simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt, pInst1, hs1_sp, h48_add32]
    have hda_p2 : dataAccessesAt s2 pInst2 = [⟨true, s0.reg 2#5 - 48#64, 8⟩] := by
      simp [dataAccessesAt, pInst2, hs2_sp]
    have hda_p7 : dataAccessesAt s7 pInst7 = [⟨true, s0.reg 2#5 - 32#64, 8⟩] := by
      simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt, pInst7, hs7_sp, h48_add16, tmp2Addr]
    have hda_p10 : dataAccessesAt s10 pInst10 = [⟨false, s0.reg 2#5 - 48#64, 8⟩] := by
      simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt, pInst10, hs10_sp]
    have hda_p13 : dataAccessesAt fc2Cpu pInst13 = [⟨false, s0.reg 2#5 - 16#64, 8⟩] := by
      simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt, pInst13, hfc2_sp', h48_add32]
    simp only [evsC0, List.flatMap_append, List.filter_append, hWrC1, hWrC2,
      hs6_sp16, hs6_a1, hs13_a2, tmp1Addr]
    simp only [evPre, evMid, evPost, mkEvent, hda_p1, hda_p2, hda_p7, hda_p10, hda_p13]
    simp [dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
      pInst0, pInst3, pInst4, pInst5, pInst6, pInst8, pInst9, pInst11, pInst12, pInst14, pInst15]

private theorem fdLinkedByte_ge18 (p : Preset) (hi0 : BitVec 20) (lo0 : BitVec 12) (i : Nat) (hi : 18 ≤ i) :
    fdLinkedByte p hi0 lo0 i = (fdPresetBytes p)[i]!.toBitVec := by
  simp only [fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]
  have h10 : i ≠ 10 := by omega
  have h11 : i ≠ 11 := by omega
  have h12 : i ≠ 12 := by omega
  have h13 : i ≠ 13 := by omega
  have h14 : i ≠ 14 := by omega
  have h15 : i ≠ 15 := by omega
  have h16 : i ≠ 16 := by omega
  have h17 : i ≠ 17 := by omega
  simp [h10, h11, h12, h13, h14, h15, h16, h17]

private theorem fdPresetBytes_size_le_aligned (p : Preset) :
    (fdPresetBytes p).size ≤ fdTextAlignedBytes p := by cases p <;> decide

private theorem foldl_max_le :
    ∀ (xs : List Nat) (acc b : Nat), acc ≤ b → (∀ x ∈ xs, x ≤ b) → xs.foldl max acc ≤ b
  | [], _acc, _, ha, _ => ha
  | x :: xs, acc, b, ha, hx =>
      foldl_max_le xs (max acc x) b (Nat.max_le.mpr ⟨ha, hx x (List.mem_cons_self)⟩)
        (fun y hy => hx y (List.mem_cons_of_mem x hy))

private theorem u64At_of_sameBytes (m₁ m₂ : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ k < 8, m₁ (BitVec.ofNat 64 (a + k)) = m₂ (BitVec.ofNat 64 (a + k))) :
    u64At m₁ a = u64At m₂ a := by
  simp only [u64At, readLE, byteAt, addr, Nat.add_assoc]
  have h0 := h 0 (by omega); simp only [Nat.add_zero] at h0
  have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]


private theorem fdTailOff_win4 (p : Preset) (k : Nat)
    (hk : k = 0 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ k = 16)
    (h : (fdTailOff p + k) % 4 = 0) : fdTailOff p + k + 4 ≤ fdTextAlignedBytes p := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases p <;> simp [fdTailOff, fdTextAlignedBytes, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.tailOff, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.textAlignedBytes] at h ⊢ <;> omega

private theorem fdTailOff_18_le (p : Preset) : 18 ≤ fdTailOff p := by cases p <;> decide
private theorem fdTailOff_end_le (p : Preset) : fdTailOff p + 18 ≤ (fdPresetBytes p).size := by cases p <;> decide
private theorem fdTailOff_even (p : Preset) : fdTailOff p % 2 = 0 := by cases p <;> decide

private theorem fdLinkedByte_tail16 (p : Preset) (hi0 : BitVec 20) (lo0 : BitVec 12) (k : Nat)
    (h18 : 18 ≤ fdTailOff p + k) :
    (fdLinkedByte p hi0 lo0 (fdTailOff p + k + 1)).append (fdLinkedByte p hi0 lo0 (fdTailOff p + k)) =
      ((fdPresetBytes p)[fdTailOff p + k + 1]!.toBitVec).append ((fdPresetBytes p)[fdTailOff p + k]!.toBitVec) := by
  rw [fdLinkedByte_ge18 _ _ _ _ (by omega), fdLinkedByte_ge18 _ _ _ _ (by omega)]

private theorem tail_cw12 (p : Preset) :
    ((fdPresetBytes p)[fdTailOff p + 1]!.toBitVec).append ((fdPresetBytes p)[fdTailOff p]!.toBitVec) = 0x98aa#16 := by
  cases p <;> decide

private theorem tail_cw13 (p : Preset) :
    ((((fdPresetBytes p)[fdTailOff p + 5]!.toBitVec).append ((fdPresetBytes p)[fdTailOff p + 4]!.toBitVec)).append
      ((fdPresetBytes p)[fdTailOff p + 3]!.toBitVec)).append ((fdPresetBytes p)[fdTailOff p + 2]!.toBitVec) = 0x0008b683#32 := by
  cases p <;> decide

private theorem tail_nr13 (p : Preset) :
    isRVC (((fdPresetBytes p)[fdTailOff p + 3]!.toBitVec).append ((fdPresetBytes p)[fdTailOff p + 2]!.toBitVec)) = false := by
  cases p <;> decide

private theorem tail_cw14 (p : Preset) :
    ((fdPresetBytes p)[fdTailOff p + 7]!.toBitVec).append ((fdPresetBytes p)[fdTailOff p + 6]!.toBitVec) = 0x8e15#16 := by
  cases p <;> decide

private theorem tail_cw15 (p : Preset) :
    ((fdPresetBytes p)[fdTailOff p + 9]!.toBitVec).append ((fdPresetBytes p)[fdTailOff p + 8]!.toBitVec) = 0xe190#16 := by
  cases p <;> decide

private theorem tail_cw16 (p : Preset) :
    ((fdPresetBytes p)[fdTailOff p + 11]!.toBitVec).append ((fdPresetBytes p)[fdTailOff p + 10]!.toBitVec) = 0x4501#16 := by
  cases p <;> decide

private theorem tail_cw17 (p : Preset) :
    ((fdPresetBytes p)[fdTailOff p + 13]!.toBitVec).append ((fdPresetBytes p)[fdTailOff p + 12]!.toBitVec) = 0x7082#16 := by
  cases p <;> decide

private theorem tail_cw18 (p : Preset) :
    ((fdPresetBytes p)[fdTailOff p + 15]!.toBitVec).append ((fdPresetBytes p)[fdTailOff p + 14]!.toBitVec) = 0x6145#16 := by
  cases p <;> decide

private theorem tail_cw19 (p : Preset) :
    ((fdPresetBytes p)[fdTailOff p + 17]!.toBitVec).append ((fdPresetBytes p)[fdTailOff p + 16]!.toBitVec) = 0x8082#16 := by
  cases p <;> decide

private theorem getCurrentEpoch_ref_eq (p : Preset) (m : Lantern.Reference.Memory) (a : Nat) :
    GetCurrentEpoch.ref p m a = u64At m (a + 48) >>> (if p = .mainnet then 5 else 3) := by
  rw [GetCurrentEpoch.ref_eq_shift]
  cases p <;> rfl

private theorem finOff_le (p : Preset) :
    GetFinalityDelay.finalizedCheckpointEpochOffset p + 8 ≤ GetCurrentEpoch.beaconStateMinBytes p := by
  cases p <;> decide

private theorem finOff_mod8 (p : Preset) : GetFinalityDelay.finalizedCheckpointEpochOffset p % 8 = 0 := by
  cases p <;> decide

private theorem finOff_lt_2p64 (p : Preset) : GetFinalityDelay.finalizedCheckpointEpochOffset p < 2 ^ 64 := by
  cases p <;> decide

private theorem beaconStateMinBytes_ge56 (p : Preset) : 56 ≤ GetCurrentEpoch.beaconStateMinBytes p := by
  cases p <;> decide



private theorem cpuStep_fInst15 (s : CPU) :
    cpuStep s fInst15 =
      { cpuAdvance s 2 with
        mem := _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite64 s.mem
          (s.reg 11#5 + 0#64) (s.reg 12#5) } := by
  have h1 : cpuStep s fInst15 = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s fInst15 := rfl
  have h2 : _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s fInst15 =
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep s fInst15 := rfl
  have h3 : _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.cpuStep s fInst15 =
      _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU fInst15 s := rfl
  have h4 : _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU fInst15 s =
      { cpuAdvance s 2 with
        mem := _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite64 s.mem
          (s.reg 11#5 + 0#64) (s.reg 12#5) } := rfl
  exact h1.trans (h2.trans (h3.trans h4))

private theorem filterMap_option_map {α β γ : Type} (f : α → Option β) (g : β → γ) (xs : List α) :
    xs.filterMap (fun x => Option.map g (f x)) = (xs.filterMap f).map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    cases h : f x <;> simp [ih]

private theorem list_filter_mem_empty {α : Type} (xs : List α) (p : α → Bool)
    (hp : ∀ x ∈ xs, p x = false) : xs.filter p = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  simp [hp x hx]


private theorem bv5_ne_of_lt {r k : Nat} (hr : r < 32) (hk : k < 32) (h : r ≠ k) :
    BitVec.ofNat 5 r ≠ BitVec.ofNat 5 k := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hk] at ht
  exact h ht

private theorem lp64d_ne_all (r : Nat) (hr : r ∈ lp64dPreservedRegs) (hr2 : r ≠ 2) :
    BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 2#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧
    BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 17#5 := by
  have hb : r < 32 ∧ r ≠ 1 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 17 := by
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  exact ⟨bv5_ne_of_lt hb.1 (by decide) hb.2.1,
         bv5_ne_of_lt hb.1 (by decide) hr2,
         bv5_ne_of_lt hb.1 (by decide) hb.2.2.1,
         bv5_ne_of_lt hb.1 (by decide) hb.2.2.2.1,
         bv5_ne_of_lt hb.1 (by decide) hb.2.2.2.2.1,
         bv5_ne_of_lt hb.1 (by decide) hb.2.2.2.2.2.1,
         bv5_ne_of_lt hb.1 (by decide) hb.2.2.2.2.2.2⟩


private theorem da_f0 (s : CPU) : dataAccessesAt s fInst0 = [] := rfl
private theorem da_f4 (s : CPU) : dataAccessesAt s fInst4 = [] := rfl
private theorem da_f5 (s : CPU) (hi0 : BitVec 20) : dataAccessesAt s (fInst5 hi0) = [] := rfl
private theorem da_f6 (s : CPU) (lo0 : BitVec 12) : dataAccessesAt s (fInst6 lo0) = [] := rfl
private theorem da_f12 (s : CPU) : dataAccessesAt s fInst12 = [] := rfl
private theorem da_f14 (s : CPU) : dataAccessesAt s fInst14 = [] := rfl
private theorem da_f16 (s : CPU) : dataAccessesAt s fInst16 = [] := rfl
private theorem da_f18 (s : CPU) : dataAccessesAt s fInst18 = [] := rfl
private theorem da_f19 (s : CPU) : dataAccessesAt s fInst19 = [] := rfl

private theorem tgt_f0 (s : CPU) : targetAt s fInst0 = none := rfl
private theorem tgt_f1 (s : CPU) : targetAt s fInst1 = none := rfl
private theorem tgt_f2 (s : CPU) : targetAt s fInst2 = none := rfl
private theorem tgt_f3 (s : CPU) : targetAt s fInst3 = none := rfl
private theorem tgt_f4 (s : CPU) : targetAt s fInst4 = none := rfl
private theorem tgt_f5 (s : CPU) (hi0 : BitVec 20) : targetAt s (fInst5 hi0) = none := rfl
private theorem tgt_f7 (s : CPU) : targetAt s fInst7 = none := rfl
private theorem tgt_f8 (s : CPU) : targetAt s fInst8 = none := rfl
private theorem tgt_f9 (s : CPU) : targetAt s fInst9 = none := rfl
private theorem tgt_f12 (s : CPU) : targetAt s fInst12 = none := rfl
private theorem tgt_f13 (s : CPU) : targetAt s fInst13 = none := rfl
private theorem tgt_f14 (s : CPU) : targetAt s fInst14 = none := rfl
private theorem tgt_f15 (s : CPU) : targetAt s fInst15 = none := rfl
private theorem tgt_f16 (s : CPU) : targetAt s fInst16 = none := rfl
private theorem tgt_f17 (s : CPU) : targetAt s fInst17 = none := rfl
private theorem tgt_f18 (s : CPU) : targetAt s fInst18 = none := rfl
private theorem tgt_f19 (s : CPU) : targetAt s fInst19 = none := rfl

private theorem eval_preset_off {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (p : Preset) (base : Addr) (hi0 : BitVec 20) (lo0 : BitVec 12)
    (hb0 : ScalarBoard m0) (ha0 : StateAgrees canRead m0 s0)
    (hWin : RAMWindow base (fdTextAlignedBytes p)) (hAlign : base.toNat % 4 = 0)
    (hSpan : ∀ d' off', off' + d' ≤ fdTextAlignedBytes p →
      canReadSpan canRead (base + BitVec.ofNat 64 off') d' = true)
    (hCode : ∀ i < (fdPresetBytes p).size, s0.mem (base + BitVec.ofNat 64 i) = fdLinkedByte p hi0 lo0 i)
    (hPc0 : s0.pc = base + 24#64) :
    ∃ m2 s2 evs,
      (∀ d mPost sPost evsPost,
        SailDWalk canRead d m2 s2 mPost sPost evsPost →
        SailDWalk canRead d m0 s0 mPost sPost (evs ++ evsPost)) ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 s2 ∧
      s2.pc = base + BitVec.ofNat 64 (fdTailOff p) ∧
      s2.reg 17#5 = BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset p) ∧
      (∀ r : Reg, r ≠ 17#5 → s2.reg r = s0.reg r) ∧
      s2.mem = s0.mem ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, ev.sp = s0.reg 2#5) ∧
      evs.filterMap Event.target = [] ∧
      ((evs.flatMap Event.accesses).filter fun da => !da.write) = [] ∧
      ((evs.flatMap Event.accesses).filter fun da => da.write) = [] := by
  let codeFn := fdLinkedByte p hi0 lo0
  cases hp : p with
  | mainnet =>
    subst hp
    have hCode' : ∀ i < 50, s0.mem (base + BitVec.ofNat 64 i) = codeFn i := hCode
    have hcw10 : (((codeFn 27).append (codeFn 26)).append (codeFn 25)).append (codeFn 24) = 0x002908b7#32 := by
      simp [codeFn, fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; decide
    have hnr10 : isRVC ((codeFn 25).append (codeFn 24)) = false := by
      simp [codeFn, fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; decide
    have hexec10 : (executeSupported fInstMain10).run (setNextPC m0 (cpuAdvance s0 4).pc) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m0 (cpuAdvance s0 4).pc) 17#5 ((0x00290#20 ++ 0#12).signExtend 64)) := by
      simpa [fInstMain10] using run_UTYPE_LUI (setNextPC m0 (cpuAdvance s0 4).pc) 0x00290#20 17#5
    obtain ⟨m1, hm1, hb1, ha1⟩ := step_base_gpr m0 s0 hb0 ha0 base 50 52 codeFn 24 (by decide) (by decide) (by decide)
      hWin hAlign hSpan hCode' hPc0 0x002908b7#32 hcw10 hnr10 fInstMain10 17#5 ((0x00290#20 ++ 0#12).signExtend 64)
      (dec_fMain10 m0 hb0) hexec10 rfl
    obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep s0 fInstMain10 := ⟨_, rfl⟩
    have hs1_def : s1 = cpuPut (cpuAdvance s0 4) 17#5 ((0x00290#20 ++ 0#12).signExtend 64) := hs1_val
    have hs1_pc : s1.pc = base + 28#64 := by rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPc0, BitVec.add_assoc]; rfl
    have hs1_a7 : s1.reg 17#5 = 0x290000#64 := by
      rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]; rfl
    have hs1_other : ∀ r : Reg, r ≠ 17#5 → s1.reg r = s0.reg r := fun r hr => by
      rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
    have hs1_mem : s1.mem = s0.mem := by rw [hs1_def]; rfl
    have ha1' : StateAgrees canRead m1 s1 := hs1_val ▸ ha1
    have hcw11 : (((codeFn 31).append (codeFn 30)).append (codeFn 29)).append (codeFn 28) = 0x1c088893#32 := by
      simp [codeFn, fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; decide
    have hnr11 : isRVC ((codeFn 29).append (codeFn 28)) = false := by
      simp [codeFn, fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; decide
    have hexec11 : (executeSupported fInstMain11).run (setNextPC m1 (cpuAdvance s1 4).pc) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m1 (cpuAdvance s1 4).pc) 17#5 (s1.reg 17#5 + (0x1c0#12 : BitVec 12).signExtend 64)) := by
      simpa [fInstMain11] using exec_ITYPE (setNextPC m1 (cpuAdvance s1 4).pc) s1 (ha1'.regs.next _) 0x1c0#12 17#5 17#5 .ADDI
    obtain ⟨m2, hm2, hb2, ha2⟩ := step_base_gpr m1 s1 hb1 ha1' base 50 52 codeFn 28 (by decide) (by decide) (by decide)
      hWin hAlign hSpan (hs1_mem ▸ hCode') hs1_pc 0x1c088893#32 hcw11 hnr11 fInstMain11 17#5
      (s1.reg 17#5 + (0x1c0#12 : BitVec 12).signExtend 64) (dec_fMain11 m1 hb1) hexec11 rfl
    obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 fInstMain11 := ⟨_, rfl⟩
    have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 17#5 (s1.reg 17#5 + (0x1c0#12 : BitVec 12).signExtend 64) := hs2_val
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (fdTailOff .mainnet) := by
      rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
    have hs2_a7 : s2.reg 17#5 = BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset .mainnet) := by
      rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs1_a7]; decide
    have hs2_other : ∀ r : Reg, r ≠ 17#5 → s2.reg r = s0.reg r := fun r hr => by
      rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg, hs1_other r hr]
    have hs2_mem : s2.mem = s0.mem := by rw [hs2_def]; exact hs1_mem
    have ha2' : StateAgrees canRead m2 s2 := hs2_val ▸ ha2
    let evs := [mkEvent s0 fInstMain10, mkEvent s1 fInstMain11]
    refine ⟨m2, s2, evs, ?_, hb2, ha2', hs2_pc, hs2_a7, hs2_other, hs2_mem, rfl, ?_, ?_, ?_, ?_⟩
    · intro d mPost sPost evsPost hPost
      exact SailDWalk.step (by decide) (by decide) hm1 hs1_val ha1'
        (SailDWalk.step (by decide) (by decide) hm2 hs2_val ha2' hPost)
    · intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl
      · rfl
      · exact hs1_other 2#5 (by decide)
    · simp [evs, mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.targetAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.targetAt,
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt]
    · simp [evs, mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
        _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses]
    · simp [evs, mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
        _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses]
  | minimal =>
    subst hp
    have hCode' : ∀ i < 48, s0.mem (base + BitVec.ofNat 64 i) = codeFn i := hCode
    have hcw10 : (codeFn 25).append (codeFn 24) = 0x6889#16 := by
      simp [codeFn, fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; decide
    have hexp10 : (executeSupported fInstMin10).run (setNextPC m0 (cpuAdvance s0 2).pc) =
        .ok (.ExecuteAs (.Make_instruction_U (.UTYPE ((2#6 : BitVec 6).signExtend 20, .Regidx 17#5, .LUI))))
          (setNextPC m0 (cpuAdvance s0 2).pc) := rfl
    have hexec10 : (executeSupported (.Make_instruction_U (.UTYPE ((2#6 : BitVec 6).signExtend 20, .Regidx 17#5, .LUI)))).run
          (setNextPC m0 (cpuAdvance s0 2).pc) =
        .ok (.Retire_Success ())
          (writeGpr (setNextPC m0 (cpuAdvance s0 2).pc) 17#5 (((2#6 : BitVec 6).signExtend 20 ++ 0#12).signExtend 64)) := by
      simpa using run_UTYPE_LUI (setNextPC m0 (cpuAdvance s0 2).pc) ((2#6 : BitVec 6).signExtend 20) 17#5
    obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_gpr m0 s0 hb0 ha0 base 48 48 codeFn 24 (by decide) (by decide) (by decide)
      hWin hAlign hSpan hCode' hPc0 0x6889#16 hcw10 (by decide) fInstMin10
      (.Make_instruction_U (.UTYPE ((2#6 : BitVec 6).signExtend 20, .Regidx 17#5, .LUI))) 17#5
      (((2#6 : BitVec 6).signExtend 20 ++ 0#12).signExtend 64)
      (fun _ => by decide) (dec_rvc_lui_a7_2 m0 hb0) hexp10 hexec10 rfl
    obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep s0 fInstMin10 := ⟨_, rfl⟩
    have hs1_def : s1 = cpuPut (cpuAdvance s0 2) 17#5 (((2#6 : BitVec 6).signExtend 20 ++ 0#12).signExtend 64) := hs1_val
    have hs1_pc : s1.pc = base + 26#64 := by rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPc0, BitVec.add_assoc]; rfl
    have hs1_a7 : s1.reg 17#5 = 0x2000#64 := by
      rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]; decide
    have hs1_other : ∀ r : Reg, r ≠ 17#5 → s1.reg r = s0.reg r := fun r hr => by
      rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
    have hs1_mem : s1.mem = s0.mem := by rw [hs1_def]; rfl
    have ha1' : StateAgrees canRead m1 s1 := hs1_val ▸ ha1
    have hcw11 : (((codeFn 29).append (codeFn 28)).append (codeFn 27)).append (codeFn 26) = 0xbc088893#32 := by
      simp [codeFn, fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; decide
    have hnr11 : isRVC ((codeFn 27).append (codeFn 26)) = false := by
      simp [codeFn, fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; decide
    have hexec11 : (executeSupported fInstMin11).run (setNextPC m1 (cpuAdvance s1 4).pc) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m1 (cpuAdvance s1 4).pc) 17#5 (s1.reg 17#5 + (0xbc0#12 : BitVec 12).signExtend 64)) := by
      simpa [fInstMin11] using exec_ITYPE (setNextPC m1 (cpuAdvance s1 4).pc) s1 (ha1'.regs.next _) 0xbc0#12 17#5 17#5 .ADDI
    obtain ⟨m2, hm2, hb2, ha2⟩ := step_base_gpr m1 s1 hb1 ha1' base 48 48 codeFn 26 (by decide) (by decide) (by decide)
      hWin hAlign hSpan (hs1_mem ▸ hCode') hs1_pc 0xbc088893#32 hcw11 hnr11 fInstMin11 17#5
      (s1.reg 17#5 + (0xbc0#12 : BitVec 12).signExtend 64) (dec_fMin11 m1 hb1) hexec11 rfl
    obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 fInstMin11 := ⟨_, rfl⟩
    have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 17#5 (s1.reg 17#5 + (0xbc0#12 : BitVec 12).signExtend 64) := hs2_val
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (fdTailOff .minimal) := by
      rw [hs2_def, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
    have hs2_a7 : s2.reg 17#5 = BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset .minimal) := by
      rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs1_a7]; decide
    have hs2_other : ∀ r : Reg, r ≠ 17#5 → s2.reg r = s0.reg r := fun r hr => by
      rw [hs2_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg, hs1_other r hr]
    have hs2_mem : s2.mem = s0.mem := by rw [hs2_def]; exact hs1_mem
    have ha2' : StateAgrees canRead m2 s2 := hs2_val ▸ ha2
    let evs := [mkEvent s0 fInstMin10, mkEvent s1 fInstMin11]
    refine ⟨m2, s2, evs, ?_, hb2, ha2', hs2_pc, hs2_a7, hs2_other, hs2_mem, rfl, ?_, ?_, ?_, ?_⟩
    · intro d mPost sPost evsPost hPost
      exact SailDWalk.step (by decide) (by decide) hm1 hs1_val ha1'
        (SailDWalk.step (by decide) (by decide) hm2 hs2_val ha2' hPost)
    · intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl
      · rfl
      · exact hs1_other 2#5 (by decide)
    · simp [evs, mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.targetAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.targetAt,
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt]
    · simp [evs, mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
        _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses]
    · simp [evs, mkEvent, dataAccessesAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.dataAccessesAt, _root_.Lantern.RISCV64.lantern_get_previous_epoch.dataAccessesAt,
        _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.dataAccessesAt,
        _root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses]



private theorem bv_sub48_add32 (sp : Addr) : (sp - 48#64) + 32#64 = sp - 16#64 := by bv_omega
private theorem bv_sub48_add16 (sp : Addr) : (sp - 48#64) + 16#64 = sp - 32#64 := by bv_omega
private theorem bv_sub48_add8 (sp : Addr) : (sp - 48#64) + 8#64 = sp - 40#64 := by bv_omega
private theorem bv_sub48_add48 (sp : Addr) : (sp - 48#64) + 48#64 = sp := by bv_omega
private theorem bv_sub32_add16 (sp : Addr) : (sp - 32#64) + 16#64 = sp - 16#64 := by bv_omega
private theorem bv_sub32_add8 (sp : Addr) : (sp - 32#64) + 8#64 = sp - 24#64 := by bv_omega
private theorem bv_sub32_add32 (sp : Addr) : (sp - 32#64) + 32#64 = sp := by bv_omega

set_option maxHeartbeats 1600000 in
private theorem fd_run {canRead : Addr → Nat → Bool} {canWrite : Addr → Nat → Bool}
    (calleeName : Addr → String)
    (m0 : SailMachine) (s0 : CPU) (p : Preset) (mRef : Lantern.Reference.Memory) (state : Nat)
    (fdBase c0Base c1Base c2Base c3Base : Addr)
    (hi0 hi1 hi2 hi3 : BitVec 20) (lo0 lo1 lo2 lo3 : BitVec 12)
    (hB0 : ScalarBoard m0) (hA0 : StateAgrees canRead m0 s0)
    (hRamWin : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (_hName0 : calleeName c0Base = "lantern_get_previous_epoch")
    (hName1 : calleeName c1Base = "lantern_get_current_epoch")
    (hName2 : calleeName c2Base = "lantern_saturating_sub")
    (hName3 : calleeName c3Base = "lantern_compute_epoch_at_slot")
    (hReach0 : fdBase + 10#64 + hi0.signExtend 64 <<< 12 + lo0.signExtend 64 = c0Base)
    (hReach1 : c0Base + 8#64 + hi1.signExtend 64 <<< 12 + lo1.signExtend 64 = c1Base)
    (hReach2 : c0Base + 26#64 + hi2.signExtend 64 <<< 12 + lo2.signExtend 64 = c2Base)
    (hReach3 : c1Base + 8#64 + hi3.signExtend 64 <<< 12 + lo3.signExtend 64 = c3Base)
    (hWinFd : RAMWindow fdBase (fdTextAlignedBytes p)) (hAlignFd : fdBase.toNat % 4 = 0)
    (hCRFd : ∀ j < fdTextAlignedBytes p, canRead (fdBase + BitVec.ofNat 64 j) 1 = true)
    (hCodeFd : ∀ i < (fdPresetBytes p).size, s0.mem (fdBase + BitVec.ofNat 64 i) = fdLinkedByte p hi0 lo0 i)
    (hWin0 : RAMWindow c0Base 40) (hAlign0 : c0Base.toNat % 4 = 0)
    (hCR0 : ∀ j < 40, canRead (c0Base + BitVec.ofNat 64 j) 1 = true)
    (hProps0 : ∀ q, Within c0Base.toNat 40 q →
      canRead q 1 = true ∧ ¬Within ((s0.reg 2#5).toNat - 112) 112 q ∧
      ¬Within fdBase.toNat (fdTextAlignedBytes p) q ∧ ¬canWrite q 1 = true)
    (hCode0 : ∀ i < 40, s0.mem (c0Base + BitVec.ofNat 64 i) =
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte hi1 lo1 hi2 lo2 i)
    (hWin1 : RAMWindow c1Base 24) (hAlign1 : c1Base.toNat % 4 = 0)
    (hCR1 : ∀ j < 24, canRead (c1Base + BitVec.ofNat 64 j) 1 = true)
    (hProps1 : ∀ q, Within c1Base.toNat 24 q →
      canRead q 1 = true ∧ ¬Within ((s0.reg 2#5).toNat - 112) 112 q ∧
      ¬Within fdBase.toNat (fdTextAlignedBytes p) q ∧ ¬Within c0Base.toNat 40 q ∧ ¬canWrite q 1 = true)
    (hCode1 : ∀ i < 22, s0.mem (c1Base + BitVec.ofNat 64 i) =
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i)
    (hWin3 : RAMWindow c3Base 12) (hAlign3 : c3Base.toNat % 4 = 0)
    (hCR3 : ∀ j < 12, canRead (c3Base + BitVec.ofNat 64 j) 1 = true)
    (hProps3 : ∀ q, Within c3Base.toNat 10 q →
      canRead q 1 = true ∧ ¬Within ((s0.reg 2#5).toNat - 112) 112 q ∧
      ¬Within fdBase.toNat (fdTextAlignedBytes p) q ∧ ¬Within c0Base.toNat 40 q ∧
      ¬Within c1Base.toNat 24 q ∧ ¬canWrite q 1 = true)
    (hCode3 : ∀ i < 10, s0.mem (c3Base + BitVec.ofNat 64 i) = (CompBytes p)[i]!.toBitVec)
    (hWin2 : RAMWindow c2Base 20) (hAlign2 : c2Base.toNat % 4 = 0)
    (hCR2 : ∀ j < 20, canRead (c2Base + BitVec.ofNat 64 j) 1 = true)
    (hProps2 : ∀ q, Within c2Base.toNat 20 q →
      canRead q 1 = true ∧ ¬Within ((s0.reg 2#5).toNat - 112) 112 q ∧
      ¬Within fdBase.toNat (fdTextAlignedBytes p) q ∧ ¬Within c0Base.toNat 40 q ∧ ¬canWrite q 1 = true)
    (hCode2 : ∀ i < 20, s0.mem (c2Base + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i)
    (hPc0 : s0.pc = fdBase) (hRa2 : (s0.reg 1#5).toNat % 2 = 0)
    (hA0_eq : s0.reg 10#5 = BitVec.ofNat 64 state)
    (hSp : 0x80000000 + 112 ≤ (s0.reg 2#5).toNat ∧ (s0.reg 2#5).toNat ≤ 0x100000000)
    (hSp16 : (s0.reg 2#5).toNat % 16 = 0)
    (hSpCR : ∀ q, (s0.reg 2#5).toNat - 112 ≤ q → q < (s0.reg 2#5).toNat → canRead (addr q) 1 = true)
    (hSpCW : ∀ q, Within ((s0.reg 2#5).toNat - 112) 112 q → canWrite q 1 = true)
    (hs_align : state % 8 = 0) (hs_fit : Fits state (GetCurrentEpoch.beaconStateMinBytes p))
    (hStateEq : ∀ q, Within state (GetCurrentEpoch.beaconStateMinBytes p) q → s0.mem q = mRef q)
    (hStateCR : ∀ q, Within state (GetCurrentEpoch.beaconStateMinBytes p) q → canRead q 1 = true)
    (hStateDisjStk : ∀ q, Within ((s0.reg 2#5).toNat - 112) 112 q →
      ¬Within state (GetCurrentEpoch.beaconStateMinBytes p) q)
    (hOutWin : RAMWindow (s0.reg 11#5) 8) (hOutAlign : (s0.reg 11#5).toNat % 8 = 0)
    (_hOutCW : ∀ q, Within (s0.reg 11#5).toNat 8 q → canWrite q 1 = true)
    (hOutDisjStk : ∀ q, Within ((s0.reg 2#5).toNat - 112) 112 q → ¬Within (s0.reg 11#5).toNat 8 q)
    (hOutDisjState : Apart (s0.reg 11#5).toNat 8 state (GetCurrentEpoch.beaconStateMinBytes p))
    (hFinLe : GetFinalityDelay.finalizedEpoch p mRef state ≤ GetPreviousEpoch.ref p mRef state)
    (hDisjStk : ∀ q, Within ((s0.reg 2#5).toNat - 112) 112 q →
      ¬Within fdBase.toNat (fdTextAlignedBytes p) q ∧ ¬Within c0Base.toNat 40 q ∧
      ¬Within c1Base.toNat 24 q ∧ ¬Within c2Base.toNat 20 q ∧ ¬Within c3Base.toNat 10 q)
    (hDisjOut : ∀ q, Within (s0.reg 11#5).toNat 8 q →
      ¬Within fdBase.toNat (fdTextAlignedBytes p) q ∧ ¬Within c0Base.toNat 40 q ∧
      ¬Within c1Base.toNat 24 q ∧ ¬Within c2Base.toNat 20 q ∧ ¬Within c3Base.toNat 10 q) :
    let prevEpoch := GetPreviousEpoch.ref p mRef state
    let finEpoch := GetFinalityDelay.finalizedEpoch p mRef state
    let delay := prevEpoch - finEpoch
    ∃ fcFdSail fcFdCpu evsFd,
      (∀ d mPost sPost evsPost,
        SailDWalk canRead d fcFdSail fcFdCpu mPost sPost evsPost →
        SailDWalk canRead (d + 1) m0 s0 mPost sPost (evsFd ++ evsPost)) ∧
      ScalarBoard fcFdSail ∧
      StateAgrees canRead fcFdSail fcFdCpu ∧
      fcFdCpu.pc = s0.reg 1#5 ∧
      fcFdCpu.reg 2#5 = s0.reg 2#5 ∧
      fcFdCpu.reg 10#5 = 0#64 ∧
      read64Mem fcFdCpu.mem (s0.reg 11#5) = BitVec.ofNat 64 delay ∧
      (∀ q, ¬Within (s0.reg 11#5).toNat 8 q →
        ¬Within ((s0.reg 2#5).toNat - 112) 112 q → fcFdCpu.mem q = s0.mem q) ∧
      (∀ r ∈ lp64dPreservedRegs, fcFdCpu.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)) ∧
      evsFd.length = (if 1 < GetCurrentEpoch.ref p mRef state then 57 else 56) ∧
      (∀ ev ∈ evsFd, ev.sp = s0.reg 2#5 ∨ ev.sp = s0.reg 2#5 - 48#64 ∨
        ev.sp = s0.reg 2#5 - 96#64 ∨ ev.sp = s0.reg 2#5 - 112#64) ∧
      evsFd.filterMap Event.target = [c0Base, c1Base, c3Base, c2Base] ∧
      ((evsFd.flatMap Event.accesses).filter fun da => !da.write) =
        [⟨false, BitVec.ofNat 64 state + 48#64, 8⟩,
         ⟨false, s0.reg 2#5 - 112#64, 8⟩,
         ⟨false, s0.reg 2#5 - 96#64, 8⟩,
         ⟨false, s0.reg 2#5 - 88#64, 8⟩,
         ⟨false, s0.reg 2#5 - 80#64, 8⟩,
         ⟨false, s0.reg 2#5 - 64#64, 8⟩,
         ⟨false, s0.reg 2#5 - 48#64, 8⟩,
         ⟨false, s0.reg 2#5 - 40#64, 8⟩,
         ⟨false, s0.reg 2#5 - 32#64, 8⟩,
         ⟨false, BitVec.ofNat 64 state + BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset p), 8⟩,
         ⟨false, s0.reg 2#5 - 16#64, 8⟩] ∧
      ((evsFd.flatMap Event.accesses).filter fun da => da.write) =
        [⟨true, s0.reg 2#5 - 16#64, 8⟩,
         ⟨true, s0.reg 2#5 - 48#64, 8⟩,
         ⟨true, s0.reg 2#5 - 40#64, 8⟩,
         ⟨true, s0.reg 2#5 - 64#64, 8⟩,
         ⟨true, s0.reg 2#5 - 96#64, 8⟩,
         ⟨true, s0.reg 2#5 - 112#64, 8⟩,
         ⟨true, s0.reg 2#5 - 88#64, 8⟩,
         ⟨true, s0.reg 2#5 - 80#64, 8⟩,
         ⟨true, s0.reg 2#5 - 32#64, 8⟩,
         ⟨true, s0.reg 11#5, 8⟩] := by
  intro prevEpoch finEpoch delay
  have hmin_pos : 0 < GetCurrentEpoch.beaconStateMinBytes p := by
    have := beaconStateMinBytes_ge56 p; omega
  have hs_lt : state < 2 ^ 64 := by unfold Fits at hs_fit; omega
  have hWinState : RAMWindow (BitVec.ofNat 64 state) (GetCurrentEpoch.beaconStateMinBytes p) := by
    have h1 := hStateCR (BitVec.ofNat 64 state) (by
      unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt]; omega)
    have hhi := hStateCR (BitVec.ofNat 64 (state + GetCurrentEpoch.beaconStateMinBytes p - 1)) (by
      unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := finOff_lt_2p64 p; unfold Fits at hs_fit; omega)]; omega)
    have w1 := hRamWin _ h1
    have w2 := hRamWin _ hhi
    unfold RAMWindow at w1 w2 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt] at w1 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := finOff_lt_2p64 p; unfold Fits at hs_fit; omega)] at w2
    omega
  have hStkWin : ∀ k, 8 ≤ k → k ≤ 112 → RAMWindow (s0.reg 2#5 - BitVec.ofNat 64 k) 8 :=
    fun k hk1 hk2 => stkWin8 hSp hk1 hk2
  have hStkAlign : ∀ k, k % 8 = 0 → k ≤ 112 → (s0.reg 2#5 - BitVec.ofNat 64 k).toNat % 8 = 0 :=
    fun k hk0 hk2 => stkAlign8 hSp16 hk0 (by omega)
  have hStkWithin : ∀ k, 8 ≤ k → k ≤ 112 → ∀ q, Within (s0.reg 2#5 - BitVec.ofNat 64 k).toNat 8 q →
      Within ((s0.reg 2#5).toNat - 112) 112 q := fun k hk1 hk2 q hq => by
    unfold Within at hq ⊢; rw [sp_sub_toNat (bound := 112) (by omega) hk2] at hq; omega
  have hSpanFd : ∀ d' off', off' + d' ≤ fdTextAlignedBytes p →
      canReadSpan canRead (fdBase + BitVec.ofNat 64 off') d' = true := fun d' off' hd => by
    apply canReadSpan_of; intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hCRFd (off' + j) (by omega)
  let codeFn := fdLinkedByte p hi0 lo0
  have hleMain := fdPresetBytes_size_le_aligned p
  have hWinFd_sub : RAMWindow fdBase (fdPresetBytes p).size := ⟨hWinFd.1, by have := hWinFd.2; omega⟩
  have hDisjFd_stk : ∀ k, 8 ≤ k → k ≤ 112 → ∀ i < (fdPresetBytes p).size, ∀ j < 8,
      fdBase + BitVec.ofNat 64 i ≠ (s0.reg 2#5 - BitVec.ofNat 64 k) + BitVec.ofNat 64 j :=
    fun k hk1 hk2 i hi => disj_code_of_within fdBase (fdPresetBytes p).size
      hWinFd_sub _ 8 (hStkWin k hk1 hk2)
      (fun q hq hfd => (hDisjStk q (hStkWithin k hk1 hk2 q hq)).1 (by unfold Within at hfd ⊢; have := hleMain; omega)) i hi
  have hDisjFd_out : ∀ i < (fdPresetBytes p).size, ∀ j < 8,
      fdBase + BitVec.ofNat 64 i ≠ s0.reg 11#5 + BitVec.ofNat 64 j :=
    disj_code_of_within fdBase (fdPresetBytes p).size hWinFd_sub _ 8 hOutWin
      (fun q hq hfd => (hDisjOut q hq).1 (by unfold Within at hfd ⊢; have := hleMain; omega))
  have h48_neg : (0xfd0#12 : BitVec 12).signExtend 64 = -48#64 := by decide
  have h48_add32 : ∀ sp : Addr, (sp - 48#64) + 32#64 = sp - 16#64 := bv_sub48_add32
  have h48_add16 : ∀ sp : Addr, (sp - 48#64) + 16#64 = sp - 32#64 := bv_sub48_add16
  have h48_add8 : ∀ sp : Addr, (sp - 48#64) + 8#64 = sp - 40#64 := bv_sub48_add8
  have h48_add48 : ∀ sp : Addr, (sp - 48#64) + 48#64 = sp := bv_sub48_add48
  let tmpAddr := s0.reg 2#5 - 32#64
  have hSp48_sub : (s0.reg 2#5 - 48#64).toNat = (s0.reg 2#5).toNat - 48 :=
    sp_sub_toNat (bound := 112) (by omega) (by decide)
  have hSp40_sub : (s0.reg 2#5 - 40#64).toNat = (s0.reg 2#5).toNat - 40 :=
    sp_sub_toNat (bound := 112) (by omega) (by decide)
  have hSp32_sub : tmpAddr.toNat = (s0.reg 2#5).toNat - 32 :=
    sp_sub_toNat (bound := 112) (by omega) (by decide)
  have hSp16_sub : (s0.reg 2#5 - 16#64).toNat = (s0.reg 2#5).toNat - 16 :=
    sp_sub_toNat (bound := 112) (by omega) (by decide)
  -- Step 0: +0x00 c.addi16sp sp, -48
  have hcw0 : (codeFn 1).append (codeFn 0) = 0x7179#16 := by
    dsimp only [codeFn]; simp [fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; cases p <;> decide
  have hexp0 : (executeSupported fInst0).run (setNextPC m0 (cpuAdvance s0 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0xfd0#12, .Regidx 2#5, .Regidx 2#5, .ADDI))))
        (setNextPC m0 (cpuAdvance s0 2).pc) := rfl
  have hexec0 : (executeSupported (.Make_instruction_I (.ITYPE (0xfd0#12, .Regidx 2#5, .Regidx 2#5, .ADDI)))).run
        (setNextPC m0 (cpuAdvance s0 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m0 (cpuAdvance s0 2).pc) 2#5 (s0.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64)) :=
    exec_ITYPE (setNextPC m0 (cpuAdvance s0 2).pc) s0 (hA0.regs.next _) 0xfd0#12 2#5 2#5 .ADDI
  obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_gpr m0 s0 hB0 hA0 fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn 0 (by cases p <;> decide) (by decide) hleMain
    hWinFd hAlignFd hSpanFd hCodeFd ((BitVec.add_zero fdBase).symm ▸ hPc0) 0x7179#16 hcw0 (by decide) fInst0
    (.Make_instruction_I (.ITYPE (0xfd0#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s0.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64)
    (fun _ => by cases p <;> decide) (dec_rvc_addi16sp_61 m0 hB0) hexp0 hexec0 rfl
  obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep s0 fInst0 := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance s0 2) 2#5 (s0.reg 2#5 + (0xfd0#12 : BitVec 12).signExtend 64) := hs1_val
  have hs1_pc : s1.pc = fdBase + 2#64 := by rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPc0]
  have hs1_sp : s1.reg 2#5 = s0.reg 2#5 - 48#64 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), h48_neg, ← BitVec.sub_eq_add_neg]
  have hs1_other : ∀ r : Reg, r ≠ 2#5 → s1.reg r = s0.reg r := fun r hr => by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def]; rfl
  have ha1' : StateAgrees canRead m1 s1 := hs1_val ▸ ha1
  -- Step 1: +0x02 c.sdsp ra, 32(sp)
  have hcw1 : (codeFn 3).append (codeFn 2) = 0xf006#16 := by
    dsimp only [codeFn]; simp [fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; cases p <;> decide
  have hexp1 : (executeSupported fInst1).run (setNextPC m1 (cpuAdvance s1 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (32#12, .Regidx 1#5, .Regidx 2#5, 8))))
        (setNextPC m1 (cpuAdvance s1 2).pc) := rfl
  have hsp1_32 : s1.reg 2#5 + (32#12 : BitVec 12).signExtend 64 = s0.reg 2#5 - 16#64 := by
    rw [hs1_sp, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, h48_add32]
  have hSeq1 : { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + (32#12 : BitVec 12).signExtend 64) (s1.reg 1#5) } =
      cpuStep s1 fInst1 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s1 fInst1
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, fInst1]
    rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl]; rfl
  obtain ⟨m2, hm2, hb2, ha2⟩ := step_rvc_store8 m1 s1 hb1 ha1' fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn 2 (by cases p <;> decide) (by decide) hleMain
    hWinFd hAlignFd hSpanFd (hs1_mem ▸ hCodeFd) hs1_pc 0xf006#16 hcw1 (by decide) fInst1 1#5 2#5 32#12
    (fun h => by omega) (dec_rvc_sdsp_ra32 m1 hb1) hexp1
    (hsp1_32 ▸ hStkWin 16 (by decide) (by decide))
    (hsp1_32 ▸ hStkAlign 16 (by decide) (by decide)) hSeq1
  obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 fInst1 := ⟨_, rfl⟩
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + (32#12 : BitVec 12).signExtend 64) (s1.reg 1#5) } :=
    hs2_val.trans hSeq1.symm
  have hs2_pc : s2.pc = fdBase + 4#64 := by rw [hs2_def, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_reg : ∀ r : Reg, s2.reg r = s1.reg r := fun r => by rw [hs2_def]; rfl
  have hs2_mem : s2.mem = store64Mem s0.mem (s0.reg 2#5 - 16#64) (s0.reg 1#5) := by
    rw [hs2_def, hs1_mem, hsp1_32, hs1_other 1#5 (by decide)]
  have ha2' : StateAgrees canRead m2 s2 := hs2_val ▸ ha2
  have hCode2_main : ∀ i < (fdPresetBytes p).size, s2.mem (fdBase + BitVec.ofNat 64 i) = codeFn i :=
    hs2_mem ▸ code_after_store64 s0.mem fdBase _ _ _ codeFn (hStkWin 16 (by decide) (by decide)) hCodeFd (hDisjFd_stk 16 (by decide) (by decide))
  -- Step 2: +0x04 c.sdsp a0, 0(sp)
  have hcw2 : (codeFn 5).append (codeFn 4) = 0xe02a#16 := by
    dsimp only [codeFn]; simp [fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; cases p <;> decide
  have hexp2 : (executeSupported fInst2).run (setNextPC m2 (cpuAdvance s2 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 10#5, .Regidx 2#5, 8))))
        (setNextPC m2 (cpuAdvance s2 2).pc) := rfl
  have hsp2_0 : s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s0.reg 2#5 - 48#64 := by
    rw [hs2_reg, hs1_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hSeq2 : { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64) (s2.reg 10#5) } =
      cpuStep s2 fInst2 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; rfl
  obtain ⟨m3, hm3, hb3, ha3⟩ := step_rvc_store8 m2 s2 hb2 ha2' fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn 4 (by cases p <;> decide) (by decide) hleMain
    hWinFd hAlignFd hSpanFd hCode2_main hs2_pc 0xe02a#16 hcw2 (by decide) fInst2 10#5 2#5 0#12
    (fun _ => by cases p <;> decide) (dec_rvc_sdsp_a0_0 m2 hb2) hexp2
    (hsp2_0 ▸ hStkWin 48 (by decide) (by decide))
    (hsp2_0 ▸ hStkAlign 48 (by decide) (by decide)) hSeq2
  obtain ⟨s3, hs3_val⟩ : ∃ s3, s3 = cpuStep s2 fInst2 := ⟨_, rfl⟩
  have hs3_def : s3 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64) (s2.reg 10#5) } :=
    hs3_val.trans hSeq2.symm
  have hs3_pc : s3.pc = fdBase + 6#64 := by rw [hs3_def, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
  have hs3_reg : ∀ r : Reg, s3.reg r = s1.reg r := fun r => by rw [hs3_def]; exact hs2_reg r
  have hs3_mem : s3.mem = store64Mem s2.mem (s0.reg 2#5 - 48#64) (BitVec.ofNat 64 state) := by
    rw [hs3_def, hsp2_0, hs2_reg 10#5, hs1_other 10#5 (by decide), hA0_eq]
  have ha3' : StateAgrees canRead m3 s3 := hs3_val ▸ ha3
  have hCode3_main : ∀ i < (fdPresetBytes p).size, s3.mem (fdBase + BitVec.ofNat 64 i) = codeFn i :=
    hs3_mem ▸ code_after_store64 s2.mem fdBase _ _ _ codeFn (hStkWin 48 (by decide) (by decide)) hCode2_main (hDisjFd_stk 48 (by decide) (by decide))
  -- Step 3: +0x06 c.sdsp a1, 8(sp)
  have hcw3 : (codeFn 7).append (codeFn 6) = 0xe42e#16 := by
    dsimp only [codeFn]; simp [fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; cases p <;> decide
  have hexp3 : (executeSupported fInst3).run (setNextPC m3 (cpuAdvance s3 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (8#12, .Regidx 11#5, .Regidx 2#5, 8))))
        (setNextPC m3 (cpuAdvance s3 2).pc) := rfl
  have hsp3_8 : s3.reg 2#5 + (8#12 : BitVec 12).signExtend 64 = s0.reg 2#5 - 40#64 := by
    rw [hs3_reg, hs1_sp, show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, h48_add8]
  have hSeq3 : { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 2#5 + (8#12 : BitVec 12).signExtend 64) (s3.reg 11#5) } =
      cpuStep s3 fInst3 := by
    rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl]; rfl
  obtain ⟨m4, hm4, hb4, ha4⟩ := step_rvc_store8 m3 s3 hb3 ha3' fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn 6 (by cases p <;> decide) (by decide) hleMain
    hWinFd hAlignFd hSpanFd hCode3_main hs3_pc 0xe42e#16 hcw3 (by decide) fInst3 11#5 2#5 8#12
    (fun h => by omega) (dec_rvc_sdsp_a1_8 m3 hb3) hexp3
    (hsp3_8 ▸ hStkWin 40 (by decide) (by decide))
    (hsp3_8 ▸ hStkAlign 40 (by decide) (by decide)) hSeq3
  obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = cpuStep s3 fInst3 := ⟨_, rfl⟩
  have hs4_def : s4 = { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 2#5 + (8#12 : BitVec 12).signExtend 64) (s3.reg 11#5) } :=
    hs4_val.trans hSeq3.symm
  have hs4_pc : s4.pc = fdBase + 8#64 := by rw [hs4_def, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
  have hs4_reg : ∀ r : Reg, s4.reg r = s1.reg r := fun r => by rw [hs4_def]; exact hs3_reg r
  have hs4_mem : s4.mem = store64Mem s3.mem (s0.reg 2#5 - 40#64) (s0.reg 11#5) := by
    rw [hs4_def, hsp3_8, hs3_reg 11#5, hs1_other 11#5 (by decide)]
  have ha4' : StateAgrees canRead m4 s4 := hs4_val ▸ ha4
  have hCode4_main : ∀ i < (fdPresetBytes p).size, s4.mem (fdBase + BitVec.ofNat 64 i) = codeFn i :=
    hs4_mem ▸ code_after_store64 s3.mem fdBase _ _ _ codeFn (hStkWin 40 (by decide) (by decide)) hCode3_main (hDisjFd_stk 40 (by decide) (by decide))
  -- Step 4: +0x08 c.addi4spn a1, sp, 16
  have hcw4 : (codeFn 9).append (codeFn 8) = 0x080c#16 := by
    dsimp only [codeFn]; simp [fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; cases p <;> decide
  have hexp4 : (executeSupported fInst4).run (setNextPC m4 (cpuAdvance s4 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (16#12, .Regidx 2#5, .Regidx 11#5, .ADDI))))
        (setNextPC m4 (cpuAdvance s4 2).pc) := rfl
  have hexec4 : (executeSupported (.Make_instruction_I (.ITYPE (16#12, .Regidx 2#5, .Regidx 11#5, .ADDI)))).run
        (setNextPC m4 (cpuAdvance s4 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m4 (cpuAdvance s4 2).pc) 11#5 (s4.reg 2#5 + (16#12 : BitVec 12).signExtend 64)) :=
    exec_ITYPE (setNextPC m4 (cpuAdvance s4 2).pc) s4 (ha4'.regs.next _) 16#12 2#5 11#5 .ADDI
  have hSeq4 : cpuPut (cpuAdvance s4 2) 11#5 (s4.reg 2#5 + (16#12 : BitVec 12).signExtend 64) = cpuStep s4 fInst4 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s4 fInst4
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, fInst4]
    rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl]
  obtain ⟨m5, hm5, hb5, ha5⟩ := step_rvc_gpr m4 s4 hb4 ha4' fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn 8 (by cases p <;> decide) (by decide) hleMain
    hWinFd hAlignFd hSpanFd hCode4_main hs4_pc 0x080c#16 hcw4 (by decide) fInst4
    (.Make_instruction_I (.ITYPE (16#12, .Regidx 2#5, .Regidx 11#5, .ADDI))) 11#5
    (s4.reg 2#5 + (16#12 : BitVec 12).signExtend 64)
    (fun _ => by cases p <;> decide) (dec_rvc_addi4spn_a1_16 m4 hb4) hexp4 hexec4 hSeq4
  obtain ⟨s5, hs5_val⟩ : ∃ s5, s5 = cpuStep s4 fInst4 := ⟨_, rfl⟩
  have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 11#5 (s4.reg 2#5 + (16#12 : BitVec 12).signExtend 64) :=
    hs5_val.trans hSeq4.symm
  have hs5_pc : s5.pc = fdBase + 10#64 := by rw [hs5_def, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
  have hs5_sp : s5.reg 2#5 = s0.reg 2#5 - 48#64 := by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_reg, hs1_sp]
  have hs5_a1 : s5.reg 11#5 = tmpAddr := by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs4_reg, hs1_sp,
      show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, h48_add16]
  have hs5_other : ∀ r : Reg, r ≠ 11#5 → s5.reg r = s4.reg r := fun r hr => by
    rw [hs5_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_def]; rfl
  have ha5' : StateAgrees canRead m5 s5 := hs5_val ▸ ha5
  have hCode5_main : ∀ i < (fdPresetBytes p).size, s5.mem (fdBase + BitVec.ofNat 64 i) = codeFn i :=
    hs5_mem ▸ hCode4_main
  -- Steps 5, 6: +0x0a auipc + jalr to c0Base
  obtain ⟨m6, m7, hm6, hb6, ha6, hm7, hb7, ha7, hs7_pc, hs7_ra, hs7_other, hs7_mem⟩ :=
    step_base_auipc_jalr m5 s5 hb5 ha5' fdBase (fdPresetBytes p).size (fdTextAlignedBytes p) codeFn 10
      (by cases p <;> decide) (by decide) hleMain hWinFd hAlignFd hSpanFd hCode5_main hs5_pc hi0 lo0 c0Base
      (by dsimp only [codeFn, fdLinkedByte]; simp [_root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.auipcWord, auipcWord])
      (by dsimp only [codeFn, fdLinkedByte]; simp [_root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.auipcWord, auipcWord])
      (by dsimp only [codeFn, fdLinkedByte]; simp [_root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.auipcWord, auipcWord])
      (by dsimp only [codeFn, fdLinkedByte]; simp [_root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.auipcWord, auipcWord])
      (by dsimp only [codeFn, fdLinkedByte]; simp [_root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.jalrWord, jalrWord])
      (by dsimp only [codeFn, fdLinkedByte]; simp [_root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.jalrWord, jalrWord])
      (by dsimp only [codeFn, fdLinkedByte]; simp [_root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.jalrWord, jalrWord])
      (by dsimp only [codeFn, fdLinkedByte]; simp [_root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.jalrWord, jalrWord])
      hReach0 hAlign0
  obtain ⟨s6, hs6_val⟩ : ∃ s6, s6 = cpuStep s5 (fInst5 hi0) := ⟨_, rfl⟩
  have ha6' : StateAgrees canRead m6 s6 := hs6_val ▸ ha6
  obtain ⟨s7, hs7_val⟩ : ∃ s7, s7 = cpuStep s6 (fInst6 lo0) := ⟨_, rfl⟩
  have hs7_pc' : s7.pc = c0Base := hs7_val ▸ hs6_val ▸ hs7_pc
  have hs7_ra' : s7.reg 1#5 = fdBase + 18#64 := hs7_val ▸ hs6_val ▸ hs7_ra
  have hs7_sp : s7.reg 2#5 = s0.reg 2#5 - 48#64 := (hs7_val ▸ hs6_val ▸ hs7_other 2#5 (by decide)).trans hs5_sp
  have hs7_a0 : s7.reg 10#5 = BitVec.ofNat 64 state :=
    (hs7_val ▸ hs6_val ▸ hs7_other 10#5 (by decide)).trans ((hs5_other 10#5 (by decide)).trans ((hs4_reg 10#5).trans ((hs1_other 10#5 (by decide)).trans hA0_eq)))
  have hs7_a1 : s7.reg 11#5 = tmpAddr := (hs7_val ▸ hs6_val ▸ hs7_other 11#5 (by decide)).trans hs5_a1
  have hs7_mem' : s7.mem = s4.mem := (hs7_val ▸ hs6_val ▸ hs7_mem).trans hs5_mem
  have ha7' : StateAgrees canRead m7 s7 := hs7_val ▸ hs6_val ▸ ha7
  have hs6_def' : s6 = cpuPut (cpuAdvance s5 4) 1#5 (s5.pc + (hi0 +++ 0#12).signExtend 64) := hs6_val
  have hs6_sp : s6.reg 2#5 = s0.reg 2#5 - 48#64 := by
    rw [hs6_def', cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs5_sp]
  have hs6_ra : s6.reg 1#5 = fdBase + 10#64 + hi0.signExtend 64 <<< 12 := by
    rw [hs6_def', cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs5_pc, signExtend_auipc_shift]
  have hs7_mem_unchanged : ∀ q, ¬Within ((s0.reg 2#5).toNat - 112) 112 q → s7.mem q = s0.mem q := fun q hns => by
    have hnw40 : ¬Within (s0.reg 2#5 - 40#64).toNat 8 q := fun hw => hns (hStkWithin 40 (by decide) (by decide) q hw)
    have hnw48 : ¬Within (s0.reg 2#5 - 48#64).toNat 8 q := fun hw => hns (hStkWithin 48 (by decide) (by decide) q hw)
    have hnw16 : ¬Within (s0.reg 2#5 - 16#64).toNat 8 q := fun hw => hns (hStkWithin 16 (by decide) (by decide) q hw)
    rw [hs7_mem', hs4_mem, memWrite64_outside_addr _ _ _ (hStkWin 40 (by decide) (by decide)).noWrap q hnw40,
      hs3_mem, memWrite64_outside_addr _ _ _ (hStkWin 48 (by decide) (by decide)).noWrap q hnw48,
      hs2_mem, memWrite64_outside_addr _ _ _ (hStkWin 16 (by decide) (by decide)).noWrap q hnw16]
  have hs7_code0 : ∀ i < 40, s7.mem (c0Base + BitVec.ofNat 64 i) =
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    have hc0 : Within c0Base.toNat 40 (c0Base + BitVec.ofNat 64 i) := by
      unfold Within; have := hWin0.noWrap; rw [addr_add_toNat (by omega)]; omega
    rw [hs7_mem_unchanged _ (hProps0 _ hc0).2.1]; exact hCode0 i hi
  have hs7_code1 : ∀ i < 22, s7.mem (c1Base + BitVec.ofNat 64 i) =
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i := fun i hi => by
    have hc1 : Within c1Base.toNat 24 (c1Base + BitVec.ofNat 64 i) := by
      unfold Within; have := hWin1.noWrap; rw [addr_add_toNat (by omega)]; omega
    rw [hs7_mem_unchanged _ (hProps1 _ hc1).2.1]; exact hCode1 i hi
  have hs7_code3 : ∀ i < 10, s7.mem (c3Base + BitVec.ofNat 64 i) = (CompBytes p)[i]!.toBitVec := fun i hi => by
    have hc3 : Within c3Base.toNat 10 (c3Base + BitVec.ofNat 64 i) := by
      unfold Within; have := hWin3.noWrap; rw [addr_add_toNat (by omega)]; omega
    rw [hs7_mem_unchanged _ (hProps3 _ hc3).2.1]; exact hCode3 i hi
  have hs7_code2 : ∀ i < 20, s7.mem (c2Base + BitVec.ofNat 64 i) =
      _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i := fun i hi => by
    have hc2 : Within c2Base.toNat 20 (c2Base + BitVec.ofNat 64 i) := by
      unfold Within; have := hWin2.noWrap; rw [addr_add_toNat (by omega)]; omega
    rw [hs7_mem_unchanged _ (hProps2 _ hc2).2.1]; exact hCode2 i hi
  have hs7_state : ∀ q, Within state (GetCurrentEpoch.beaconStateMinBytes p) q → s7.mem q = mRef q :=
    fun q hq => (hs7_mem_unchanged q (fun hst => hStateDisjStk q hst hq)).trans (hStateEq q hq)
  have hGetCur7 : GetCurrentEpoch.ref p s7.mem state = GetCurrentEpoch.ref p mRef state := by
    have hmin := beaconStateMinBytes_ge56 p
    have hsame : ∀ k < 8, s7.mem (BitVec.ofNat 64 (state + 48 + k)) = mRef (BitVec.ofNat 64 (state + 48 + k)) :=
      fun k hk => hs7_state _ (by unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := finOff_lt_2p64 p; unfold Fits at hs_fit; omega)]; omega)
    have hu := u64At_of_sameBytes s7.mem mRef (state + 48) hsame
    simp only [GetCurrentEpoch.ref, GetCurrentEpoch.stateAt, GetCurrentEpoch.beaconStateSlotOffset, hu]
  have hGetPrev7 : GetPreviousEpoch.ref p s7.mem state = GetPreviousEpoch.ref p mRef state := by
    rw [GetPreviousEpoch.ref_eq_saturatingSub, GetPreviousEpoch.ref_eq_saturatingSub, hGetCur7]
  have hRa7_2 : (s7.reg 1#5).toNat % 2 = 0 := by
    rw [hs7_ra']; have := hWinFd.noWrap; rw [addr_add_toNat (by cases p <;> simp [fdTextAlignedBytes, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.textAlignedBytes] at *; all_goals omega)]; omega
  have hSpC0 : 0x80000000 + 64 ≤ (s7.reg 2#5).toNat ∧ (s7.reg 2#5).toNat ≤ 0x100000000 := by
    rw [hs7_sp, hSp48_sub]; omega
  have hSp16C0 : (s7.reg 2#5).toNat % 16 = 0 := by
    rw [hs7_sp, hSp48_sub]; omega
  have hSpCRC0 : ∀ q, (s7.reg 2#5).toNat - 64 ≤ q → q < (s7.reg 2#5).toNat → canRead (addr q) 1 = true := by
    intro q hq1 hq2; rw [hs7_sp, hSp48_sub] at hq1 hq2; exact hSpCR q (by omega) (by omega)
  have hmin56 := beaconStateMinBytes_ge56 p
  have h48_lt : state + 48 < 2 ^ 64 := by unfold Fits at hs_fit; omega
  have h56_lt : state + 56 ≤ 2 ^ 64 := by unfold Fits at hs_fit; omega
  have hSlotWin : RAMWindow (s7.reg 10#5 + 48#64) 8 := by
    rw [hs7_a0, show BitVec.ofNat 64 state + 48#64 = BitVec.ofNat 64 (state + 48) from by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64), Nat.mod_eq_of_lt h48_lt]]
    unfold RAMWindow at hWinState ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt] at hWinState
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h48_lt]; omega
  have hSlotAlign : (s7.reg 10#5 + 48#64).toNat % 8 = 0 := by
    rw [hs7_a0, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64), Nat.mod_eq_of_lt h48_lt]
    omega
  have hSlotCR : canReadSpan canRead (s7.reg 10#5 + 48#64) 8 = true := by
    apply canReadSpan_of; intro j hj; apply hStateCR
    rw [hs7_a0]; unfold Within
    have hadd : (BitVec.ofNat 64 state + 48#64 + BitVec.ofNat 64 j).toNat = state + 48 + j := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
        Nat.mod_eq_of_lt h48_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hadd]; omega
  have hSlotDisjStk : ∀ q, Within ((s7.reg 2#5).toNat - 64) 64 q → ¬Within (s7.reg 10#5 + 48#64).toNat 8 q := by
    intro q hq hw; rw [hs7_sp, hSp48_sub] at hq
    apply hStateDisjStk q (by unfold Within at hq ⊢; omega)
    rw [hs7_a0] at hw; unfold Within at hw ⊢
    have hadd : (BitVec.ofNat 64 state + 48#64).toNat = state + 48 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64), Nat.mod_eq_of_lt h48_lt]
    rw [hadd] at hw; omega
  have hTmpWin : RAMWindow (s7.reg 11#5) 8 := hs7_a1.symm ▸ hStkWin 32 (by decide) (by decide)
  have hTmpAlign : (s7.reg 11#5).toNat % 8 = 0 := hs7_a1.symm ▸ hStkAlign 32 (by decide) (by decide)
  have hTmpDisjStk : ∀ q, Within ((s7.reg 2#5).toNat - 64) 64 q → ¬Within (s7.reg 11#5).toNat 8 q := by
    intro q hq hw; rw [hs7_sp, hSp48_sub] at hq; rw [hs7_a1] at hw
    unfold Within at hq hw; rw [hSp32_sub] at hw; omega
  have hDisjStkC0 : ∀ q, Within ((s7.reg 2#5).toNat - 64) 64 q →
      ¬Within c0Base.toNat 40 q ∧ ¬Within c1Base.toNat 24 q ∧
      ¬Within c2Base.toNat 20 q ∧ ¬Within c3Base.toNat 10 q := by
    intro q hq; rw [hs7_sp, hSp48_sub] at hq
    have hst : Within ((s0.reg 2#5).toNat - 112) 112 q := by unfold Within at hq ⊢; omega
    exact ⟨(hDisjStk q hst).2.1, (hDisjStk q hst).2.2.1, (hDisjStk q hst).2.2.2.1, (hDisjStk q hst).2.2.2.2⟩
  have hDisjTmpC0 : ∀ q, Within (s7.reg 11#5).toNat 8 q →
      ¬Within c0Base.toNat 40 q ∧ ¬Within c1Base.toNat 24 q ∧
      ¬Within c2Base.toNat 20 q ∧ ¬Within c3Base.toNat 10 q := by
    intro q hw; rw [hs7_a1] at hw
    have hst := hStkWithin 32 (by decide) (by decide) q hw
    exact ⟨(hDisjStk q hst).2.1, (hDisjStk q hst).2.2.1, (hDisjStk q hst).2.2.2.1, (hDisjStk q hst).2.2.2.2⟩
  obtain ⟨fc0Sail, fc0Cpu, evsC0, hWalkPrev, hLiftC0, hfc0_b, hfc0_a, hfc0_pc, hfc0_sp, _hfc0_a0, hLenC0, hSpC0_ev, hTgtC0, hRdC0, hWrC0⟩ :=
    c0_run m7 s7 p c0Base c1Base c2Base c3Base hi1 hi2 hi3 lo1 lo2 lo3 hb7 ha7'
      hWin0 hAlign0 hCR0 hs7_code0 hReach1 hReach2 hReach3
      hWin1 hAlign1 hCR1 hs7_code1 hWin3 hAlign3 hCR3 hs7_code3 hWin2 hAlign2 hCR2 hs7_code2
      hs7_pc' hRa7_2 hSpC0 hSp16C0 hSpCRC0 hSlotWin hSlotAlign hSlotCR hSlotDisjStk
      hTmpWin hTmpAlign hTmpDisjStk hDisjStkC0 hDisjTmpC0
  -- Instantiate lantern_get_previous_epoch.equal on eC0
  let c0Args : GetPreviousEpoch.Args := ⟨p, state, tmpAddr.toNat⟩
  let eC0 : Env :=
    { sail := m7
      cpu := s7
      base := c0Base
      textBytes := _root_.Lantern.Models.RISCV64.lantern_get_previous_epoch.bytes0.size
      entryOffset := 0
      bound := 64
      calleeName := calleeName
      view := StateAgrees canRead m7 s7
      board := ScalarBoard m7
      imageRead := ∀ q, Within c0Base.toNat _root_.Lantern.Models.RISCV64.lantern_get_previous_epoch.bytes0.size q → canRead q 1 = true
      placed := RAMWindow c0Base 40 ∧ c0Base.toNat % 4 = 0 ∧
        ∀ i < _root_.Lantern.Models.RISCV64.lantern_get_previous_epoch.bytes0.size,
          s7.mem (c0Base + BitVec.ofNat 64 i) =
            _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte hi1 lo1 hi2 lo2 i
      canRead := canRead
      canWrite := canWrite
      execRun := _root_.Lantern.RISCV64.lantern_get_previous_epoch.SailDWalk canRead 0 }
  have hc0Ent : GetPreviousEpoch.spec.entry s7.mem c0Args := by
    change GetPreviousEpoch.spec.entry s7.mem ⟨p, state, tmpAddr.toNat⟩
    refine ⟨hs_align, hs_fit, ?_, ?_, ?_⟩
    · dsimp only; rw [hSp32_sub]; omega
    · unfold Fits; dsimp only; rw [hSp32_sub]; omega
    · unfold Apart; dsimp only; rw [hSp32_sub]
      exact Classical.byContradiction fun hnot => by
        have h1 : ¬(tmpAddr.toNat + 8 ≤ state) := fun h => hnot (Or.inl (hSp32_sub ▸ h))
        have h2 : ¬(state + GetCurrentEpoch.beaconStateMinBytes p ≤ tmpAddr.toNat) := fun h => hnot (Or.inr (hSp32_sub ▸ h))
        have hbad : ∃ q : Address, Within tmpAddr.toNat 8 q ∧ Within state (GetCurrentEpoch.beaconStateMinBytes p) q := by
          by_cases hle' : tmpAddr.toNat ≤ state
          · refine ⟨addr state, ?_, ?_⟩
            · unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt]; omega
            · unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt]; omega
          · refine ⟨tmpAddr, ?_, ?_⟩
            · unfold Within; omega
            · unfold Within; omega
        rcases hbad with ⟨q, hq1, hq2⟩
        exact hStateDisjStk q (hStkWithin 32 (by decide) (by decide) q hq1) hq2
  have hC0Placed : eC0.placed := ⟨hWin0, hAlign0, hs7_code0⟩
  have hC3Len : (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p).size = 10 := by cases p <;> rfl
  have hc0Preset : _root_.Lantern.RISCV64.lantern_get_previous_epoch.HasCalleePreset eC0 p := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, hRamWin, rfl, c1Base, c2Base, c3Base, hi1, hi2, hi3, lo1, lo2, lo3, rfl,
      hName1, hName2, hName3, hReach1, hReach2, hReach3, rfl, hWin1, hAlign1, hCR1, ?_, ?_,
      hWin3, hAlign3, hCR3, ?_, ?_, hWin2, hAlign2, hCR2, ?_, ?_⟩
    · intro q hq; have hp1 := hProps1 q hq
      refine ⟨hp1.1, fun hst => hp1.2.1 (by
        unfold stack at hst; dsimp only [eC0] at hst; rw [show (2 : Reg) = 2#5 from rfl, hs7_sp, hSp48_sub] at hst
        unfold Within; omega),
        fun him => hp1.2.2.2.1 (by unfold image at him; dsimp only [eC0] at him; exact him),
        hp1.2.2.2.2⟩
    · intro i hi; exact hs7_code1 i hi
    · intro q hq; have hp3 := hProps3 q hq
      refine ⟨hp3.1, fun hst => hp3.2.1 (by
        unfold stack at hst; dsimp only [eC0] at hst; rw [show (2 : Reg) = 2#5 from rfl, hs7_sp, hSp48_sub] at hst
        unfold Within; omega),
        fun him => hp3.2.2.2.1 (by unfold image at him; dsimp only [eC0] at him; exact him),
        hp3.2.2.2.2.1, hp3.2.2.2.2.2⟩
    · intro i hi; exact hs7_code3 i (hC3Len ▸ hi)
    · intro q hq; have hp2 := hProps2 q hq
      refine ⟨hp2.1, fun hst => hp2.2.1 (by
        unfold stack at hst; dsimp only [eC0] at hst; rw [show (2 : Reg) = 2#5 from rfl, hs7_sp, hSp48_sub] at hst
        unfold Within; omega),
        fun him => hp2.2.2.2.1 (by unfold image at him; dsimp only [eC0] at him; exact him),
        hp2.2.2.2.2⟩
    · intro i hi; exact hs7_code2 i hi
  have hc0Adm : _root_.Lantern.RISCV64.lantern_get_previous_epoch.machine.admissible eC0 s7.mem c0Args := by
    refine ⟨⟨⟨p, hc0Preset⟩, ?_⟩, hc0Preset⟩
    exact
      { board := hb7
        view := ha7'
        placed := hC0Placed
        imageRead := fun q hq => by
          unfold Within at hq
          have h40 : _root_.Lantern.Models.RISCV64.lantern_get_previous_epoch.bytes0.size = 40 := rfl
          rw [h40] at hq
          have hw := hWin0.noWrap
          have hqeq : q = c0Base + BitVec.ofNat 64 (q.toNat - c0Base.toNat) := by
            apply BitVec.eq_of_toNat_eq; rw [addr_add_toNat (by omega)]; omega
          rw [hqeq]; exact hCR0 (q.toNat - c0Base.toNat) (by omega)
        memory := fun _ => rfl
        pc := by dsimp only [eC0]; rw [hs7_pc']; exact (BitVec.add_zero _).symm
        argCount := by simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.argsList, List.length_cons, List.length_nil]; decide
        argRegs := fun i hi => by
          simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.argsList, List.length_cons, List.length_nil] at hi ⊢
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · change s7.reg 10#5 = BitVec.ofNat 64 state; exact hs7_a0
          · change s7.reg 11#5 = BitVec.ofNat 64 c0Args.out; dsimp only [c0Args]; rw [hs7_a1, BitVec.ofNat_toNat]; rfl
        argFit := fun x hx => by
          simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hs_lt
          · exact tmpAddr.isLt
        spAligned := hSp16C0
        stackBound := rfl
        stackRAM := hSpC0
        raEven := hRa7_2
        stackApart := fun q hst => by
          unfold stack at hst; dsimp only [eC0] at hst
          rw [show (2 : Reg) = 2#5 from rfl, hs7_sp, hSp48_sub] at hst
          have hst_e : Within ((s0.reg 2#5).toNat - 112) 112 q := by unfold Within; omega
          refine ⟨fun him => (hProps0 q (by unfold image Within at him; dsimp only [eC0] at him; exact him)).2.1 hst_e,
            fun hr => hStateDisjStk q hst_e hr,
            fun hw => by change Within tmpAddr.toNat 8 q at hw; unfold Within at hw; rw [hSp32_sub] at hw; omega⟩
        dataApart := fun q hw him => by
          have hst_e := hStkWithin 32 (by decide) (by decide) q hw
          exact (hProps0 q (by unfold image Within at him; dsimp only [eC0] at him; exact him)).2.1 hst_e
        stackPerm := fun q hst => by
          unfold stack at hst; dsimp only [eC0] at hst
          rw [show (2 : Reg) = 2#5 from rfl, hs7_sp, hSp48_sub] at hst
          have hst_e : Within ((s0.reg 2#5).toNat - 112) 112 q := by unfold Within; omega
          have hcr := hSpCR q.toNat hst_e.1 (by omega)
          have haddr : addr q.toNat = q := by apply BitVec.eq_of_toNat_eq; simp [addr]
          rw [haddr] at hcr
          exact ⟨hcr, hSpCW q hst_e⟩
        readPerm := fun q hr => hStateCR q hr
        writePerm := fun q hw => by
          change Within tmpAddr.toNat 8 q at hw; unfold Within at hw; rw [hSp32_sub] at hw
          have hcr := hSpCR q.toNat (by omega) (by omega)
          have haddr : addr q.toNat = q := by apply BitVec.eq_of_toNat_eq; simp [addr]
          rw [haddr] at hcr
          exact ⟨hcr, hSpCW q (by unfold Within; omega)⟩ }
  obtain ⟨_, hForallC0⟩ := _root_.Lantern.RISCV64.lantern_get_previous_epoch.equal eC0 s7.mem c0Args hc0Ent hc0Adm
  obtain ⟨hc0Guar, hc0Ret⟩ := hForallC0 ⟨fc0Sail, fc0Cpu⟩
    (_root_.Lantern.Proofs.RISCV64.Contract.project eC0 fc0Cpu evsC0) ⟨evsC0, hWalkPrev, rfl⟩
  have hfc0_pc' : fc0Cpu.pc = fdBase + 18#64 := hfc0_pc.trans hs7_ra'
  have hfc0_sp' : fc0Cpu.reg 2#5 = s0.reg 2#5 - 48#64 := hfc0_sp.trans hs7_sp
  have hPrevLt : prevEpoch < 2 ^ 64 := GetPreviousEpoch.ref_lt p mRef state
  have hfc0_tmp : read64Mem fc0Cpu.mem tmpAddr = BitVec.ofNat 64 prevEpoch := by
    have hres := hc0Guar.result.2
    change HoldsU64 fc0Cpu.mem tmpAddr.toNat (GetPreviousEpoch.ref p s7.mem state) at hres
    rw [hGetPrev7] at hres
    have hfit_tmp : Fits tmpAddr.toNat 8 := by unfold Fits; rw [hSp32_sub]; omega
    rw [show tmpAddr = addr tmpAddr.toNat from by apply BitVec.eq_of_toNat_eq; simp [addr]]
    rw [Mem.read64Mem_eq_ofNat_u64At fc0Cpu.mem tmpAddr.toNat hfit_tmp, hres.2]
  have hfc0_out_tmp_stk : ∀ q, ¬Within tmpAddr.toNat 8 q →
      ¬((s0.reg 2#5).toNat - 112 ≤ q.toNat ∧ q.toNat < (s0.reg 2#5).toNat - 48) →
      fc0Cpu.mem q = s7.mem q := fun q hnt hns =>
    hc0Guar.unchanged q hnt (fun h => h) (fun hst => hns (by
      change stack eC0 q at hst
      unfold stack at hst; dsimp only [eC0] at hst
      rw [show (2 : Reg) = 2#5 from rfl, hs7_sp, hSp48_sub] at hst; exact hst))
  have hfc0_sp48 : read64Mem fc0Cpu.mem (fc0Cpu.reg 2#5) = BitVec.ofNat 64 state := by
    rw [hfc0_sp']
    have hsame : ∀ j < 8, fc0Cpu.mem ((s0.reg 2#5 - 48#64) + BitVec.ofNat 64 j) =
        s7.mem ((s0.reg 2#5 - 48#64) + BitVec.ofNat 64 j) := fun j hj =>
      hfc0_out_tmp_stk _ (disj_win8_of_apart tmpAddr _ (hStkWin 32 (by decide) (by decide)) (hStkWin 48 (by decide) (by decide))
        (by right; rw [hSp48_sub, hSp32_sub]; omega) j hj)
        (by have := (hStkWin 48 (by decide) (by decide)).noWrap; rw [addr_add_toNat (by omega), hSp48_sub]; omega)
    have hr64 : read64Mem fc0Cpu.mem (s0.reg 2#5 - 48#64) = read64Mem s7.mem (s0.reg 2#5 - 48#64) := by
      have h0 : fc0Cpu.mem (s0.reg 2#5 - 48#64) = s7.mem (s0.reg 2#5 - 48#64) := by simpa using hsame 0 (by decide)
      simp only [read64Mem, h0, hsame 1 (by decide), hsame 2 (by decide), hsame 3 (by decide),
        hsame 4 (by decide), hsame 5 (by decide), hsame 6 (by decide), hsame 7 (by decide)]
    rw [hr64, hs7_mem', hs4_mem,
      read64Mem_outside _ _ _ (hStkWin 40 (by decide) (by decide)).noWrap _
        (disj_win8_of_apart (s0.reg 2#5 - 40#64) _ (hStkWin 40 (by decide) (by decide)) (hStkWin 48 (by decide) (by decide))
          (by right; rw [hSp48_sub, hSp40_sub]; omega)),
      hs3_mem, read64Mem_store64Mem_self _ _ _ (hStkWin 48 (by decide) (by decide))]
  have hfc0_sp40 : read64Mem fc0Cpu.mem (fc0Cpu.reg 2#5 + 8#64) = s0.reg 11#5 := by
    rw [hfc0_sp', h48_add8]
    have hsame : ∀ j < 8, fc0Cpu.mem ((s0.reg 2#5 - 40#64) + BitVec.ofNat 64 j) =
        s7.mem ((s0.reg 2#5 - 40#64) + BitVec.ofNat 64 j) := fun j hj =>
      hfc0_out_tmp_stk _ (disj_win8_of_apart tmpAddr _ (hStkWin 32 (by decide) (by decide)) (hStkWin 40 (by decide) (by decide))
        (by right; rw [hSp40_sub, hSp32_sub]; omega) j hj)
        (by have := (hStkWin 40 (by decide) (by decide)).noWrap; rw [addr_add_toNat (by omega), hSp40_sub]; omega)
    have hr64 : read64Mem fc0Cpu.mem (s0.reg 2#5 - 40#64) = read64Mem s7.mem (s0.reg 2#5 - 40#64) := by
      have h0 : fc0Cpu.mem (s0.reg 2#5 - 40#64) = s7.mem (s0.reg 2#5 - 40#64) := by simpa using hsame 0 (by decide)
      simp only [read64Mem, h0, hsame 1 (by decide), hsame 2 (by decide), hsame 3 (by decide),
        hsame 4 (by decide), hsame 5 (by decide), hsame 6 (by decide), hsame 7 (by decide)]
    rw [hr64, hs7_mem', hs4_mem, read64Mem_store64Mem_self _ _ _ (hStkWin 40 (by decide) (by decide))]
  have hfc0_sp16 : read64Mem fc0Cpu.mem (s0.reg 2#5 - 16#64) = s0.reg 1#5 := by
    have hsame : ∀ j < 8, fc0Cpu.mem ((s0.reg 2#5 - 16#64) + BitVec.ofNat 64 j) =
        s7.mem ((s0.reg 2#5 - 16#64) + BitVec.ofNat 64 j) := fun j hj =>
      hfc0_out_tmp_stk _ (disj_win8_of_apart tmpAddr _ (hStkWin 32 (by decide) (by decide)) (hStkWin 16 (by decide) (by decide))
        (by left; rw [hSp16_sub, hSp32_sub]; omega) j hj)
        (by have := (hStkWin 16 (by decide) (by decide)).noWrap; rw [addr_add_toNat (by omega), hSp16_sub]; omega)
    have hr64 : read64Mem fc0Cpu.mem (s0.reg 2#5 - 16#64) = read64Mem s7.mem (s0.reg 2#5 - 16#64) := by
      have h0 : fc0Cpu.mem (s0.reg 2#5 - 16#64) = s7.mem (s0.reg 2#5 - 16#64) := by simpa using hsame 0 (by decide)
      simp only [read64Mem, h0, hsame 1 (by decide), hsame 2 (by decide), hsame 3 (by decide),
        hsame 4 (by decide), hsame 5 (by decide), hsame 6 (by decide), hsame 7 (by decide)]
    rw [hr64, hs7_mem', hs4_mem,
      read64Mem_outside _ _ _ (hStkWin 40 (by decide) (by decide)).noWrap _
        (disj_win8_of_apart (s0.reg 2#5 - 40#64) _ (hStkWin 40 (by decide) (by decide)) (hStkWin 16 (by decide) (by decide))
          (by left; rw [hSp40_sub, hSp16_sub]; omega)),
      hs3_mem,
      read64Mem_outside _ _ _ (hStkWin 48 (by decide) (by decide)).noWrap _
        (disj_win8_of_apart (s0.reg 2#5 - 48#64) _ (hStkWin 48 (by decide) (by decide)) (hStkWin 16 (by decide) (by decide))
          (by left; rw [hSp48_sub, hSp16_sub]; omega)),
      hs2_mem, read64Mem_store64Mem_self _ _ _ (hStkWin 16 (by decide) (by decide))]
  have hfc0_nonstk : ∀ q, ¬Within ((s0.reg 2#5).toNat - 112) 112 q → fc0Cpu.mem q = s0.mem q := fun q hns => by
    rw [hfc0_out_tmp_stk q (fun hw => hns (hStkWithin 32 (by decide) (by decide) q hw)) (by unfold Within at hns; omega)]
    exact hs7_mem_unchanged q hns
  have hCode_fc0_main : ∀ i < (fdPresetBytes p).size, fc0Cpu.mem (fdBase + BitVec.ofNat 64 i) = codeFn i := fun i hi => by
    have hfd : Within fdBase.toNat (fdTextAlignedBytes p) (fdBase + BitVec.ofNat 64 i) := by
      unfold Within; have := hWinFd.noWrap; rw [addr_add_toNat (by omega)]; omega
    rw [hfc0_nonstk _ (fun hst => (hDisjStk _ hst).1 (by unfold Within at hfd ⊢; omega))]; exact hCodeFd i hi
  have hStkCR48 : canReadSpan canRead (s0.reg 2#5 - 48#64) 8 = true := stkCanRead8 hSp hSpCR (by decide) (by decide)
  have hStkCR40 : canReadSpan canRead (s0.reg 2#5 - 40#64) 8 = true := stkCanRead8 hSp hSpCR (by decide) (by decide)
  have hStkCR32 : canReadSpan canRead tmpAddr 8 = true := stkCanRead8 hSp hSpCR (by decide) (by decide)
  have hStkCR16 : canReadSpan canRead (s0.reg 2#5 - 16#64) 8 = true := stkCanRead8 hSp hSpCR (by decide) (by decide)
  -- Step 7: +0x12 c.ldsp a0, 0(sp)
  have hcw7 : (codeFn 19).append (codeFn 18) = 0x6502#16 := by
    dsimp only [codeFn]; simp [fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; cases p <;> decide
  have hexp7 : (executeSupported fInst7).run (setNextPC fc0Sail (cpuAdvance fc0Cpu 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx 2#5, .Regidx 10#5, false, 8))))
        (setNextPC fc0Sail (cpuAdvance fc0Cpu 2).pc) := rfl
  have hsp7_0 : fc0Cpu.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s0.reg 2#5 - 48#64 := by
    rw [hfc0_sp', show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hSeq7 : cpuPut (cpuAdvance fc0Cpu 2) 10#5 (read64Mem fc0Cpu.mem (fc0Cpu.reg 2#5 + (0#12 : BitVec 12).signExtend 64)) =
      cpuStep fc0Cpu fInst7 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; rfl
  obtain ⟨m8, hm8, hb8, ha8⟩ := step_rvc_load8 fc0Sail fc0Cpu hfc0_b hfc0_a fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn 18 (by cases p <;> decide) (by decide) hleMain
    hWinFd hAlignFd hSpanFd hCode_fc0_main hfc0_pc' 0x6502#16 hcw7 (by decide) fInst7 2#5 10#5 0#12
    (fun h => by omega) (dec_rvc_ldsp_a0_0 fc0Sail hfc0_b) hexp7
    (hsp7_0 ▸ hStkWin 48 (by decide) (by decide))
    (hsp7_0 ▸ hStkAlign 48 (by decide) (by decide))
    (hsp7_0 ▸ hStkCR48) hSeq7
  obtain ⟨s8, hs8_val⟩ : ∃ s8, s8 = cpuStep fc0Cpu fInst7 := ⟨_, rfl⟩
  have hs8_def : s8 = cpuPut (cpuAdvance fc0Cpu 2) 10#5 (read64Mem fc0Cpu.mem (fc0Cpu.reg 2#5 + (0#12 : BitVec 12).signExtend 64)) :=
    hs8_val.trans hSeq7.symm
  have hs8_pc : s8.pc = fdBase + 20#64 := by rw [hs8_def, cpuPut_pc, cpuAdvance_pc, hfc0_pc', BitVec.add_assoc]; rfl
  have hs8_sp : s8.reg 2#5 = s0.reg 2#5 - 48#64 := by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hfc0_sp']
  have hs8_a0 : s8.reg 10#5 = BitVec.ofNat 64 state := by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide),
      show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hfc0_sp48]
  have hs8_other : ∀ r : Reg, r ≠ 10#5 → s8.reg r = fc0Cpu.reg r := fun r hr => by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs8_mem : s8.mem = fc0Cpu.mem := by rw [hs8_def]; rfl
  have ha8' : StateAgrees canRead m8 s8 := hs8_val ▸ ha8
  -- Step 8: +0x14 c.ldsp a1, 8(sp)
  have hcw8 : (codeFn 21).append (codeFn 20) = 0x65a2#16 := by
    dsimp only [codeFn]; simp [fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; cases p <;> decide
  have hexp8 : (executeSupported fInst8).run (setNextPC m8 (cpuAdvance s8 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (8#12, .Regidx 2#5, .Regidx 11#5, false, 8))))
        (setNextPC m8 (cpuAdvance s8 2).pc) := rfl
  have hsp8_8 : s8.reg 2#5 + (8#12 : BitVec 12).signExtend 64 = s0.reg 2#5 - 40#64 := by
    rw [hs8_sp, show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, h48_add8]
  have hSeq8 : cpuPut (cpuAdvance s8 2) 11#5 (read64Mem s8.mem (s8.reg 2#5 + (8#12 : BitVec 12).signExtend 64)) =
      cpuStep s8 fInst8 := by
    rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl]; rfl
  obtain ⟨m9, hm9, hb9, ha9⟩ := step_rvc_load8 m8 s8 hb8 ha8' fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn 20 (by cases p <;> decide) (by decide) hleMain
    hWinFd hAlignFd hSpanFd (hs8_mem ▸ hCode_fc0_main) hs8_pc 0x65a2#16 hcw8 (by decide) fInst8 2#5 11#5 8#12
    (fun _ => by cases p <;> decide) (dec_rvc_ldsp_a1_8 m8 hb8) hexp8
    (hsp8_8 ▸ hStkWin 40 (by decide) (by decide))
    (hsp8_8 ▸ hStkAlign 40 (by decide) (by decide))
    (hsp8_8 ▸ hStkCR40) hSeq8
  obtain ⟨s9, hs9_val⟩ : ∃ s9, s9 = cpuStep s8 fInst8 := ⟨_, rfl⟩
  have hs9_def : s9 = cpuPut (cpuAdvance s8 2) 11#5 (read64Mem s8.mem (s8.reg 2#5 + (8#12 : BitVec 12).signExtend 64)) :=
    hs9_val.trans hSeq8.symm
  have hs9_pc : s9.pc = fdBase + 22#64 := by rw [hs9_def, cpuPut_pc, cpuAdvance_pc, hs8_pc, BitVec.add_assoc]; rfl
  have hs9_sp : s9.reg 2#5 = s0.reg 2#5 - 48#64 := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs8_sp]
  have hs9_a0 : s9.reg 10#5 = BitVec.ofNat 64 state := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs8_a0]
  have hs9_a1 : s9.reg 11#5 = s0.reg 11#5 := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide),
      show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hs8_mem, hs8_sp, ← hfc0_sp']
    exact hfc0_sp40
  have hs9_other : ∀ r : Reg, r ≠ 11#5 → s9.reg r = s8.reg r := fun r hr => by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs9_mem : s9.mem = fc0Cpu.mem := by rw [hs9_def]; exact hs8_mem
  have ha9' : StateAgrees canRead m9 s9 := hs9_val ▸ ha9
  -- Step 9: +0x16 c.ldsp a2, 16(sp)
  have hcw9 : (codeFn 23).append (codeFn 22) = 0x6642#16 := by
    dsimp only [codeFn]; simp [fdLinkedByte, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte]; cases p <;> decide
  have hexp9 : (executeSupported fInst9).run (setNextPC m9 (cpuAdvance s9 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (16#12, .Regidx 2#5, .Regidx 12#5, false, 8))))
        (setNextPC m9 (cpuAdvance s9 2).pc) := rfl
  have hsp9_16 : s9.reg 2#5 + (16#12 : BitVec 12).signExtend 64 = tmpAddr := by
    rw [hs9_sp, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, h48_add16]
  have hSeq9 : cpuPut (cpuAdvance s9 2) 12#5 (read64Mem s9.mem (s9.reg 2#5 + (16#12 : BitVec 12).signExtend 64)) =
      cpuStep s9 fInst9 := by
    rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl]; rfl
  obtain ⟨m10, hm10, hb10, ha10⟩ := step_rvc_load8 m9 s9 hb9 ha9' fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn 22 (by cases p <;> decide) (by decide) hleMain
    hWinFd hAlignFd hSpanFd (hs9_mem ▸ hCode_fc0_main) hs9_pc 0x6642#16 hcw9 (by decide) fInst9 2#5 12#5 16#12
    (fun h => by omega) (dec_rvc_ldsp_a2_16 m9 hb9) hexp9
    (hsp9_16 ▸ hStkWin 32 (by decide) (by decide))
    (hsp9_16 ▸ hStkAlign 32 (by decide) (by decide))
    (hsp9_16 ▸ hStkCR32) hSeq9
  obtain ⟨s10, hs10_val⟩ : ∃ s10, s10 = cpuStep s9 fInst9 := ⟨_, rfl⟩
  have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 12#5 (read64Mem s9.mem (s9.reg 2#5 + (16#12 : BitVec 12).signExtend 64)) :=
    hs10_val.trans hSeq9.symm
  have hs10_pc : s10.pc = fdBase + 24#64 := by rw [hs10_def, cpuPut_pc, cpuAdvance_pc, hs9_pc, BitVec.add_assoc]; rfl
  have hs10_sp : s10.reg 2#5 = s0.reg 2#5 - 48#64 := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_sp]
  have hs10_a0 : s10.reg 10#5 = BitVec.ofNat 64 state := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_a0]
  have hs10_a1 : s10.reg 11#5 = s0.reg 11#5 := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs9_a1]
  have hs10_a2 : s10.reg 12#5 = BitVec.ofNat 64 prevEpoch := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hsp9_16, hs9_mem, hfc0_tmp]
  have hs10_other : ∀ r : Reg, r ≠ 12#5 → s10.reg r = s9.reg r := fun r hr => by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs10_mem : s10.mem = fc0Cpu.mem := by rw [hs10_def]; exact hs9_mem
  have ha10' : StateAgrees canRead m10 s10 := hs10_val ▸ ha10
  -- Steps 10, 11 (preset-dependent offset into a7)
  obtain ⟨m12, s12, evsOff, hLiftOff, hb12, ha12, hs12_pc, hs12_a7, hs12_other, hs12_mem,
      hLenOff, hSpOff, hTgtOff, hRdOff, hWrOff⟩ :=
    eval_preset_off m10 s10 p fdBase hi0 lo0 hb10 ha10' hWinFd hAlignFd hSpanFd
      (hs10_mem ▸ hCode_fc0_main) hs10_pc
  have hs12_sp : s12.reg 2#5 = s0.reg 2#5 - 48#64 := (hs12_other 2#5 (by decide)).trans hs10_sp
  have hs12_a0 : s12.reg 10#5 = BitVec.ofNat 64 state := (hs12_other 10#5 (by decide)).trans hs10_a0
  have hs12_a1 : s12.reg 11#5 = s0.reg 11#5 := (hs12_other 11#5 (by decide)).trans hs10_a1
  have hs12_a2 : s12.reg 12#5 = BitVec.ofNat 64 prevEpoch := (hs12_other 12#5 (by decide)).trans hs10_a2
  have hs12_code_pc : s12.pc = fdBase + BitVec.ofNat 64 (fdTailOff p) := hs12_pc
  let off := fdTailOff p
  have h18_off := fdTailOff_18_le p
  have hend_off := fdTailOff_end_le p
  have hev_off := fdTailOff_even p
  -- Step 12: tailOff + 0: c.add a7, a0
  have hcw12 : (codeFn (off + 1)).append (codeFn off) = 0x98aa#16 := by
    dsimp only [codeFn, off]; rw [fdLinkedByte_ge18 _ _ _ _ (by omega), fdLinkedByte_ge18 _ _ _ _ (by omega)]; exact tail_cw12 p
  have hexp12 : (executeSupported fInst12).run (setNextPC m12 (cpuAdvance s12 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 17#5, .Regidx 17#5, .ADD))))
        (setNextPC m12 (cpuAdvance s12 2).pc) := rfl
  have hexec12 : (executeSupported (.Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 17#5, .Regidx 17#5, .ADD)))).run
        (setNextPC m12 (cpuAdvance s12 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m12 (cpuAdvance s12 2).pc) 17#5 (s12.reg 17#5 + s12.reg 10#5)) :=
    exec_RTYPE (setNextPC m12 (cpuAdvance s12 2).pc) s12 (ha12.regs.next _) 10#5 17#5 17#5 .ADD
  have hSeq12 : cpuPut (cpuAdvance s12 2) 17#5 (s12.reg 17#5 + s12.reg 10#5) = cpuStep s12 fInst12 := rfl
  obtain ⟨m13, hm13, hb13, ha13⟩ := step_rvc_gpr m12 s12 hb12 ha12 fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn off (by omega) hev_off hleMain
    hWinFd hAlignFd hSpanFd (hs12_mem ▸ hs10_mem ▸ hCode_fc0_main) hs12_code_pc 0x98aa#16 hcw12 (by decide) fInst12
    (.Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 17#5, .Regidx 17#5, .ADD))) 17#5
    (s12.reg 17#5 + s12.reg 10#5)
    (fdTailOff_win4 p 0 (Or.inl rfl)) (dec_rvc_add_a7_a0 m12 hb12) hexp12 hexec12 hSeq12
  obtain ⟨s13, hs13_val⟩ : ∃ s13, s13 = cpuStep s12 fInst12 := ⟨_, rfl⟩
  have hs13_def : s13 = cpuPut (cpuAdvance s12 2) 17#5 (s12.reg 17#5 + s12.reg 10#5) := hs13_val
  have hs13_pc : s13.pc = fdBase + BitVec.ofNat 64 (off + 2) := by
    rw [hs13_def, cpuPut_pc, cpuAdvance_pc, hs12_code_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs13_a7 : s13.reg 17#5 = BitVec.ofNat 64 (state + GetFinalityDelay.finalizedCheckpointEpochOffset p) := by
    rw [hs13_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs12_a7, hs12_a0, BitVec.add_comm]
    exact (BitVec.ofNat_add state (GetFinalityDelay.finalizedCheckpointEpochOffset p)).symm
  have hs13_other : ∀ r : Reg, r ≠ 17#5 → s13.reg r = s12.reg r := fun r hr => by
    rw [hs13_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs13_mem : s13.mem = fc0Cpu.mem := by rw [hs13_def]; exact hs12_mem.trans hs10_mem
  have ha13' : StateAgrees canRead m13 s13 := hs13_val ▸ ha13
  -- Step 13: tailOff + 2: ld a3, 0(a7)
  have hcw13 : (((codeFn (off + 5)).append (codeFn (off + 4))).append (codeFn (off + 3))).append (codeFn (off + 2)) = 0x0008b683#32 := by
    dsimp only [codeFn, off]
    rw [fdLinkedByte_ge18 _ _ _ _ (by omega), fdLinkedByte_ge18 _ _ _ _ (by omega),
      fdLinkedByte_ge18 _ _ _ _ (by omega), fdLinkedByte_ge18 _ _ _ _ (by omega)]
    exact tail_cw13 p
  have hnr13 : isRVC ((codeFn (off + 3)).append (codeFn (off + 2))) = false := by
    dsimp only [codeFn, off]; rw [fdLinkedByte_ge18 _ _ _ _ (by omega), fdLinkedByte_ge18 _ _ _ _ (by omega)]
    exact tail_nr13 p
  have hFinOffLe : GetFinalityDelay.finalizedCheckpointEpochOffset p + 8 ≤ GetCurrentEpoch.beaconStateMinBytes p := finOff_le p
  have hfin_add_lt : state + GetFinalityDelay.finalizedCheckpointEpochOffset p + 8 ≤ 2 ^ 64 := by unfold Fits at hs_fit; omega
  have hFinWin : RAMWindow (s13.reg 17#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs13_a7, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    unfold RAMWindow at hWinState ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt] at hWinState
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hFinAlign : (s13.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs13_a7, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show state + GetFinalityDelay.finalizedCheckpointEpochOffset p < 2 ^ 64 by omega)]
    have := finOff_mod8 p; omega
  have hFinCR : canReadSpan canRead (s13.reg 17#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    apply canReadSpan_of; intro j hj; apply hStateCR
    rw [hs13_a7, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    unfold Within
    rw [addr_add_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show state + GetFinalityDelay.finalizedCheckpointEpochOffset p < 2 ^ 64 by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show state + GetFinalityDelay.finalizedCheckpointEpochOffset p < 2 ^ 64 by omega)]
    omega
  have hSeq13 : cpuPut (cpuAdvance s13 4) 13#5 (read64Mem s13.mem (s13.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) =
      cpuStep s13 (.Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 13#5, false, 8))) := rfl
  obtain ⟨m14, hm14, hb14, ha14⟩ := step_base_load8 m13 s13 hb13 ha13' fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn (off + 2) (by omega) (by omega) hleMain
    hWinFd hAlignFd hSpanFd (hs13_mem ▸ hCode_fc0_main) hs13_pc 0x0008b683#32 hcw13 hnr13 17#5 13#5 0#12
    (dec_f13 m13 hb13) hFinWin hFinAlign hFinCR hSeq13
  obtain ⟨s14, hs14_val⟩ : ∃ s14, s14 = cpuStep s13 fInst13 := ⟨_, rfl⟩
  have hs14_def : s14 = cpuPut (cpuAdvance s13 4) 13#5 (read64Mem s13.mem (s13.reg 17#5 + (0#12 : BitVec 12).signExtend 64)) := hs14_val
  have hs14_pc : s14.pc = fdBase + BitVec.ofNat 64 (off + 6) := by
    rw [hs14_def, cpuPut_pc, cpuAdvance_pc, hs13_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hReadFin : read64Mem s13.mem (s13.reg 17#5 + (0#12 : BitVec 12).signExtend 64) = BitVec.ofNat 64 finEpoch := by
    rw [hs13_a7, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs13_mem]
    have hfit_fin : Fits (state + GetFinalityDelay.finalizedCheckpointEpochOffset p) 8 := by unfold Fits at hs_fit ⊢; omega
    have hsame : ∀ k < 8, fc0Cpu.mem (BitVec.ofNat 64 (state + GetFinalityDelay.finalizedCheckpointEpochOffset p + k)) =
        mRef (BitVec.ofNat 64 (state + GetFinalityDelay.finalizedCheckpointEpochOffset p + k)) := fun k hk => by
      rw [hfc0_nonstk _ (fun hst => hStateDisjStk _ hst (by
        unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := finOff_lt_2p64 p; unfold Fits at hs_fit; omega)]; omega))]
      exact hStateEq _ (by unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := finOff_lt_2p64 p; unfold Fits at hs_fit; omega)]; omega)
    rw [show BitVec.ofNat 64 (state + GetFinalityDelay.finalizedCheckpointEpochOffset p) =
        addr (state + GetFinalityDelay.finalizedCheckpointEpochOffset p) from rfl,
      Mem.read64Mem_eq_ofNat_u64At fc0Cpu.mem _ hfit_fin, u64At_of_sameBytes fc0Cpu.mem mRef _ hsame]
    rfl
  have hs14_a3 : s14.reg 13#5 = BitVec.ofNat 64 finEpoch := by
    rw [hs14_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hReadFin]
  have hs14_other : ∀ r : Reg, r ≠ 13#5 → s14.reg r = s13.reg r := fun r hr => by
    rw [hs14_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs14_mem : s14.mem = fc0Cpu.mem := by rw [hs14_def]; exact hs13_mem
  have ha14' : StateAgrees canRead m14 s14 := hs14_val ▸ ha14
  -- Step 14: tailOff + 6: c.sub a2, a3
  have hcw14 : (codeFn (off + 7)).append (codeFn (off + 6)) = 0x8e15#16 := by
    dsimp only [codeFn, off]; rw [fdLinkedByte_ge18 _ _ _ _ (by omega), fdLinkedByte_ge18 _ _ _ _ (by omega)]; exact tail_cw14 p
  have hexp14 : (executeSupported fInst14).run (setNextPC m14 (cpuAdvance s14 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 12#5, .Regidx 12#5, .SUB))))
        (setNextPC m14 (cpuAdvance s14 2).pc) := rfl
  have hexec14 : (executeSupported (.Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 12#5, .Regidx 12#5, .SUB)))).run
        (setNextPC m14 (cpuAdvance s14 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m14 (cpuAdvance s14 2).pc) 12#5 (s14.reg 12#5 - s14.reg 13#5)) :=
    exec_RTYPE (setNextPC m14 (cpuAdvance s14 2).pc) s14 (ha14'.regs.next _) 13#5 12#5 12#5 .SUB
  have hSeq14 : cpuPut (cpuAdvance s14 2) 12#5 (s14.reg 12#5 - s14.reg 13#5) = cpuStep s14 fInst14 := rfl
  obtain ⟨m15, hm15, hb15, ha15⟩ := step_rvc_gpr m14 s14 hb14 ha14' fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn (off + 6) (by omega) (by omega) hleMain
    hWinFd hAlignFd hSpanFd (hs14_mem ▸ hCode_fc0_main) hs14_pc 0x8e15#16 hcw14 (by decide) fInst14
    (.Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 12#5, .Regidx 12#5, .SUB))) 12#5
    (s14.reg 12#5 - s14.reg 13#5)
    (fdTailOff_win4 p 6 (Or.inr (Or.inl rfl))) (dec_rvc_sub_a2_a3 m14 hb14) hexp14 hexec14 hSeq14
  obtain ⟨s15, hs15_val⟩ : ∃ s15, s15 = cpuStep s14 fInst14 := ⟨_, rfl⟩
  have hs15_def : s15 = cpuPut (cpuAdvance s14 2) 12#5 (s14.reg 12#5 - s14.reg 13#5) := hs15_val
  have hs15_pc : s15.pc = fdBase + BitVec.ofNat 64 (off + 8) := by
    rw [hs15_def, cpuPut_pc, cpuAdvance_pc, hs14_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs15_a2 : s15.reg 12#5 = BitVec.ofNat 64 delay := by
    rw [hs15_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide),
      hs14_other 12#5 (by decide), hs13_other 12#5 (by decide), hs12_a2, hs14_a3]
    apply BitVec.eq_of_toNat_eq
    have hfin_lt : finEpoch < 2 ^ 64 := GetFinalityDelay.finalizedEpoch_lt p mRef state
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hfin_lt, Nat.mod_eq_of_lt hPrevLt]; exact hFinLe)]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hPrevLt, Nat.mod_eq_of_lt hfin_lt, Nat.mod_eq_of_lt (by omega)]
  have hs15_other : ∀ r : Reg, r ≠ 12#5 → s15.reg r = s14.reg r := fun r hr => by
    rw [hs15_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs15_mem : s15.mem = fc0Cpu.mem := by rw [hs15_def]; exact hs14_mem
  have ha15' : StateAgrees canRead m15 s15 := hs15_val ▸ ha15
  -- Step 15: tailOff + 8: c.sd a2, 0(a1)
  have hcw15 : (codeFn (off + 9)).append (codeFn (off + 8)) = 0xe190#16 := by
    dsimp only [codeFn, off]; rw [fdLinkedByte_ge18 _ _ _ _ (by omega), fdLinkedByte_ge18 _ _ _ _ (by omega)]; exact tail_cw15 p
  have hexp15 : (executeSupported fInst15).run (setNextPC m15 (cpuAdvance s15 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8))))
        (setNextPC m15 (cpuAdvance s15 2).pc) := rfl
  have hs15_a1 : s15.reg 11#5 = s0.reg 11#5 :=
    (hs15_other 11#5 (by decide)).trans ((hs14_other 11#5 (by decide)).trans ((hs13_other 11#5 (by decide)).trans hs12_a1))
  have hs15_a1_0 : s15.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s0.reg 11#5 := by
    rw [hs15_a1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hSeq15 : { cpuAdvance s15 2 with mem := store64Mem s15.mem (s15.reg 11#5 + (0#12 : BitVec 12).signExtend 64) (s15.reg 12#5) } =
      cpuStep s15 fInst15 := by
    rw [cpuStep_fInst15 s15, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero,
      comp_memWrite64_eq s15.mem (s15.reg 11#5) (s15.reg 12#5) (hs15_a1 ▸ hOutWin.noWrap)]
  obtain ⟨m16, hm16, hb16, ha16⟩ := step_rvc_store8 m15 s15 hb15 ha15' fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn (off + 8) (by omega) (by omega) hleMain
    hWinFd hAlignFd hSpanFd (hs15_mem ▸ hCode_fc0_main) hs15_pc 0xe190#16 hcw15 (by decide) fInst15 12#5 11#5 0#12
    (fdTailOff_win4 p 8 (Or.inr (Or.inr (Or.inl rfl)))) (dec_rvc_sd_a2_a1 m15 hb15) hexp15
    (hs15_a1_0 ▸ hOutWin) (hs15_a1_0 ▸ hOutAlign) hSeq15
  obtain ⟨s16, hs16_val⟩ : ∃ s16, s16 = cpuStep s15 fInst15 := ⟨_, rfl⟩
  have hs16_def : s16 = { cpuAdvance s15 2 with mem := store64Mem s15.mem (s15.reg 11#5 + (0#12 : BitVec 12).signExtend 64) (s15.reg 12#5) } :=
    hs16_val.trans hSeq15.symm
  have hs16_pc : s16.pc = fdBase + BitVec.ofNat 64 (off + 10) := by
    rw [hs16_def, cpuAdvance_pc, hs15_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs16_reg : ∀ r : Reg, s16.reg r = s15.reg r := fun r => by rw [hs16_def]; rfl
  have hs16_mem : s16.mem = store64Mem fc0Cpu.mem (s0.reg 11#5) (BitVec.ofNat 64 delay) := by
    rw [hs16_def, hs15_a1_0, hs15_a2, hs15_mem]
  have ha16' : StateAgrees canRead m16 s16 := hs16_val ▸ ha16
  have hDisjFd_out' : ∀ i < (fdPresetBytes p).size, ∀ j < 8,
      fdBase + BitVec.ofNat 64 i ≠ s0.reg 11#5 + BitVec.ofNat 64 j := hDisjFd_out
  have hCode16_main : ∀ i < (fdPresetBytes p).size, s16.mem (fdBase + BitVec.ofNat 64 i) = codeFn i :=
    hs16_mem ▸ code_after_store64 fc0Cpu.mem fdBase _ _ _ codeFn hOutWin hCode_fc0_main hDisjFd_out'
  -- Step 16: tailOff + 10: c.li a0, 0
  have hcw16 : (codeFn (off + 11)).append (codeFn (off + 10)) = 0x4501#16 := by
    dsimp only [codeFn, off]; rw [fdLinkedByte_ge18 _ _ _ _ (by omega), fdLinkedByte_ge18 _ _ _ _ (by omega)]; exact tail_cw16 p
  have hexp16 : (executeSupported fInst16).run (setNextPC m16 (cpuAdvance s16 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI))))
        (setNextPC m16 (cpuAdvance s16 2).pc) := rfl
  have hexec16 : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))).run
        (setNextPC m16 (cpuAdvance s16 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m16 (cpuAdvance s16 2).pc) 10#5 (s16.reg 0#5 + (0#12 : BitVec 12).signExtend 64)) :=
    exec_ITYPE (setNextPC m16 (cpuAdvance s16 2).pc) s16 (ha16'.regs.next _) 0#12 0#5 10#5 .ADDI
  have hSeq16 : cpuPut (cpuAdvance s16 2) 10#5 (s16.reg 0#5 + (0#12 : BitVec 12).signExtend 64) = cpuStep s16 fInst16 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s16 fInst16
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, fInst16]
    have h0 : s16.reg 0#5 = 0#64 := Option.some.inj (ha16'.regs.gprs 0#5).symm
    rw [h0, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m17, hm17, hb17, ha17⟩ := step_rvc_gpr m16 s16 hb16 ha16' fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn (off + 10) (by omega) (by omega) hleMain
    hWinFd hAlignFd hSpanFd hCode16_main hs16_pc 0x4501#16 hcw16 (by decide) fInst16
    (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI))) 10#5
    (s16.reg 0#5 + (0#12 : BitVec 12).signExtend 64)
    (fdTailOff_win4 p 10 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (dec_rvc_li_a0_0 m16 hb16) hexp16 hexec16 hSeq16
  obtain ⟨s17, hs17_val⟩ : ∃ s17, s17 = cpuStep s16 fInst16 := ⟨_, rfl⟩
  have hs17_def : s17 = cpuPut (cpuAdvance s16 2) 10#5 0#64 := by
    have h0 : s16.reg 0#5 = 0#64 := Option.some.inj (ha16'.regs.gprs 0#5).symm
    rw [hs17_val, ← hSeq16, h0, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hs17_pc : s17.pc = fdBase + BitVec.ofNat 64 (off + 12) := by
    rw [hs17_def, cpuPut_pc, cpuAdvance_pc, hs16_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs17_a0 : s17.reg 10#5 = 0#64 := by rw [hs17_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
  have hs17_other : ∀ r : Reg, r ≠ 10#5 → s17.reg r = s16.reg r := fun r hr => by
    rw [hs17_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs17_mem : s17.mem = s16.mem := by rw [hs17_def]; rfl
  have ha17' : StateAgrees canRead m17 s17 := hs17_val ▸ ha17
  -- Step 17: tailOff + 12: c.ldsp ra, 32(sp)
  have hcw17 : (codeFn (off + 13)).append (codeFn (off + 12)) = 0x7082#16 := by
    dsimp only [codeFn, off]; rw [fdLinkedByte_ge18 _ _ _ _ (by omega), fdLinkedByte_ge18 _ _ _ _ (by omega)]; exact tail_cw17 p
  have hexp17 : (executeSupported fInst17).run (setNextPC m17 (cpuAdvance s17 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (32#12, .Regidx 2#5, .Regidx 1#5, false, 8))))
        (setNextPC m17 (cpuAdvance s17 2).pc) := rfl
  have hs17_sp : s17.reg 2#5 = s0.reg 2#5 - 48#64 :=
    (hs17_other 2#5 (by decide)).trans ((hs16_reg 2#5).trans ((hs15_other 2#5 (by decide)).trans
      ((hs14_other 2#5 (by decide)).trans ((hs13_other 2#5 (by decide)).trans hs12_sp))))
  have hs17_sp32 : s17.reg 2#5 + (32#12 : BitVec 12).signExtend 64 = s0.reg 2#5 - 16#64 := by
    rw [hs17_sp, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, h48_add32]
  have hReadRa17 : read64Mem s17.mem (s17.reg 2#5 + (32#12 : BitVec 12).signExtend 64) = s0.reg 1#5 := by
    have hd_out : ∀ j < 8, ¬Within (s0.reg 11#5).toNat 8 ((s0.reg 2#5 - 16#64) + BitVec.ofNat 64 j) := fun j hj hw =>
      hOutDisjStk _ (hStkWithin 16 (by decide) (by decide) _ (by
        unfold Within; have := (hStkWin 16 (by decide) (by decide)).noWrap; rw [addr_add_toNat (by omega), hSp16_sub]; omega)) hw
    rw [hs17_sp32, hs17_mem, hs16_mem, read64Mem_outside _ _ _ hOutWin.noWrap _ hd_out, hfc0_sp16]
  have hSeq17 : cpuPut (cpuAdvance s17 2) 1#5 (read64Mem s17.mem (s17.reg 2#5 + (32#12 : BitVec 12).signExtend 64)) =
      cpuStep s17 fInst17 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s17 fInst17
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, fInst17]; rfl
  obtain ⟨m18, hm18, hb18, ha18⟩ := step_rvc_load8 m17 s17 hb17 ha17' fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn (off + 12) (by omega) (by omega) hleMain
    hWinFd hAlignFd hSpanFd (hs17_mem ▸ hCode16_main) hs17_pc 0x7082#16 hcw17 (by decide) fInst17 2#5 1#5 32#12
    (fdTailOff_win4 p 12 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (dec_rvc_ldsp_ra_32 m17 hb17) hexp17
    (hs17_sp32 ▸ hStkWin 16 (by decide) (by decide))
    (hs17_sp32 ▸ hStkAlign 16 (by decide) (by decide))
    (hs17_sp32 ▸ hStkCR16) hSeq17
  obtain ⟨s18, hs18_val⟩ : ∃ s18, s18 = cpuStep s17 fInst17 := ⟨_, rfl⟩
  have hs18_def : s18 = cpuPut (cpuAdvance s17 2) 1#5 (read64Mem s17.mem (s17.reg 2#5 + (32#12 : BitVec 12).signExtend 64)) :=
    hs18_val.trans hSeq17.symm
  have hs18_pc : s18.pc = fdBase + BitVec.ofNat 64 (off + 14) := by
    rw [hs18_def, cpuPut_pc, cpuAdvance_pc, hs17_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs18_ra : s18.reg 1#5 = s0.reg 1#5 := by
    rw [hs18_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hReadRa17]
  have hs18_other : ∀ r : Reg, r ≠ 1#5 → s18.reg r = s17.reg r := fun r hr => by
    rw [hs18_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs18_mem : s18.mem = s16.mem := by rw [hs18_def]; exact hs17_mem
  have ha18' : StateAgrees canRead m18 s18 := hs18_val ▸ ha18
  -- Step 18: tailOff + 14: c.addi16sp sp, 48
  have hcw18 : (codeFn (off + 15)).append (codeFn (off + 14)) = 0x6145#16 := by
    dsimp only [codeFn, off]; rw [fdLinkedByte_ge18 _ _ _ _ (by omega), fdLinkedByte_ge18 _ _ _ _ (by omega)]; exact tail_cw18 p
  have hexp18 : (executeSupported fInst18).run (setNextPC m18 (cpuAdvance s18 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (48#12, .Regidx 2#5, .Regidx 2#5, .ADDI))))
        (setNextPC m18 (cpuAdvance s18 2).pc) := rfl
  have hexec18 : (executeSupported (.Make_instruction_I (.ITYPE (48#12, .Regidx 2#5, .Regidx 2#5, .ADDI)))).run
        (setNextPC m18 (cpuAdvance s18 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m18 (cpuAdvance s18 2).pc) 2#5 (s18.reg 2#5 + (48#12 : BitVec 12).signExtend 64)) :=
    exec_ITYPE (setNextPC m18 (cpuAdvance s18 2).pc) s18 (ha18'.regs.next _) 48#12 2#5 2#5 .ADDI
  have hSeq18 : cpuPut (cpuAdvance s18 2) 2#5 (s18.reg 2#5 + (48#12 : BitVec 12).signExtend 64) = cpuStep s18 fInst18 := by
    change _ = _root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep s18 fInst18
    simp only [_root_.Lantern.RISCV64.lantern_get_previous_epoch.cpuStep, fInst18]
  obtain ⟨m19, hm19, hb19, ha19⟩ := step_rvc_gpr m18 s18 hb18 ha18' fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn (off + 14) (by omega) (by omega) hleMain
    hWinFd hAlignFd hSpanFd (hs18_mem ▸ hCode16_main) hs18_pc 0x6145#16 hcw18 (by decide) fInst18
    (.Make_instruction_I (.ITYPE (48#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s18.reg 2#5 + (48#12 : BitVec 12).signExtend 64)
    (fdTailOff_win4 p 14 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (dec_rvc_addi16sp_3 m18 hb18) hexp18 hexec18 hSeq18
  obtain ⟨s19, hs19_val⟩ : ∃ s19, s19 = cpuStep s18 fInst18 := ⟨_, rfl⟩
  have hs19_def : s19 = cpuPut (cpuAdvance s18 2) 2#5 (s18.reg 2#5 + (48#12 : BitVec 12).signExtend 64) :=
    hs19_val.trans hSeq18.symm
  have hs19_pc : s19.pc = fdBase + BitVec.ofNat 64 (off + 16) := by
    rw [hs19_def, cpuPut_pc, cpuAdvance_pc, hs18_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs19_sp : s19.reg 2#5 = s0.reg 2#5 := by
    rw [hs19_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide),
      hs18_other 2#5 (by decide), hs17_sp, show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl, BitVec.sub_add_cancel]
  have hs19_other : ∀ r : Reg, r ≠ 2#5 → s19.reg r = s18.reg r := fun r hr => by
    rw [hs19_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs19_mem : s19.mem = s16.mem := by rw [hs19_def]; exact hs18_mem
  have ha19' : StateAgrees canRead m19 s19 := hs19_val ▸ ha19
  -- Step 19: tailOff + 16: c.jr ra
  have hcw19 : (codeFn (off + 17)).append (codeFn (off + 16)) = 0x8082#16 := by
    dsimp only [codeFn, off]; rw [fdLinkedByte_ge18 _ _ _ _ (by omega), fdLinkedByte_ge18 _ _ _ _ (by omega)]; exact tail_cw19 p
  have hs19_ra : s19.reg 1#5 = s0.reg 1#5 := (hs19_other 1#5 (by decide)).trans hs18_ra
  obtain ⟨m20, hm20, hb20, ha20⟩ := step_rvc_jr m19 s19 hb19 ha19' fdBase (fdPresetBytes p).size
    (fdTextAlignedBytes p) codeFn (off + 16) (by omega) (by omega) hleMain
    hWinFd hAlignFd hSpanFd (hs19_mem ▸ hCode16_main) hs19_pc hcw19
    (fdTailOff_win4 p 16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))) (hs19_ra ▸ hRa2)
  obtain ⟨s20, hs20_val⟩ : ∃ s20, s20 = cpuStep s19 fInst19 := ⟨_, rfl⟩
  have hs20_def : s20 = { s19 with pc := s19.reg 1#5 } := hs20_val
  have hs20_pc : s20.pc = s0.reg 1#5 := by rw [hs20_def]; exact hs19_ra
  have hs20_sp : s20.reg 2#5 = s0.reg 2#5 := by rw [hs20_def, cpu_with_pc_reg, hs19_sp]
  have hs20_a0 : s20.reg 10#5 = 0#64 := by
    rw [hs20_def, cpu_with_pc_reg, hs19_other 10#5 (by decide), hs18_other 10#5 (by decide), hs17_a0]
  have hs20_mem : s20.mem = s16.mem := by rw [hs20_def]; exact hs19_mem
  have ha20' : StateAgrees canRead m20 s20 := hs20_val ▸ ha20
  have hs20_pres : ∀ r : Reg, r ≠ 1#5 → r ≠ 2#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 17#5 →
      fc0Cpu.reg r = s7.reg r → s20.reg r = s0.reg r := by
    intro r hr1 hr2 hr10 hr11 hr12 hr13 hr17 hc0
    have hs7_r : s7.reg r = s5.reg r := hs7_val ▸ hs6_val ▸ hs7_other r hr1
    rw [hs20_def, cpu_with_pc_reg,
      hs19_other r hr2, hs18_other r hr1, hs17_other r hr10,
      hs16_reg r, hs15_other r hr12, hs14_other r hr13, hs13_other r hr17,
      hs12_other r hr17, hs10_other r hr12, hs9_other r hr11, hs8_other r hr10,
      hc0, hs7_r, hs5_other r hr11, hs4_reg r, hs1_other r hr2]
  have hs20_cs : ∀ r ∈ lp64dPreservedRegs, s20.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r hr
    by_cases hr2 : r = 2
    · subst hr2; exact hs20_sp
    · have hc0 : fc0Cpu.reg (BitVec.ofNat 5 r) = s7.reg (BitVec.ofNat 5 r) := hc0Ret.2 r hr
      have hne := lp64d_ne_all r hr hr2
      exact hs20_pres (BitVec.ofNat 5 r) hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2 hc0
  have hs20_out : read64Mem s20.mem (s0.reg 11#5) = BitVec.ofNat 64 delay := by
    rw [hs20_mem, hs16_mem, read64Mem_store64Mem_self _ _ _ hOutWin]
  have hs20_unch : ∀ q, ¬Within (s0.reg 11#5).toNat 8 q → ¬Within ((s0.reg 2#5).toNat - 112) 112 q →
      s20.mem q = s0.mem q := fun q hno hns => by
    rw [hs20_mem, hs16_mem, memWrite64_outside_addr _ _ _ hOutWin.noWrap q hno]
    exact hfc0_nonstk q hns
  let evPre := [mkEvent s0 fInst0, mkEvent s1 fInst1, mkEvent s2 fInst2, mkEvent s3 fInst3,
                mkEvent s4 fInst4, mkEvent s5 (fInst5 hi0), mkEvent s6 (fInst6 lo0)]
  let evMid := [mkEvent fc0Cpu fInst7, mkEvent s8 fInst8, mkEvent s9 fInst9]
  let evPost := [mkEvent s12 fInst12, mkEvent s13 fInst13, mkEvent s14 fInst14, mkEvent s15 fInst15,
                 mkEvent s16 fInst16, mkEvent s17 fInst17, mkEvent s18 fInst18, mkEvent s19 fInst19]
  let evsFd := evPre ++ evsC0 ++ evMid ++ evsOff ++ evPost
  have hLiftFd : ∀ d mPost sPost evsPost,
      SailDWalk canRead d m20 s20 mPost sPost evsPost →
      SailDWalk canRead (d + 1) m0 s0 mPost sPost (evsFd ++ evsPost) := by
    intro d mPost sPost evsPost hPost
    have hwPost : SailDWalk canRead (d + 1) m12 s12 mPost sPost (evPost ++ evsPost) :=
      SailDWalk.step rfl rfl hm13 hs13_val ha13' (
      SailDWalk.step rfl rfl hm14 hs14_val ha14' (
      SailDWalk.step rfl rfl hm15 hs15_val ha15' (
      SailDWalk.step rfl rfl hm16 hs16_val ha16' (
      SailDWalk.step rfl rfl hm17 hs17_val ha17' (
      SailDWalk.step rfl rfl hm18 hs18_val ha18' (
      SailDWalk.step rfl rfl hm19 hs19_val ha19' (
      SailDWalk.ret rfl hm20 hs20_val ha20' hPost)))))))
    have hwOff := hLiftOff (d + 1) mPost sPost (evPost ++ evsPost) hwPost
    have hwMid : SailDWalk canRead (d + 1) fc0Sail fc0Cpu mPost sPost (evMid ++ (evsOff ++ (evPost ++ evsPost))) :=
      SailDWalk.step rfl rfl hm8 hs8_val ha8' (
      SailDWalk.step rfl rfl hm9 hs9_val ha9' (
      SailDWalk.step rfl rfl hm10 hs10_val ha10' hwOff))
    have hwC0 := hLiftC0 (d + 1) mPost sPost (evMid ++ (evsOff ++ (evPost ++ evsPost))) hwMid
    have hWalk :=
      SailDWalk.step rfl rfl hm1 hs1_val ha1' (
      SailDWalk.step rfl rfl hm2 hs2_val ha2' (
      SailDWalk.step rfl rfl hm3 hs3_val ha3' (
      SailDWalk.step rfl rfl hm4 hs4_val ha4' (
      SailDWalk.step rfl rfl hm5 hs5_val ha5' (
      SailDWalk.step rfl rfl hm6 hs6_val ha6' (
      SailDWalk.call rfl hm7 hs7_val ha7' hwC0))))))
    simp only [evsFd, evPre, evMid, evPost, List.append_assoc, List.cons_append, List.nil_append]
    exact hWalk
  have hEpochVal : 1#64 < (read64Mem s7.mem (s7.reg 10#5 + 48#64) >>> (if p = .mainnet then 5 else 3)) ↔
      1 < GetCurrentEpoch.ref p mRef state := by
    rw [hs7_a0]
    have hfit48 : Fits (state + 48) 8 := by unfold Fits at hs_fit ⊢; omega
    have hsame : ∀ k < 8, s7.mem (BitVec.ofNat 64 (state + 48 + k)) = mRef (BitVec.ofNat 64 (state + 48 + k)) :=
      fun k hk => hs7_state _ (by unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have hr64 : read64Mem s7.mem (BitVec.ofNat 64 state + 48#64) = BitVec.ofNat 64 (u64At mRef (state + 48)) := by
      rw [show BitVec.ofNat 64 state + 48#64 = addr (state + 48) from by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
          Nat.mod_eq_of_lt h48_lt]; simp [addr]; omega]
      rw [Mem.read64Mem_eq_ofNat_u64At s7.mem _ hfit48, u64At_of_sameBytes s7.mem mRef _ hsame]
    rw [hr64, getCurrentEpoch_ref_eq p mRef state]
    have hu_lt := GetCurrentEpoch.u64At_lt mRef (state + 48)
    have hbv : (BitVec.ofNat 64 (u64At mRef (state + 48)) >>> (if p = .mainnet then 5 else 3)).toNat =
        u64At mRef (state + 48) >>> (if p = .mainnet then 5 else 3) := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu_lt, Nat.shiftRight_eq_div_pow]
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), hbv]
  have hLenFd : evsFd.length = if 1 < GetCurrentEpoch.ref p mRef state then 57 else 56 := by
    have hev : evsFd.length = 7 + evsC0.length + 3 + evsOff.length + 8 := by
      dsimp only [evsFd, evPre, evMid, evPost]; simp only [List.length_append, List.length_cons, List.length_nil]
    rw [hev, hLenC0, hLenOff]
    by_cases h : 1 < GetCurrentEpoch.ref p mRef state
    · simp [h, hEpochVal.mpr h]
    · simp [h, mt hEpochVal.mp h]
  have hTgtFd : evsFd.filterMap Event.target = [c0Base, c1Base, c3Base, c2Base] := by
    have hTgt_reach : s6.reg 1#5 + lo0.signExtend 64 = c0Base := by rw [hs6_ra]; exact hReach0
    have hTgt_2 : (s6.reg 1#5 + lo0.signExtend 64).toNat % 2 = 0 := by rw [hTgt_reach]; omega
    dsimp only [evsFd]
    rw [List.filterMap_append, List.filterMap_append, List.filterMap_append, List.filterMap_append,
      hTgtC0, hTgtOff]
    simp only [List.filterMap_cons, List.filterMap_nil,
      evPre, evMid, evPost, mkEvent,
      tgt_f0, tgt_f1, tgt_f2, tgt_f3, tgt_f4, tgt_f5, tgt_f7, tgt_f8, tgt_f9,
      tgt_f12, tgt_f13, tgt_f14, tgt_f15, tgt_f16, tgt_f17, tgt_f18, tgt_f19]
    simp only [targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.targetAt,
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.targetAt,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt, fInst6]
    rw [sail_update_even _ hTgt_2, hTgt_reach]
    rfl
  have hda_f1 : dataAccessesAt s1 fInst1 = [⟨true, s0.reg 2#5 - 16#64, 8⟩] := by
    rw [show dataAccessesAt s1 fInst1 = [⟨true, s1.reg 2#5 + 32#64, 8⟩] from rfl, hs1_sp, h48_add32]
  have hda_f2 : dataAccessesAt s2 fInst2 = [⟨true, s0.reg 2#5 - 48#64, 8⟩] := by
    rw [show dataAccessesAt s2 fInst2 = [⟨true, s2.reg 2#5, 8⟩] from rfl, hs2_reg, hs1_sp]
  have hda_f3 : dataAccessesAt s3 fInst3 = [⟨true, s0.reg 2#5 - 40#64, 8⟩] := by
    rw [show dataAccessesAt s3 fInst3 = [⟨true, s3.reg 2#5 + 8#64, 8⟩] from rfl, hs3_reg, hs1_sp, h48_add8]
  have hda_f7 : dataAccessesAt fc0Cpu fInst7 = [⟨false, s0.reg 2#5 - 48#64, 8⟩] := by
    rw [show dataAccessesAt fc0Cpu fInst7 = [⟨false, fc0Cpu.reg 2#5, 8⟩] from rfl, hfc0_sp']
  have hda_f8 : dataAccessesAt s8 fInst8 = [⟨false, s0.reg 2#5 - 40#64, 8⟩] := by
    rw [show dataAccessesAt s8 fInst8 = [⟨false, s8.reg 2#5 + 8#64, 8⟩] from rfl, hs8_sp, h48_add8]
  have hda_f9 : dataAccessesAt s9 fInst9 = [⟨false, s0.reg 2#5 - 32#64, 8⟩] := by
    rw [show dataAccessesAt s9 fInst9 = [⟨false, s9.reg 2#5 + 16#64, 8⟩] from rfl, hs9_sp, h48_add16]
  have hda_f13 : dataAccessesAt s13 fInst13 =
      [⟨false, BitVec.ofNat 64 state + BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset p), 8⟩] := by
    rw [show dataAccessesAt s13 fInst13 = [⟨false, s13.reg 17#5, 8⟩] from rfl, hs13_a7, BitVec.ofNat_add]
  have hda_f15 : dataAccessesAt s15 fInst15 = [⟨true, s0.reg 11#5, 8⟩] := by
    rw [show dataAccessesAt s15 fInst15 = [⟨true, s15.reg 11#5 + 0#64, 8⟩] from rfl, BitVec.add_zero, hs15_a1]
  have hda_f17 : dataAccessesAt s17 fInst17 = [⟨false, s0.reg 2#5 - 16#64, 8⟩] := by
    rw [show dataAccessesAt s17 fInst17 = [⟨false, s17.reg 2#5 + 32#64, 8⟩] from rfl, hs17_sp, h48_add32]
  have hda_f0 : dataAccessesAt s0 fInst0 = [] := rfl
  have hda_f4 : dataAccessesAt s4 fInst4 = [] := rfl
  have hda_f5 : dataAccessesAt s5 (fInst5 hi0) = [] := rfl
  have hda_f6 : dataAccessesAt s6 (fInst6 lo0) = [] := rfl
  have hda_f12 : dataAccessesAt s12 fInst12 = [] := rfl
  have hda_f14 : dataAccessesAt s14 fInst14 = [] := rfl
  have hda_f16 : dataAccessesAt s16 fInst16 = [] := rfl
  have hda_f18 : dataAccessesAt s18 fInst18 = [] := rfl
  have hda_f19 : dataAccessesAt s19 fInst19 = [] := rfl
  have hRdFd : ((evsFd.flatMap Event.accesses).filter fun da => !da.write) =
      [⟨false, BitVec.ofNat 64 state + 48#64, 8⟩,
       ⟨false, s0.reg 2#5 - 112#64, 8⟩,
       ⟨false, s0.reg 2#5 - 96#64, 8⟩,
       ⟨false, s0.reg 2#5 - 88#64, 8⟩,
       ⟨false, s0.reg 2#5 - 80#64, 8⟩,
       ⟨false, s0.reg 2#5 - 64#64, 8⟩,
       ⟨false, s0.reg 2#5 - 48#64, 8⟩,
       ⟨false, s0.reg 2#5 - 40#64, 8⟩,
       ⟨false, s0.reg 2#5 - 32#64, 8⟩,
       ⟨false, BitVec.ofNat 64 state + BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset p), 8⟩,
       ⟨false, s0.reg 2#5 - 16#64, 8⟩] := by
    dsimp only [evsFd]
    simp only [List.flatMap_append, List.filter_append, hRdC0, hRdOff]
    simp only [evPre, evMid, evPost, mkEvent, hda_f1, hda_f2, hda_f3, hda_f7, hda_f8, hda_f9, hda_f13, hda_f15, hda_f17]
    simp only [hda_f0, hda_f4, hda_f5, hda_f6, hda_f12, hda_f14, hda_f16, hda_f18, hda_f19]
    simp [hs7_sp, hs7_a0,
      show s0.reg 2#5 - 48#64 - 64#64 = s0.reg 2#5 - 112#64 from by rw [BitVec.sub_sub]; rfl,
      show s0.reg 2#5 - 48#64 - 48#64 = s0.reg 2#5 - 96#64 from by rw [BitVec.sub_sub]; rfl,
      show s0.reg 2#5 - 48#64 - 40#64 = s0.reg 2#5 - 88#64 from by rw [BitVec.sub_sub]; rfl,
      show s0.reg 2#5 - 48#64 - 32#64 = s0.reg 2#5 - 80#64 from by rw [BitVec.sub_sub]; rfl,
      show s0.reg 2#5 - 48#64 - 16#64 = s0.reg 2#5 - 64#64 from by rw [BitVec.sub_sub]; rfl]
  have hWrFd : ((evsFd.flatMap Event.accesses).filter fun da => da.write) =
      [⟨true, s0.reg 2#5 - 16#64, 8⟩,
       ⟨true, s0.reg 2#5 - 48#64, 8⟩,
       ⟨true, s0.reg 2#5 - 40#64, 8⟩,
       ⟨true, s0.reg 2#5 - 64#64, 8⟩,
       ⟨true, s0.reg 2#5 - 96#64, 8⟩,
       ⟨true, s0.reg 2#5 - 112#64, 8⟩,
       ⟨true, s0.reg 2#5 - 88#64, 8⟩,
       ⟨true, s0.reg 2#5 - 80#64, 8⟩,
       ⟨true, s0.reg 2#5 - 32#64, 8⟩,
       ⟨true, s0.reg 11#5, 8⟩] := by
    dsimp only [evsFd]
    simp only [List.flatMap_append, List.filter_append, hWrC0, hWrOff]
    simp only [evPre, evMid, evPost, mkEvent, hda_f1, hda_f2, hda_f3, hda_f7, hda_f8, hda_f9, hda_f13, hda_f15, hda_f17]
    simp only [hda_f0, hda_f4, hda_f5, hda_f6, hda_f12, hda_f14, hda_f16, hda_f18, hda_f19]
    simp [hs7_sp, hs7_a1, tmpAddr,
      show s0.reg 2#5 - 48#64 - 64#64 = s0.reg 2#5 - 112#64 from by rw [BitVec.sub_sub]; rfl,
      show s0.reg 2#5 - 48#64 - 48#64 = s0.reg 2#5 - 96#64 from by rw [BitVec.sub_sub]; rfl,
      show s0.reg 2#5 - 48#64 - 40#64 = s0.reg 2#5 - 88#64 from by rw [BitVec.sub_sub]; rfl,
      show s0.reg 2#5 - 48#64 - 32#64 = s0.reg 2#5 - 80#64 from by rw [BitVec.sub_sub]; rfl,
      show s0.reg 2#5 - 48#64 - 16#64 = s0.reg 2#5 - 64#64 from by rw [BitVec.sub_sub]; rfl]
  have hSpFd : ∀ ev ∈ evsFd, ev.sp = s0.reg 2#5 ∨ ev.sp = s0.reg 2#5 - 48#64 ∨
      ev.sp = s0.reg 2#5 - 96#64 ∨ ev.sp = s0.reg 2#5 - 112#64 := fun ev hev => by
    simp only [evsFd, evPre, evMid, evPost, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (((((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hc0) | (rfl | rfl | rfl)) | hoff) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hs1_sp)
    · exact Or.inr (Or.inl ((hs2_reg 2#5).trans hs1_sp))
    · exact Or.inr (Or.inl ((hs3_reg 2#5).trans hs1_sp))
    · exact Or.inr (Or.inl ((hs4_reg 2#5).trans hs1_sp))
    · exact Or.inr (Or.inl hs5_sp)
    · exact Or.inr (Or.inl hs6_sp)
    · rcases hSpC0_ev ev hc0 with h | h | h
      · exact Or.inr (Or.inl (h.trans hs7_sp))
      · exact Or.inr (Or.inr (Or.inl (by rw [h, hs7_sp, BitVec.sub_sub]; rfl)))
      · exact Or.inr (Or.inr (Or.inr (by rw [h, hs7_sp, BitVec.sub_sub]; rfl)))
    · exact Or.inr (Or.inl hfc0_sp')
    · exact Or.inr (Or.inl hs8_sp)
    · exact Or.inr (Or.inl hs9_sp)
    · exact Or.inr (Or.inl ((hSpOff ev hoff).trans hs10_sp))
    · exact Or.inr (Or.inl hs12_sp)
    · exact Or.inr (Or.inl ((hs13_other 2#5 (by decide)).trans hs12_sp))
    · exact Or.inr (Or.inl ((hs14_other 2#5 (by decide)).trans ((hs13_other 2#5 (by decide)).trans hs12_sp)))
    · exact Or.inr (Or.inl ((hs15_other 2#5 (by decide)).trans ((hs14_other 2#5 (by decide)).trans ((hs13_other 2#5 (by decide)).trans hs12_sp))))
    · exact Or.inr (Or.inl ((hs16_reg 2#5).trans ((hs15_other 2#5 (by decide)).trans ((hs14_other 2#5 (by decide)).trans ((hs13_other 2#5 (by decide)).trans hs12_sp)))))
    · exact Or.inr (Or.inl hs17_sp)
    · exact Or.inr (Or.inl ((hs18_other 2#5 (by decide)).trans hs17_sp))
    · exact Or.inl hs19_sp
  exact ⟨m20, s20, evsFd, hLiftFd, hb20, ha20', hs20_pc, hs20_sp, hs20_a0, hs20_out, hs20_unch, hs20_cs,
    hLenFd, hSpFd, hTgtFd, hRdFd, hWrFd⟩


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hpreset : HasCalleePreset e a.preset) :
    ∃ fSail fCpu evs,
      SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      dataBytes e false evs =
        (DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩ ++
         DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset a.preset), 8⟩).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs = DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ ∧
      calls e evs = ["lantern_get_finality_delay", "lantern_get_previous_epoch", "lantern_get_current_epoch",
                     "lantern_compute_epoch_at_slot", "lantern_saturating_sub"] ∧
      evs.length = (if 1 < GetCurrentEpoch.ref a.preset m a.state then 72 else 71) := by
  rcases hpreset with ⟨hText, hEntry, hBoard, hView, _hImgRead, hRamWin, _,
    fdBase, c0Base, c1Base, c2Base, c3Base, hiFd, hi0, hi1, hi2, hi3, loFd, lo0, lo1, lo2, lo3, _,
    hNameFd, hName0, hName1, hName2, hName3, hReachFd, hReach0, hReach1, hReach2, hReach3, hPlaced,
    hWinFd, hAlignFd, hCRFd, hPropsFd, hCodeFd,
    hWin0, hAlign0, hCR0, hProps0, hCode0,
    hWin1, hAlign1, hCR1, hProps1, hCode1,
    hWin3, hAlign3, hCR3, hProps3, hCode3,
    hWin2, hAlign2, hCR2, hProps2, hCode2⟩
  have hPlacedVal : _ := hPlaced ▸ hadm.placed
  rcases hPlacedVal with ⟨hWinMain, hAlignMain, hCRMain, hCodeMain⟩
  rcases hent with ⟨hs_align, hs_fit, ho_align, ho_fit, _hApart, hFinLe⟩
  have hmin_pos : 0 < GetCurrentEpoch.beaconStateMinBytes a.preset := by
    have := beaconStateMinBytes_ge56 a.preset; omega
  have hs_lt : a.state < 2 ^ 64 := by unfold Fits at hs_fit; omega
  have ho_lt : a.out < 2 ^ 64 := by unfold Fits at ho_fit; omega
  have hWinOut : RAMWindow (BitVec.ofNat 64 a.out) 8 := by
    have h1 := (hadm.writePerm (BitVec.ofNat 64 a.out) (by
      change Within a.out 8 _; unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt]; omega)).1
    have h2 := (hadm.writePerm (BitVec.ofNat 64 (a.out + 7)) (by
      change Within a.out 8 _; unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at ho_fit; omega)]; omega)).1
    have w1 := hRamWin _ h1
    have w2 := hRamWin _ h2
    unfold RAMWindow at w1 w2 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt] at w1 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at ho_fit; omega)] at w2
    omega
  have hOutAlign : (BitVec.ofNat 64 a.out).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt]; exact ho_align
  have hSp : 0x80000000 + 144 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := hadm.stackRAM
  have hSp16 : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  have hSb : e.bound = 144 := hadm.stackBound
  have hPc0 : e.cpu.pc = e.base + 0#64 := by
    have := hadm.pc; rw [hEntry] at this; exact this
  have ha0_eq : e.cpu.reg 10#5 = BitVec.ofNat 64 a.state := by
    have h := hadm.argRegs 0 (by simp [argsList]); simpa [argsList] using h
  have ha1_eq : e.cpu.reg 11#5 = BitVec.ofNat 64 a.out := by
    have h := hadm.argRegs 1 (by simp [argsList]); simpa [argsList] using h
  have hMem0 : e.cpu.mem = m := funext hadm.memory
  have hb0 : ScalarBoard e.sail := hBoard ▸ hadm.board
  have ha0 : StateAgrees e.canRead e.sail e.cpu := hView ▸ hadm.view
  have hSpCR : ∀ q, (e.cpu.reg 2#5).toNat - 144 ≤ q → q < (e.cpu.reg 2#5).toNat →
      e.canRead (addr q) 1 = true := fun q hq1 hq2 => by
    apply (hadm.stackPerm (addr q) _).1
    unfold stack; rw [hSb, show (2 : Reg) = 2#5 from rfl, show (addr q).toNat = q from by simp [addr]; omega]; exact ⟨hq1, hq2⟩
  have hSpCW : ∀ q, Within ((e.cpu.reg 2#5).toNat - 144) 144 q → e.canWrite q 1 = true := fun q hq => by
    apply (hadm.stackPerm q _).2
    unfold stack; rw [hSb, show (2 : Reg) = 2#5 from rfl]; unfold Within at hq; exact ⟨hq.1, by omega⟩
  have hStkWin : ∀ k, 8 ≤ k → k ≤ 144 → RAMWindow (e.cpu.reg 2#5 - BitVec.ofNat 64 k) 8 :=
    fun k hk1 hk2 => stkWin8 hSp hk1 hk2
  have hStkAlign : ∀ k, k % 8 = 0 → k ≤ 144 → (e.cpu.reg 2#5 - BitVec.ofNat 64 k).toNat % 8 = 0 :=
    fun k hk0 hk2 => stkAlign8 hSp16 hk0 (by omega)
  have hStkWithin : ∀ k, 8 ≤ k → k ≤ 144 → ∀ q, Within (e.cpu.reg 2#5 - BitVec.ofNat 64 k).toNat 8 q →
      stack e q := fun k hk1 hk2 q hq => by
    unfold Within at hq; unfold stack; rw [hSb, show (2 : Reg) = 2#5 from rfl]
    rw [sp_sub_toNat (bound := 144) (by omega) hk2] at hq; omega
  have hSpanMain : ∀ d' off', off' + d' ≤ 36 →
      canReadSpan e.canRead (e.base + BitVec.ofNat 64 off') d' = true := fun d' off' hd => by
    apply canReadSpan_of; intro j hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hCRMain (off' + j) (by omega)
  let codeFn := linkedByte hiFd loFd
  have hDisjMain_stk : ∀ k, 8 ≤ k → k ≤ 144 → ∀ i < 36, ∀ j < 8,
      e.base + BitVec.ofNat 64 i ≠ (e.cpu.reg 2#5 - BitVec.ofNat 64 k) + BitVec.ofNat 64 j :=
    fun k hk1 hk2 i hi => disj_code_of_within e.base 36 hWinMain _ 8 (hStkWin k hk1 hk2)
      (fun q hq => by
        have hst := hStkWithin k hk1 hk2 q hq
        intro him; exact (hadm.stackApart q hst).1 (by unfold image; rw [hText]; exact him)) i hi
  have hDisjMain_out : ∀ i < 36, ∀ j < 8,
      e.base + BitVec.ofNat 64 i ≠ BitVec.ofNat 64 a.out + BitVec.ofNat 64 j :=
    disj_code_of_within e.base 36 hWinMain _ 8 hWinOut (fun q hq him =>
      hadm.dataApart q (by change Within a.out 8 q; unfold Within at hq ⊢; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt] at hq; exact hq)
        (by unfold image; rw [hText]; exact him))
  let tmpAddr := e.cpu.reg 2#5 - 24#64
  have h32_neg : (0xfe0#12 : BitVec 12).signExtend 64 = -32#64 := by decide
  have h32_add16 : ∀ sp : Addr, (sp - 32#64) + 16#64 = sp - 16#64 := bv_sub32_add16
  have h32_add8 : ∀ sp : Addr, (sp - 32#64) + 8#64 = sp - 24#64 := bv_sub32_add8
  have h32_add32 : ∀ sp : Addr, (sp - 32#64) + 32#64 = sp := bv_sub32_add32
  have hSp32_sub : (e.cpu.reg 2#5 - 32#64).toNat = (e.cpu.reg 2#5).toNat - 32 :=
    sp_sub_toNat (bound := 144) (by omega) (by decide)
  have hSp24_sub : tmpAddr.toNat = (e.cpu.reg 2#5).toNat - 24 :=
    sp_sub_toNat (bound := 144) (by omega) (by decide)
  have hSp16_sub : (e.cpu.reg 2#5 - 16#64).toNat = (e.cpu.reg 2#5).toNat - 16 :=
    sp_sub_toNat (bound := 144) (by omega) (by decide)
  -- Step 0: +0x00 c.addi sp, -32
  have hcw0 : (codeFn 1).append (codeFn 0) = 0x1101#16 := by simp [codeFn, linkedByte]; decide
  let exp0 : instruction := .Make_instruction_I (.ITYPE (0xfe0#12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp0 : (executeSupported i0).run (setNextPC e.sail (cpuAdvance e.cpu 2).pc) =
      .ok (.ExecuteAs exp0) (setNextPC e.sail (cpuAdvance e.cpu 2).pc) := rfl
  have hexec0 : (executeSupported exp0).run (setNextPC e.sail (cpuAdvance e.cpu 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC e.sail (cpuAdvance e.cpu 2).pc) 2#5 (e.cpu.reg 2#5 + (0xfe0#12 : BitVec 12).signExtend 64)) :=
    exec_ITYPE (setNextPC e.sail (cpuAdvance e.cpu 2).pc) e.cpu (ha0.regs.next _) 0xfe0#12 2#5 2#5 .ADDI
  have hSeq0 : cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (0xfe0#12 : BitVec 12).signExtend 64) = cpuStep e.cpu i0 := by
    simp only [cpuStep, i0]; rw [h32_neg, ← BitVec.sub_eq_add_neg]
  obtain ⟨m1, hm1, hb1, ha1⟩ := step_rvc_gpr e.sail e.cpu hb0 ha0 e.base 36 36 codeFn 0 (by decide) (by decide) (by decide)
    hWinMain hAlignMain hSpanMain hCodeMain hPc0 0x1101#16 hcw0 (by decide) i0 exp0 2#5
    (e.cpu.reg 2#5 + (0xfe0#12 : BitVec 12).signExtend 64) (by decide) (dec_rvc_addi_sp_neg32 e.sail hb0) hexp0 hexec0 hSeq0
  obtain ⟨s1, hs1_val⟩ : ∃ s1, s1 = cpuStep e.cpu i0 := ⟨_, rfl⟩
  have hs1_def : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (0xfe0#12 : BitVec 12).signExtend 64) :=
    hs1_val.trans hSeq0.symm
  have hs1_pc : s1.pc = e.base + 2#64 := by rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPc0, BitVec.add_zero]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), h32_neg, ← BitVec.sub_eq_add_neg]
  have hs1_other : ∀ r : Reg, r ≠ 2#5 → s1.reg r = e.cpu.reg r := fun r hr => by
    rw [hs1_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def]; rfl
  have ha1' : StateAgrees e.canRead m1 s1 := hs1_val ▸ ha1
  -- Step 1: +0x02 c.sdsp ra, 16(sp)
  have hcw1 : (codeFn 3).append (codeFn 2) = 0xe806#16 := by simp [codeFn, linkedByte]; decide
  have hexp1 : (executeSupported i1).run (setNextPC m1 (cpuAdvance s1 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (16#12, .Regidx 1#5, .Regidx 2#5, 8))))
        (setNextPC m1 (cpuAdvance s1 2).pc) := rfl
  have hsp1_16 : s1.reg 2#5 + (16#12 : BitVec 12).signExtend 64 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs1_sp, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, h32_add16]
  have hSeq1 : { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + (16#12 : BitVec 12).signExtend 64) (s1.reg 1#5) } =
      cpuStep s1 i1 := by
    simp only [cpuStep, i1]; rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl]
  obtain ⟨m2, hm2, hb2, ha2⟩ := step_rvc_store8 m1 s1 hb1 ha1' e.base 36 36 codeFn 2 (by decide) (by decide) (by decide)
    hWinMain hAlignMain hSpanMain (hs1_mem ▸ hCodeMain) hs1_pc 0xe806#16 hcw1 (by decide) i1 1#5 2#5 16#12
    (fun h => by omega) (dec_rvc_sdsp_ra16 m1 hb1) hexp1
    (hsp1_16 ▸ hStkWin 16 (by decide) (by decide))
    (hsp1_16 ▸ hStkAlign 16 (by decide) (by decide)) hSeq1
  obtain ⟨s2, hs2_val⟩ : ∃ s2, s2 = cpuStep s1 i1 := ⟨_, rfl⟩
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + (16#12 : BitVec 12).signExtend 64) (s1.reg 1#5) } :=
    hs2_val.trans hSeq1.symm
  have hs2_pc : s2.pc = e.base + 4#64 := by rw [hs2_def, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_reg : ∀ r : Reg, s2.reg r = s1.reg r := fun r => by rw [hs2_def]; rfl
  have hs2_mem : s2.mem = store64Mem e.cpu.mem (e.cpu.reg 2#5 - 16#64) (e.cpu.reg 1#5) := by
    rw [hs2_def, hs1_mem, hsp1_16, hs1_other 1#5 (by decide)]
  have ha2' : StateAgrees e.canRead m2 s2 := hs2_val ▸ ha2
  have hCode2_main : ∀ i < 36, s2.mem (e.base + BitVec.ofNat 64 i) = codeFn i :=
    hs2_mem ▸ code_after_store64 e.cpu.mem e.base _ _ 36 codeFn (hStkWin 16 (by decide) (by decide)) hCodeMain (hDisjMain_stk 16 (by decide) (by decide))
  -- Step 2: +0x04 c.sdsp a1, 0(sp)
  have hcw2 : (codeFn 5).append (codeFn 4) = 0xe02e#16 := by simp [codeFn, linkedByte]; decide
  have hexp2 : (executeSupported i2).run (setNextPC m2 (cpuAdvance s2 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 11#5, .Regidx 2#5, 8))))
        (setNextPC m2 (cpuAdvance s2 2).pc) := rfl
  have hsp2_0 : s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs2_reg, hs1_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hSeq2 : { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64) (s2.reg 11#5) } =
      cpuStep s2 i2 := by
    simp only [cpuStep, i2]; rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m3, hm3, hb3, ha3⟩ := step_rvc_store8 m2 s2 hb2 ha2' e.base 36 36 codeFn 4 (by decide) (by decide) (by decide)
    hWinMain hAlignMain hSpanMain hCode2_main hs2_pc 0xe02e#16 hcw2 (by decide) i2 11#5 2#5 0#12
    (fun _ => by decide) (dec_rvc_sdsp_a1_0 m2 hb2) hexp2
    (hsp2_0 ▸ hStkWin 32 (by decide) (by decide))
    (hsp2_0 ▸ hStkAlign 32 (by decide) (by decide)) hSeq2
  obtain ⟨s3, hs3_val⟩ : ∃ s3, s3 = cpuStep s2 i2 := ⟨_, rfl⟩
  have hs3_def : s3 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64) (s2.reg 11#5) } :=
    hs3_val.trans hSeq2.symm
  have hs3_pc : s3.pc = e.base + 6#64 := by rw [hs3_def, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
  have hs3_reg : ∀ r : Reg, s3.reg r = s1.reg r := fun r => by rw [hs3_def]; exact hs2_reg r
  have hs3_mem : s3.mem = store64Mem s2.mem (e.cpu.reg 2#5 - 32#64) (BitVec.ofNat 64 a.out) := by
    rw [hs3_def, hsp2_0, hs2_reg 11#5, hs1_other 11#5 (by decide), ha1_eq]
  have ha3' : StateAgrees e.canRead m3 s3 := hs3_val ▸ ha3
  have hCode3_main : ∀ i < 36, s3.mem (e.base + BitVec.ofNat 64 i) = codeFn i :=
    hs3_mem ▸ code_after_store64 s2.mem e.base _ _ 36 codeFn (hStkWin 32 (by decide) (by decide)) hCode2_main (hDisjMain_stk 32 (by decide) (by decide))
  -- Step 3: +0x06 c.addi4spn a1, sp, 8
  have hcw3 : (codeFn 7).append (codeFn 6) = 0x002c#16 := by simp [codeFn, linkedByte]; decide
  let exp3 : instruction := .Make_instruction_I (.ITYPE (8#12, .Regidx 2#5, .Regidx 11#5, .ADDI))
  have hexp3 : (executeSupported i3).run (setNextPC m3 (cpuAdvance s3 2).pc) =
      .ok (.ExecuteAs exp3) (setNextPC m3 (cpuAdvance s3 2).pc) := rfl
  have hexec3 : (executeSupported exp3).run (setNextPC m3 (cpuAdvance s3 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m3 (cpuAdvance s3 2).pc) 11#5 (s3.reg 2#5 + 8#64)) := by
    simpa [exp3] using exec_ITYPE (setNextPC m3 (cpuAdvance s3 2).pc) s3 (ha3'.regs.next _) 8#12 2#5 11#5 .ADDI
  have hSeq3 : cpuPut (cpuAdvance s3 2) 11#5 (s3.reg 2#5 + 8#64) = cpuStep s3 i3 := rfl
  obtain ⟨m4, hm4, hb4, ha4⟩ := step_rvc_gpr m3 s3 hb3 ha3' e.base 36 36 codeFn 6 (by decide) (by decide) (by decide)
    hWinMain hAlignMain hSpanMain hCode3_main hs3_pc 0x002c#16 hcw3 (by decide) i3 exp3 11#5 _
    (fun h => by omega) (dec_rvc_addi4spn_a1_8 m3 hb3) hexp3 hexec3 hSeq3
  obtain ⟨s4, hs4_val⟩ : ∃ s4, s4 = cpuStep s3 i3 := ⟨_, rfl⟩
  have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 11#5 (s3.reg 2#5 + 8#64) := hs4_val.trans hSeq3.symm
  have hs4_pc : s4.pc = e.base + 8#64 := by rw [hs4_def, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs3_reg, hs1_sp]
  have hs4_a0 : s4.reg 10#5 = BitVec.ofNat 64 a.state := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs3_reg, hs1_other 10#5 (by decide), ha0_eq]
  have hs4_a1 : s4.reg 11#5 = tmpAddr := by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs3_reg, hs1_sp, h32_add8]
  have hs4_other : ∀ r : Reg, r ≠ 11#5 → s4.reg r = s3.reg r := fun r hr => by
    rw [hs4_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_def]; rfl
  have ha4' : StateAgrees e.canRead m4 s4 := hs4_val ▸ ha4
  -- Steps 4, 5: +0x08 auipc + jalr to fdBase
  obtain ⟨m5, m6, hm5, hb5, ha5, hm6, hb6, ha6, hs6_pc, hs6_ra, hs6_other, hs6_mem⟩ :=
    step_base_auipc_jalr m4 s4 hb4 ha4' e.base 36 36 codeFn 8 (by decide) (by decide) (by decide)
      hWinMain hAlignMain hSpanMain (hs4_mem ▸ hCode3_main) hs4_pc hiFd loFd fdBase
      (by simp [codeFn, linkedByte, auipcWord])
      (by simp [codeFn, linkedByte, auipcWord])
      (by simp [codeFn, linkedByte, auipcWord])
      (by simp [codeFn, linkedByte, auipcWord])
      (by simp [codeFn, linkedByte, jalrWord])
      (by simp [codeFn, linkedByte, jalrWord])
      (by simp [codeFn, linkedByte, jalrWord])
      (by simp [codeFn, linkedByte, jalrWord])
      hReachFd hAlignFd
  obtain ⟨s5, hs5_val⟩ : ∃ s5, s5 = cpuStep s4 (i4 hiFd) := ⟨_, rfl⟩
  have ha5' : StateAgrees e.canRead m5 s5 := hs5_val ▸ ha5
  obtain ⟨s6, hs6_val⟩ : ∃ s6, s6 = cpuStep s5 (i5 loFd) := ⟨_, rfl⟩
  have hs6_pc' : s6.pc = fdBase := hs6_val ▸ hs5_val ▸ hs6_pc
  have hs6_ra' : s6.reg 1#5 = e.base + 16#64 := hs6_val ▸ hs5_val ▸ hs6_ra
  have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 - 32#64 := (hs6_val ▸ hs5_val ▸ hs6_other 2#5 (by decide)).trans hs4_sp
  have hs6_a0 : s6.reg 10#5 = BitVec.ofNat 64 a.state := (hs6_val ▸ hs5_val ▸ hs6_other 10#5 (by decide)).trans hs4_a0
  have hs6_a1 : s6.reg 11#5 = tmpAddr := (hs6_val ▸ hs5_val ▸ hs6_other 11#5 (by decide)).trans hs4_a1
  have hs6_mem' : s6.mem = s3.mem := ((hs6_val ▸ hs5_val ▸ hs6_mem).trans hs4_mem)
  have ha6' : StateAgrees e.canRead m6 s6 := hs6_val ▸ hs5_val ▸ ha6
  have hs5_def' : s5 = cpuPut (cpuAdvance s4 4) 1#5 (s4.pc + (hiFd +++ 0#12).signExtend 64) := hs5_val
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs5_def', cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hs4_sp]
  have hs5_ra : s5.reg 1#5 = e.base + 8#64 + hiFd.signExtend 64 <<< 12 := by
    rw [hs5_def', cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hs4_pc, signExtend_auipc_shift]
  have hs6_mem_unchanged : ∀ q, ¬stack e q → s6.mem q = m q := fun q hns => by
    have hnw32 : ¬Within (e.cpu.reg 2#5 - 32#64).toNat 8 q := fun hw => hns (hStkWithin 32 (by decide) (by decide) q hw)
    have hnw16 : ¬Within (e.cpu.reg 2#5 - 16#64).toNat 8 q := fun hw => hns (hStkWithin 16 (by decide) (by decide) q hw)
    rw [hs6_mem', hs3_mem, memWrite64_outside_addr _ _ _ (hStkWin 32 (by decide) (by decide)).noWrap q hnw32,
      hs2_mem, memWrite64_outside_addr _ _ _ (hStkWin 16 (by decide) (by decide)).noWrap q hnw16, hMem0]
  have hStkWithinFd : ∀ q, Within ((s6.reg 2#5).toNat - 112) 112 q → stack e q := fun q hq => by
    unfold Within at hq; unfold stack; rw [hSb, show (2 : Reg) = 2#5 from rfl, hs6_sp, hSp32_sub] at *; omega
  have hs6_codeFd : ∀ i < (fdPresetBytes a.preset).size, s6.mem (fdBase + BitVec.ofNat 64 i) = fdLinkedByte a.preset hi0 lo0 i := fun i hi => by
    have hfd : Within fdBase.toNat (fdTextAlignedBytes a.preset) (fdBase + BitVec.ofNat 64 i) := by
      unfold Within; have := hWinFd.noWrap; rw [addr_add_toNat (by have := fdPresetBytes_size_le_aligned a.preset; omega)]
      have := fdPresetBytes_size_le_aligned a.preset; omega
    rw [hs6_mem_unchanged _ (hPropsFd _ hfd).2.1, ← hMem0]; exact hCodeFd i hi
  have hs6_code0 : ∀ i < 40, s6.mem (c0Base + BitVec.ofNat 64 i) =
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    have hc0 : Within c0Base.toNat 40 (c0Base + BitVec.ofNat 64 i) := by
      unfold Within; have := hWin0.noWrap; rw [addr_add_toNat (by omega)]; omega
    rw [hs6_mem_unchanged _ (hProps0 _ hc0).2.1, ← hMem0]; exact hCode0 i hi
  have hs6_code1 : ∀ i < 22, s6.mem (c1Base + BitVec.ofNat 64 i) =
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte hi3 lo3 i := fun i hi => by
    have hc1 : Within c1Base.toNat 24 (c1Base + BitVec.ofNat 64 i) := by
      unfold Within; have := hWin1.noWrap; rw [addr_add_toNat (by omega)]; omega
    rw [hs6_mem_unchanged _ (hProps1 _ hc1).2.1, ← hMem0]; exact hCode1 i hi
  have hs6_code3 : ∀ i < 10, s6.mem (c3Base + BitVec.ofNat 64 i) = (CompBytes a.preset)[i]!.toBitVec := fun i hi => by
    have hc3 : Within c3Base.toNat 10 (c3Base + BitVec.ofNat 64 i) := by
      unfold Within; have := hWin3.noWrap; rw [addr_add_toNat (by omega)]; omega
    rw [hs6_mem_unchanged _ (hProps3 _ hc3).2.1, ← hMem0]; exact hCode3 i hi
  have hs6_code2 : ∀ i < 20, s6.mem (c2Base + BitVec.ofNat 64 i) =
      _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i := fun i hi => by
    have hc2 : Within c2Base.toNat 20 (c2Base + BitVec.ofNat 64 i) := by
      unfold Within; have := hWin2.noWrap; rw [addr_add_toNat (by omega)]; omega
    rw [hs6_mem_unchanged _ (hProps2 _ hc2).2.1, ← hMem0]; exact hCode2 i hi
  have hRa6_2 : (s6.reg 1#5).toNat % 2 = 0 := by
    rw [hs6_ra']; have := hWinMain.noWrap; rw [addr_add_toNat (by omega)]; omega
  have hSpFd : 0x80000000 + 112 ≤ (s6.reg 2#5).toNat ∧ (s6.reg 2#5).toNat ≤ 0x100000000 := by
    rw [hs6_sp, hSp32_sub]; omega
  have hSp16Fd : (s6.reg 2#5).toNat % 16 = 0 := by
    rw [hs6_sp, hSp32_sub]; omega
  have hSpCRFd : ∀ q, (s6.reg 2#5).toNat - 112 ≤ q → q < (s6.reg 2#5).toNat → e.canRead (addr q) 1 = true := by
    intro q hq1 hq2; rw [hs6_sp, hSp32_sub] at hq1 hq2; exact hSpCR q (by omega) (by omega)
  have hTmpWin : RAMWindow (s6.reg 11#5) 8 := hs6_a1.symm ▸ hStkWin 24 (by decide) (by decide)
  have hTmpAlign : (s6.reg 11#5).toNat % 8 = 0 := hs6_a1.symm ▸ hStkAlign 24 (by decide) (by decide)
  have hTmpDisjState : Apart (s6.reg 11#5).toNat 8 a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) := by
    rw [hs6_a1]; unfold Apart
    exact Classical.byContradiction fun hnot => by
      have h1 : ¬(tmpAddr.toNat + 8 ≤ a.state) := fun h => hnot (Or.inl (hSp24_sub ▸ h))
      have h2 : ¬(a.state + GetCurrentEpoch.beaconStateMinBytes a.preset ≤ tmpAddr.toNat) := fun h => hnot (Or.inr (hSp24_sub ▸ h))
      have hbad : ∃ q : Address, Within tmpAddr.toNat 8 q ∧ Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) q := by
        by_cases hle' : tmpAddr.toNat ≤ a.state
        · refine ⟨addr a.state, ?_, ?_⟩
          · unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt]; omega
          · unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt]; omega
        · refine ⟨tmpAddr, ?_, ?_⟩ <;> unfold Within <;> omega
      rcases hbad with ⟨q, hq1, hq2⟩
      exact (hadm.stackApart q (hStkWithin 24 (by decide) (by decide) q hq1)).2.1 hq2
  have hDisjStkFd : ∀ q, Within ((s6.reg 2#5).toNat - 112) 112 q →
      ¬Within fdBase.toNat (fdTextAlignedBytes a.preset) q ∧ ¬Within c0Base.toNat 40 q ∧
      ¬Within c1Base.toNat 24 q ∧ ¬Within c2Base.toNat 20 q ∧ ¬Within c3Base.toNat 10 q := fun q hq => by
    have hst := hStkWithinFd q hq
    exact ⟨(hPropsFd q · |>.2.1 hst), (hProps0 q · |>.2.1 hst), (hProps1 q · |>.2.1 hst), (hProps2 q · |>.2.1 hst), (hProps3 q · |>.2.1 hst)⟩
  have hDisjTmpFd : ∀ q, Within (s6.reg 11#5).toNat 8 q →
      ¬Within fdBase.toNat (fdTextAlignedBytes a.preset) q ∧ ¬Within c0Base.toNat 40 q ∧
      ¬Within c1Base.toNat 24 q ∧ ¬Within c2Base.toNat 20 q ∧ ¬Within c3Base.toNat 10 q := fun q hq => by
    rw [hs6_a1] at hq
    have hst := hStkWithin 24 (by decide) (by decide) q hq
    exact ⟨(hPropsFd q · |>.2.1 hst), (hProps0 q · |>.2.1 hst), (hProps1 q · |>.2.1 hst), (hProps2 q · |>.2.1 hst), (hProps3 q · |>.2.1 hst)⟩
  obtain ⟨fcFdSail, fcFdCpu, evsFd, hLiftFd, hbFd, haFd, hfcFd_pc, hfcFd_sp, _hfcFd_a0,
      hfcFd_tmp, hfcFd_mem_eq, hfcFd_cs, hLenFd, hSpFd_ev, hTgtFd, hRdFd, hWrFd⟩ :=
    fd_run e.calleeName m6 s6 a.preset m a.state fdBase c0Base c1Base c2Base c3Base hi0 hi1 hi2 hi3 lo0 lo1 lo2 lo3
      hb6 ha6' hRamWin hName0 hName1 hName2 hName3 hReach0 hReach1 hReach2 hReach3
      hWinFd hAlignFd hCRFd
      hs6_codeFd hWin0 hAlign0 hCR0
      (fun q hq => by have h := hProps0 q hq; exact ⟨h.1, fun hst => h.2.1 (hStkWithinFd q hst), h.2.2.2.1, h.2.2.2.2⟩)
      hs6_code0 hWin1 hAlign1 hCR1
      (fun q hq => by have h := hProps1 q hq; exact ⟨h.1, fun hst => h.2.1 (hStkWithinFd q hst), h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
      hs6_code1 hWin3 hAlign3 hCR3
      (fun q hq => by have h := hProps3 q hq; exact ⟨h.1, fun hst => h.2.1 (hStkWithinFd q hst), h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
      hs6_code3 hWin2 hAlign2 hCR2
      (fun q hq => by have h := hProps2 q hq; exact ⟨h.1, fun hst => h.2.1 (hStkWithinFd q hst), h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
      hs6_code2 hs6_pc' hRa6_2 hs6_a0 hSpFd hSp16Fd hSpCRFd
      (fun q hq => hSpCW q (by have hst := hStkWithinFd q hq; unfold stack at hst; rw [hSb, show (2 : Reg) = 2#5 from rfl] at hst; exact ⟨hst.1, by omega⟩)) hs_align hs_fit
      (fun q hq => hs6_mem_unchanged q (fun hst => (hadm.stackApart q hst).2.1 hq))
      (fun q hq => hadm.readPerm q hq)
      (fun q hst hq => (hadm.stackApart q (hStkWithinFd q hst)).2.1 hq)
      hTmpWin hTmpAlign
      (fun q hq => by have hst := hStkWithin 24 (by decide) (by decide) q (by rw [hs6_a1] at hq; exact hq); unfold stack at hst; rw [hSb, show (2 : Reg) = 2#5 from rfl] at hst; exact hSpCW q ⟨hst.1, by omega⟩)
      (fun q hst hw => by
        rw [hs6_a1] at hw; unfold Within at hw hst; rw [hs6_sp, hSp32_sub] at hst; rw [hSp24_sub] at hw; omega)
      hTmpDisjState hFinLe hDisjStkFd hDisjTmpFd
  have hfcFd_pc' : fcFdCpu.pc = e.base + 16#64 := hfcFd_pc.trans hs6_ra'
  have hfcFd_sp' : fcFdCpu.reg 2#5 = e.cpu.reg 2#5 - 32#64 := hfcFd_sp.trans hs6_sp
  have hfcFd_nonstk : ∀ q, ¬stack e q → fcFdCpu.mem q = m q := fun q hns => by
    rw [hfcFd_mem_eq q (fun hw => hns (hStkWithin 24 (by decide) (by decide) q (by rw [hs6_a1] at hw; exact hw)))
      (fun hst => hns (hStkWithinFd q hst))]
    exact hs6_mem_unchanged q hns
  have hfcFd_tmp' : read64Mem fcFdCpu.mem tmpAddr =
      BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state) :=
    hs6_a1 ▸ hfcFd_tmp
  have hfcFd_sp32 : read64Mem fcFdCpu.mem (e.cpu.reg 2#5 - 32#64) = BitVec.ofNat 64 a.out := by
    have hsame : ∀ j < 8, fcFdCpu.mem ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j) =
        s6.mem ((e.cpu.reg 2#5 - 32#64) + BitVec.ofNat 64 j) := fun j hj =>
      hfcFd_mem_eq _
        (by rw [hs6_a1]
            exact disj_win8_of_apart tmpAddr _ (hStkWin 24 (by decide) (by decide)) (hStkWin 32 (by decide) (by decide))
              (by right; rw [hSp32_sub, hSp24_sub]; omega) j hj)
        (by unfold Within; rw [hs6_sp, hSp32_sub]
            have := (hStkWin 32 (by decide) (by decide)).noWrap; rw [addr_add_toNat (by omega), hSp32_sub]; omega)
    have hr64 : read64Mem fcFdCpu.mem (e.cpu.reg 2#5 - 32#64) = read64Mem s6.mem (e.cpu.reg 2#5 - 32#64) := by
      have h0 : fcFdCpu.mem (e.cpu.reg 2#5 - 32#64) = s6.mem (e.cpu.reg 2#5 - 32#64) := by simpa using hsame 0 (by decide)
      simp only [read64Mem, h0, hsame 1 (by decide), hsame 2 (by decide), hsame 3 (by decide),
        hsame 4 (by decide), hsame 5 (by decide), hsame 6 (by decide), hsame 7 (by decide)]
    rw [hr64, hs6_mem', hs3_mem, read64Mem_store64Mem_self _ _ _ (hStkWin 32 (by decide) (by decide))]
  have hfcFd_sp16 : read64Mem fcFdCpu.mem (e.cpu.reg 2#5 - 16#64) = e.cpu.reg 1#5 := by
    have hsame : ∀ j < 8, fcFdCpu.mem ((e.cpu.reg 2#5 - 16#64) + BitVec.ofNat 64 j) =
        s6.mem ((e.cpu.reg 2#5 - 16#64) + BitVec.ofNat 64 j) := fun j hj =>
      hfcFd_mem_eq _
        (by rw [hs6_a1]
            exact disj_win8_of_apart tmpAddr _ (hStkWin 24 (by decide) (by decide)) (hStkWin 16 (by decide) (by decide))
              (by left; rw [hSp16_sub, hSp24_sub]; omega) j hj)
        (by unfold Within; rw [hs6_sp, hSp32_sub]
            have := (hStkWin 16 (by decide) (by decide)).noWrap; rw [addr_add_toNat (by omega), hSp16_sub]; omega)
    have hr64 : read64Mem fcFdCpu.mem (e.cpu.reg 2#5 - 16#64) = read64Mem s6.mem (e.cpu.reg 2#5 - 16#64) := by
      have h0 : fcFdCpu.mem (e.cpu.reg 2#5 - 16#64) = s6.mem (e.cpu.reg 2#5 - 16#64) := by simpa using hsame 0 (by decide)
      simp only [read64Mem, h0, hsame 1 (by decide), hsame 2 (by decide), hsame 3 (by decide),
        hsame 4 (by decide), hsame 5 (by decide), hsame 6 (by decide), hsame 7 (by decide)]
    rw [hr64, hs6_mem', hs3_mem,
      read64Mem_outside _ _ _ (hStkWin 32 (by decide) (by decide)).noWrap _
        (disj_win8_of_apart (e.cpu.reg 2#5 - 32#64) _ (hStkWin 32 (by decide) (by decide)) (hStkWin 16 (by decide) (by decide))
          (by left; rw [hSp32_sub, hSp16_sub]; omega)),
      hs2_mem, read64Mem_store64Mem_self _ _ _ (hStkWin 16 (by decide) (by decide))]
  have hCode_fcFd_main : ∀ i < 36, fcFdCpu.mem (e.base + BitVec.ofNat 64 i) = codeFn i := fun i hi => by
    have himg : image e (e.base + BitVec.ofNat 64 i) := by
      unfold image Within; rw [hText, show bytes0.size = 36 from rfl]; have := hWinMain.noWrap; rw [addr_add_toNat (by omega)]; omega
    rw [hfcFd_nonstk _ (fun hst => (hadm.stackApart _ hst).1 himg), ← hMem0]; exact hCodeMain i hi
  have hStkCR32 : canReadSpan e.canRead (e.cpu.reg 2#5 - 32#64) 8 = true := stkCanRead8 hSp hSpCR (by decide) (by decide)
  have hStkCR24 : canReadSpan e.canRead tmpAddr 8 = true := stkCanRead8 hSp hSpCR (by decide) (by decide)
  have hStkCR16 : canReadSpan e.canRead (e.cpu.reg 2#5 - 16#64) 8 = true := stkCanRead8 hSp hSpCR (by decide) (by decide)
  -- Step 6: +0x10 c.ldsp a2, 8(sp)
  have hcw6 : (codeFn 17).append (codeFn 16) = 0x6622#16 := by simp [codeFn, linkedByte]; decide
  have hexp6 : (executeSupported i6).run (setNextPC fcFdSail (cpuAdvance fcFdCpu 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (8#12, .Regidx 2#5, .Regidx 12#5, false, 8))))
        (setNextPC fcFdSail (cpuAdvance fcFdCpu 2).pc) := rfl
  have hsp6_8 : fcFdCpu.reg 2#5 + (8#12 : BitVec 12).signExtend 64 = tmpAddr := by
    rw [hfcFd_sp', show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, h32_add8]
  have hSeq6 : cpuPut (cpuAdvance fcFdCpu 2) 12#5 (read64Mem fcFdCpu.mem (fcFdCpu.reg 2#5 + (8#12 : BitVec 12).signExtend 64)) =
      cpuStep fcFdCpu i6 := by
    simp only [cpuStep, i6]; rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl]
  obtain ⟨m7, hm7, hb7, ha7⟩ := step_rvc_load8 fcFdSail fcFdCpu hbFd haFd e.base 36 36 codeFn 16 (by decide) (by decide) (by decide)
    hWinMain hAlignMain hSpanMain hCode_fcFd_main hfcFd_pc' 0x6622#16 hcw6 (by decide) i6 2#5 12#5 8#12
    (by decide) (dec_rvc_ldsp_a2_8 fcFdSail hbFd) hexp6
    (hsp6_8 ▸ hStkWin 24 (by decide) (by decide))
    (hsp6_8 ▸ hStkAlign 24 (by decide) (by decide))
    (hsp6_8 ▸ hStkCR24) hSeq6
  obtain ⟨s7, hs7_val⟩ : ∃ s7, s7 = cpuStep fcFdCpu i6 := ⟨_, rfl⟩
  have hs7_def : s7 = cpuPut (cpuAdvance fcFdCpu 2) 12#5 (read64Mem fcFdCpu.mem (fcFdCpu.reg 2#5 + (8#12 : BitVec 12).signExtend 64)) :=
    hs7_val.trans hSeq6.symm
  have hs7_pc : s7.pc = e.base + 18#64 := by rw [hs7_def, cpuPut_pc, cpuAdvance_pc, hfcFd_pc', BitVec.add_assoc]; rfl
  have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ (by decide), cpuAdvance_reg, hfcFd_sp']
  let delay := GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state
  have hs7_a2 : s7.reg 12#5 = BitVec.ofNat 64 delay := by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hsp6_8, hfcFd_tmp']
  have hs7_other : ∀ r : Reg, r ≠ 12#5 → s7.reg r = fcFdCpu.reg r := fun r hr => by
    rw [hs7_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs7_mem : s7.mem = fcFdCpu.mem := by rw [hs7_def]; rfl
  have ha7' : StateAgrees e.canRead m7 s7 := hs7_val ▸ ha7
  -- Step 7: +0x12 c.li a3, 4
  have hcw7 : (codeFn 19).append (codeFn 18) = 0x4691#16 := by simp [codeFn, linkedByte]; decide
  have hexp7 : (executeSupported i7).run (setNextPC m7 (cpuAdvance s7 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (4#12, .Regidx 0#5, .Regidx 13#5, .ADDI))))
        (setNextPC m7 (cpuAdvance s7 2).pc) := rfl
  have hexec7 : (executeSupported (.Make_instruction_I (.ITYPE (4#12, .Regidx 0#5, .Regidx 13#5, .ADDI)))).run
        (setNextPC m7 (cpuAdvance s7 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m7 (cpuAdvance s7 2).pc) 13#5 (s7.reg 0#5 + (4#12 : BitVec 12).signExtend 64)) :=
    exec_ITYPE (setNextPC m7 (cpuAdvance s7 2).pc) s7 (ha7'.regs.next _) 4#12 0#5 13#5 .ADDI
  have hSeq7 : cpuPut (cpuAdvance s7 2) 13#5 (s7.reg 0#5 + (4#12 : BitVec 12).signExtend 64) = cpuStep s7 i7 := by
    simp only [cpuStep, i7]
    have h0 : s7.reg 0#5 = 0#64 := Option.some.inj (ha7'.regs.gprs 0#5).symm
    rw [h0, show (4#12 : BitVec 12).signExtend 64 = 4#64 from rfl, BitVec.zero_add]
  obtain ⟨m8, hm8, hb8, ha8⟩ := step_rvc_gpr m7 s7 hb7 ha7' e.base 36 36 codeFn 18 (by decide) (by decide) (by decide)
    hWinMain hAlignMain hSpanMain (hs7_mem ▸ hCode_fcFd_main) hs7_pc 0x4691#16 hcw7 (by decide) i7
    (.Make_instruction_I (.ITYPE (4#12, .Regidx 0#5, .Regidx 13#5, .ADDI))) 13#5
    (s7.reg 0#5 + (4#12 : BitVec 12).signExtend 64) (fun h => by omega) (dec_rvc_li_a3_4 m7 hb7) hexp7 hexec7 hSeq7
  obtain ⟨s8, hs8_val⟩ : ∃ s8, s8 = cpuStep s7 i7 := ⟨_, rfl⟩
  have hs8_def : s8 = cpuPut (cpuAdvance s7 2) 13#5 4#64 := by
    have h0 : s7.reg 0#5 = 0#64 := Option.some.inj (ha7'.regs.gprs 0#5).symm
    rw [hs8_val, ← hSeq7, h0, show (4#12 : BitVec 12).signExtend 64 = 4#64 from rfl, BitVec.zero_add]
  have hs8_pc : s8.pc = e.base + 20#64 := by rw [hs8_def, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc]; rfl
  have hs8_a3 : s8.reg 13#5 = 4#64 := by rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
  have hs8_other : ∀ r : Reg, r ≠ 13#5 → s8.reg r = s7.reg r := fun r hr => by
    rw [hs8_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs8_mem : s8.mem = fcFdCpu.mem := by rw [hs8_def]; exact hs7_mem
  have ha8' : StateAgrees e.canRead m8 s8 := hs8_val ▸ ha8
  -- Step 8: +0x14 sltu a2, a3, a2
  have hcw8 : (((codeFn 23).append (codeFn 22)).append (codeFn 21)).append (codeFn 20) = 0x00c6b633#32 := by
    simp [codeFn, linkedByte]; decide
  have hnr8 : isRVC ((codeFn 21).append (codeFn 20)) = false := by simp [codeFn, linkedByte]; decide
  have hexec8 : (executeSupported i8).run (setNextPC m8 (cpuAdvance s8 4).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m8 (cpuAdvance s8 4).pc) 12#5 (if (s8.reg 13#5).toNat < (s8.reg 12#5).toNat then 1#64 else 0#64)) :=
    exec_RTYPE (setNextPC m8 (cpuAdvance s8 4).pc) s8 (ha8'.regs.next _) 12#5 13#5 12#5 .SLTU
  obtain ⟨m9, hm9, hb9, ha9⟩ := step_base_gpr m8 s8 hb8 ha8' e.base 36 36 codeFn 20 (by decide) (by decide) (by decide)
    hWinMain hAlignMain hSpanMain (hs8_mem ▸ hCode_fcFd_main) hs8_pc 0x00c6b633#32 hcw8 hnr8 i8 12#5
    (if (s8.reg 13#5).toNat < (s8.reg 12#5).toNat then 1#64 else 0#64) (dec_sltu_a2_a3_a2 m8 hb8) hexec8 rfl
  obtain ⟨s9, hs9_val⟩ : ∃ s9, s9 = cpuStep s8 i8 := ⟨_, rfl⟩
  have hs9_def : s9 = cpuPut (cpuAdvance s8 4) 12#5 (if (s8.reg 13#5).toNat < (s8.reg 12#5).toNat then 1#64 else 0#64) := hs9_val
  have hs9_pc : s9.pc = e.base + 24#64 := by rw [hs9_def, cpuPut_pc, cpuAdvance_pc, hs8_pc, BitVec.add_assoc]; rfl
  have hDelayLt : delay < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (GetPreviousEpoch.ref_lt a.preset m a.state)
  let leakBit : Nat := if 4 < delay then 1 else 0
  have hs9_a2 : s9.reg 12#5 = BitVec.ofNat 64 leakBit := by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide),
      hs8_a3, hs8_other 12#5 (by decide), hs7_a2,
      show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDelayLt]
    by_cases hlt : 4 < delay <;> simp [leakBit, hlt]
  have hs9_other : ∀ r : Reg, r ≠ 12#5 → s9.reg r = s8.reg r := fun r hr => by
    rw [hs9_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs9_mem : s9.mem = fcFdCpu.mem := by rw [hs9_def]; exact hs8_mem
  have ha9' : StateAgrees e.canRead m9 s9 := hs9_val ▸ ha9
  -- Step 9: +0x18 c.ldsp a1, 0(sp)
  have hcw9 : (codeFn 25).append (codeFn 24) = 0x6582#16 := by simp [codeFn, linkedByte]; decide
  have hexp9 : (executeSupported i9).run (setNextPC m9 (cpuAdvance s9 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx 2#5, .Regidx 11#5, false, 8))))
        (setNextPC m9 (cpuAdvance s9 2).pc) := rfl
  have hsp9_0 : s9.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs9_other 2#5 (by decide), hs8_other 2#5 (by decide), hs7_sp, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hSeq9 : cpuPut (cpuAdvance s9 2) 11#5 (read64Mem s9.mem (s9.reg 2#5 + (0#12 : BitVec 12).signExtend 64)) = cpuStep s9 i9 := by
    simp only [cpuStep, i9]; rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m10, hm10, hb10, ha10⟩ := step_rvc_load8 m9 s9 hb9 ha9' e.base 36 36 codeFn 24 (by decide) (by decide) (by decide)
    hWinMain hAlignMain hSpanMain (hs9_mem ▸ hCode_fcFd_main) hs9_pc 0x6582#16 hcw9 (by decide) i9 2#5 11#5 0#12
    (by decide) (dec_rvc_ldsp_a1_0 m9 hb9) hexp9
    (hsp9_0 ▸ hStkWin 32 (by decide) (by decide))
    (hsp9_0 ▸ hStkAlign 32 (by decide) (by decide))
    (hsp9_0 ▸ hStkCR32) hSeq9
  obtain ⟨s10, hs10_val⟩ : ∃ s10, s10 = cpuStep s9 i9 := ⟨_, rfl⟩
  have hs10_def : s10 = cpuPut (cpuAdvance s9 2) 11#5 (read64Mem s9.mem (s9.reg 2#5 + (0#12 : BitVec 12).signExtend 64)) :=
    hs10_val.trans hSeq9.symm
  have hs10_pc : s10.pc = e.base + 26#64 := by rw [hs10_def, cpuPut_pc, cpuAdvance_pc, hs9_pc, BitVec.add_assoc]; rfl
  have hs10_a1 : s10.reg 11#5 = BitVec.ofNat 64 a.out := by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hsp9_0, hs9_mem, hfcFd_sp32]
  have hs10_other : ∀ r : Reg, r ≠ 11#5 → s10.reg r = s9.reg r := fun r hr => by
    rw [hs10_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs10_mem : s10.mem = fcFdCpu.mem := by rw [hs10_def]; exact hs9_mem
  have ha10' : StateAgrees e.canRead m10 s10 := hs10_val ▸ ha10
  -- Step 10: +0x1a c.sd a2, 0(a1)
  have hcw10 : (codeFn 27).append (codeFn 26) = 0xe190#16 := by simp [codeFn, linkedByte]; decide
  have hexp10 : (executeSupported i10).run (setNextPC m10 (cpuAdvance s10 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8))))
        (setNextPC m10 (cpuAdvance s10 2).pc) := rfl
  have hs10_a1_0 : s10.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 a.out := by
    rw [hs10_a1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hSeq10 : { cpuAdvance s10 2 with mem := store64Mem s10.mem (s10.reg 11#5 + (0#12 : BitVec 12).signExtend 64) (s10.reg 12#5) } =
      cpuStep s10 i10 := by
    change _ = cpuStep s10 fInst15
    rw [cpuStep_fInst15 s10, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero,
      comp_memWrite64_eq s10.mem (s10.reg 11#5) (s10.reg 12#5) (hs10_a1 ▸ hWinOut.noWrap)]
  obtain ⟨m11, hm11, hb11, ha11⟩ := step_rvc_store8 m10 s10 hb10 ha10' e.base 36 36 codeFn 26 (by decide) (by decide) (by decide)
    hWinMain hAlignMain hSpanMain (hs10_mem ▸ hCode_fcFd_main) hs10_pc 0xe190#16 hcw10 (by decide) i10 12#5 11#5 0#12
    (fun h => by omega) (dec_rvc_sd_a2_a1 m10 hb10) hexp10
    (hs10_a1_0 ▸ hWinOut) (hs10_a1_0 ▸ hOutAlign) hSeq10
  obtain ⟨s11, hs11_val⟩ : ∃ s11, s11 = cpuStep s10 i10 := ⟨_, rfl⟩
  have hs11_def : s11 = { cpuAdvance s10 2 with mem := store64Mem s10.mem (s10.reg 11#5 + (0#12 : BitVec 12).signExtend 64) (s10.reg 12#5) } :=
    hs11_val.trans hSeq10.symm
  have hs11_pc : s11.pc = e.base + 28#64 := by rw [hs11_def, cpuAdvance_pc, hs10_pc, BitVec.add_assoc]; rfl
  have hs11_reg : ∀ r : Reg, s11.reg r = s10.reg r := fun r => by rw [hs11_def]; rfl
  have hs11_mem : s11.mem = store64Mem fcFdCpu.mem (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 leakBit) := by
    rw [hs11_def, hs10_a1_0, hs10_other 12#5 (by decide), hs9_a2, hs10_mem]
  have ha11' : StateAgrees e.canRead m11 s11 := hs11_val ▸ ha11
  have hCode11_main : ∀ i < 36, s11.mem (e.base + BitVec.ofNat 64 i) = codeFn i :=
    hs11_mem ▸ code_after_store64 fcFdCpu.mem e.base _ _ 36 codeFn hWinOut hCode_fcFd_main hDisjMain_out
  -- Step 11: +0x1c c.li a0, 0
  have hcw11 : (codeFn 29).append (codeFn 28) = 0x4501#16 := by simp [codeFn, linkedByte]; decide
  have hexp11 : (executeSupported i11).run (setNextPC m11 (cpuAdvance s11 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI))))
        (setNextPC m11 (cpuAdvance s11 2).pc) := rfl
  have hexec11 : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))).run
        (setNextPC m11 (cpuAdvance s11 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m11 (cpuAdvance s11 2).pc) 10#5 (s11.reg 0#5 + (0#12 : BitVec 12).signExtend 64)) :=
    exec_ITYPE (setNextPC m11 (cpuAdvance s11 2).pc) s11 (ha11'.regs.next _) 0#12 0#5 10#5 .ADDI
  have hSeq11 : cpuPut (cpuAdvance s11 2) 10#5 (s11.reg 0#5 + (0#12 : BitVec 12).signExtend 64) = cpuStep s11 i11 := by
    have h0 : s11.reg 0#5 = 0#64 := Option.some.inj (ha11'.regs.gprs 0#5).symm
    rw [h0, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; rfl
  obtain ⟨m12, hm12, hb12, ha12⟩ := step_rvc_gpr m11 s11 hb11 ha11' e.base 36 36 codeFn 28 (by decide) (by decide) (by decide)
    hWinMain hAlignMain hSpanMain hCode11_main hs11_pc 0x4501#16 hcw11 (by decide) i11
    (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI))) 10#5
    (s11.reg 0#5 + (0#12 : BitVec 12).signExtend 64) (by decide) (dec_rvc_li_a0_0 m11 hb11) hexp11 hexec11 hSeq11
  obtain ⟨s12, hs12_val⟩ : ∃ s12, s12 = cpuStep s11 i11 := ⟨_, rfl⟩
  have hs12_def : s12 = cpuPut (cpuAdvance s11 2) 10#5 0#64 := by
    have h0 : s11.reg 0#5 = 0#64 := Option.some.inj (ha11'.regs.gprs 0#5).symm
    rw [hs12_val, ← hSeq11, h0, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hs12_pc : s12.pc = e.base + 30#64 := by rw [hs12_def, cpuPut_pc, cpuAdvance_pc, hs11_pc, BitVec.add_assoc]; rfl
  have hs12_a0 : s12.reg 10#5 = 0#64 := by rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide)]
  have hs12_other : ∀ r : Reg, r ≠ 10#5 → s12.reg r = s11.reg r := fun r hr => by
    rw [hs12_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs12_mem : s12.mem = s11.mem := by rw [hs12_def]; rfl
  have ha12' : StateAgrees e.canRead m12 s12 := hs12_val ▸ ha12
  -- Step 12: +0x1e c.ldsp ra, 16(sp)
  have hcw12 : (codeFn 31).append (codeFn 30) = 0x60c2#16 := by simp [codeFn, linkedByte]; decide
  have hexp12 : (executeSupported i12).run (setNextPC m12 (cpuAdvance s12 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (16#12, .Regidx 2#5, .Regidx 1#5, false, 8))))
        (setNextPC m12 (cpuAdvance s12 2).pc) := rfl
  have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 - 32#64 :=
    (hs12_other 2#5 (by decide)).trans ((hs11_reg 2#5).trans ((hs10_other 2#5 (by decide)).trans
      ((hs9_other 2#5 (by decide)).trans ((hs8_other 2#5 (by decide)).trans hs7_sp))))
  have hs12_sp16 : s12.reg 2#5 + (16#12 : BitVec 12).signExtend 64 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs12_sp, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, h32_add16]
  have hReadRa12 : read64Mem s12.mem (s12.reg 2#5 + (16#12 : BitVec 12).signExtend 64) = e.cpu.reg 1#5 := by
    have hd_out : ∀ j < 8, ¬Within (BitVec.ofNat 64 a.out).toNat 8 ((e.cpu.reg 2#5 - 16#64) + BitVec.ofNat 64 j) := by
      intro j hj hw
      have hst : stack e ((e.cpu.reg 2#5 - 16#64) + BitVec.ofNat 64 j) := by
        unfold stack; have := (hStkWin 16 (by decide) (by decide)).noWrap
        rw [hSb, show (2 : Reg) = 2#5 from rfl, addr_add_toNat (by omega), hSp16_sub]; omega
      apply (hadm.stackApart _ hst).2.2
      change Within a.out 8 _; unfold Within at hw ⊢; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt] at hw; exact hw
    rw [hs12_sp16, hs12_mem, hs11_mem, read64Mem_outside _ _ _ hWinOut.noWrap _ hd_out, hfcFd_sp16]
  have hSeq12 : cpuPut (cpuAdvance s12 2) 1#5 (read64Mem s12.mem (s12.reg 2#5 + (16#12 : BitVec 12).signExtend 64)) = cpuStep s12 i12 := by
    simp only [cpuStep, i12]; rfl
  obtain ⟨m13, hm13, hb13, ha13⟩ := step_rvc_load8 m12 s12 hb12 ha12' e.base 36 36 codeFn 30 (by decide) (by decide) (by decide)
    hWinMain hAlignMain hSpanMain (hs12_mem ▸ hCode11_main) hs12_pc 0x60c2#16 hcw12 (by decide) i12 2#5 1#5 16#12
    (fun h => by omega) (dec_rvc_ldsp_ra_16 m12 hb12) hexp12
    (hs12_sp16 ▸ hStkWin 16 (by decide) (by decide))
    (hs12_sp16 ▸ hStkAlign 16 (by decide) (by decide))
    (hs12_sp16 ▸ hStkCR16) hSeq12
  obtain ⟨s13, hs13_val⟩ : ∃ s13, s13 = cpuStep s12 i12 := ⟨_, rfl⟩
  have hs13_def : s13 = cpuPut (cpuAdvance s12 2) 1#5 (read64Mem s12.mem (s12.reg 2#5 + (16#12 : BitVec 12).signExtend 64)) :=
    hs13_val.trans hSeq12.symm
  have hs13_pc : s13.pc = e.base + 32#64 := by rw [hs13_def, cpuPut_pc, cpuAdvance_pc, hs12_pc, BitVec.add_assoc]; rfl
  have hs13_ra : s13.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs13_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide), hReadRa12]
  have hs13_other : ∀ r : Reg, r ≠ 1#5 → s13.reg r = s12.reg r := fun r hr => by
    rw [hs13_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs13_mem : s13.mem = s11.mem := by rw [hs13_def]; exact hs12_mem
  have ha13' : StateAgrees e.canRead m13 s13 := hs13_val ▸ ha13
  -- Step 13: +0x20 c.addi16sp sp, 32
  have hcw13 : (codeFn 33).append (codeFn 32) = 0x6105#16 := by simp [codeFn, linkedByte]; decide
  have hexp13 : (executeSupported i13).run (setNextPC m13 (cpuAdvance s13 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (32#12, .Regidx 2#5, .Regidx 2#5, .ADDI))))
        (setNextPC m13 (cpuAdvance s13 2).pc) := rfl
  have hexec13 : (executeSupported (.Make_instruction_I (.ITYPE (32#12, .Regidx 2#5, .Regidx 2#5, .ADDI)))).run
        (setNextPC m13 (cpuAdvance s13 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC m13 (cpuAdvance s13 2).pc) 2#5 (s13.reg 2#5 + (32#12 : BitVec 12).signExtend 64)) :=
    exec_ITYPE (setNextPC m13 (cpuAdvance s13 2).pc) s13 (ha13'.regs.next _) 32#12 2#5 2#5 .ADDI
  have hSeq13 : cpuPut (cpuAdvance s13 2) 2#5 (s13.reg 2#5 + (32#12 : BitVec 12).signExtend 64) = cpuStep s13 i13 := by
    simp only [cpuStep, i13]; rfl
  obtain ⟨m14, hm14, hb14, ha14⟩ := step_rvc_gpr m13 s13 hb13 ha13' e.base 36 36 codeFn 32 (by decide) (by decide) (by decide)
    hWinMain hAlignMain hSpanMain (hs13_mem ▸ hCode11_main) hs13_pc 0x6105#16 hcw13 (by decide) i13
    (.Make_instruction_I (.ITYPE (32#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s13.reg 2#5 + (32#12 : BitVec 12).signExtend 64) (by decide) (dec_rvc_addi16sp_2 m13 hb13) hexp13 hexec13 hSeq13
  obtain ⟨s14, hs14_val⟩ : ∃ s14, s14 = cpuStep s13 i13 := ⟨_, rfl⟩
  have hs14_def : s14 = cpuPut (cpuAdvance s13 2) 2#5 (s13.reg 2#5 + (32#12 : BitVec 12).signExtend 64) :=
    hs14_val.trans hSeq13.symm
  have hs14_pc : s14.pc = e.base + 34#64 := by rw [hs14_def, cpuPut_pc, cpuAdvance_pc, hs13_pc, BitVec.add_assoc]; rfl
  have hs14_sp : s14.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs14_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_self _ (by decide),
      hs13_other 2#5 (by decide), hs12_sp, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, BitVec.sub_add_cancel]
  have hs14_other : ∀ r : Reg, r ≠ 2#5 → s14.reg r = s13.reg r := fun r hr => by
    rw [hs14_def, cpuPut_eq_writeRegCpu, reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  have hs14_mem : s14.mem = s11.mem := by rw [hs14_def]; exact hs13_mem
  have ha14' : StateAgrees e.canRead m14 s14 := hs14_val ▸ ha14
  -- Step 14: +0x22 c.jr ra
  have hcw14 : (codeFn 35).append (codeFn 34) = 0x8082#16 := by simp [codeFn, linkedByte]; decide
  have hs14_ra : s14.reg 1#5 = e.cpu.reg 1#5 := (hs14_other 1#5 (by decide)).trans hs13_ra
  obtain ⟨m15, hm15, hb15, ha15⟩ := step_rvc_jr m14 s14 hb14 ha14' e.base 36 36 codeFn 34 (by decide) (by decide) (by decide)
    hWinMain hAlignMain hSpanMain (hs14_mem ▸ hCode11_main) hs14_pc hcw14 (fun h => by omega) (hs14_ra ▸ hadm.raEven)
  obtain ⟨s15, hs15_val⟩ : ∃ s15, s15 = cpuStep s14 i14 := ⟨_, rfl⟩
  have hs15_def : s15 = { s14 with pc := s14.reg 1#5 } := hs15_val
  have hs15_pc : s15.pc = e.cpu.reg 1#5 := by rw [hs15_def]; exact hs14_ra
  have hs15_sp : s15.reg 2#5 = e.cpu.reg 2#5 := by rw [hs15_def, cpu_with_pc_reg, hs14_sp]
  have hs15_a0 : (s15.reg 10#5).toNat = Status.OK := by
    rw [hs15_def, cpu_with_pc_reg, hs14_other 10#5 (by decide), hs13_other 10#5 (by decide), hs12_a0]; rfl
  have hs15_mem : s15.mem = s11.mem := by rw [hs15_def]; exact hs14_mem
  have hs15_pres : ∀ r : Reg, r ≠ 1#5 → r ≠ 2#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 →
      fcFdCpu.reg r = s6.reg r → s15.reg r = e.cpu.reg r := by
    intro r hr1 hr2 hr10 hr11 hr12 hr13 hfd
    have hs6_r : s6.reg r = s4.reg r := hs6_val ▸ hs5_val ▸ hs6_other r hr1
    rw [hs15_def, cpu_with_pc_reg, hs14_other r hr2, hs13_other r hr1, hs12_other r hr10,
      hs11_reg r, hs10_other r hr11, hs9_other r hr12, hs8_other r hr13, hs7_other r hr12,
      hfd, hs6_r, hs4_other r hr11, hs3_reg r, hs1_other r hr2]
  have hs15_cs : ∀ r ∈ lp64dPreservedRegs, s15.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    by_cases hr2 : r = 2
    · subst hr2; exact hs15_sp
    · have hne := lp64d_ne_all r hr hr2
      have hfd := hfcFd_cs r hr
      exact hs15_pres (BitVec.ofNat 5 r) hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hfd
  -- Assemble full SailDWalk
  let evPre := [mkEvent e.cpu i0, mkEvent s1 i1, mkEvent s2 i2, mkEvent s3 i3,
                mkEvent s4 (i4 hiFd), mkEvent s5 (i5 loFd)]
  let evPost := [mkEvent fcFdCpu i6, mkEvent s7 i7, mkEvent s8 i8, mkEvent s9 i9,
                 mkEvent s10 i10, mkEvent s11 i11, mkEvent s12 i12, mkEvent s13 i13, mkEvent s14 i14]
  let evs := evPre ++ evsFd ++ evPost
  have hwPost : SailDWalk e.canRead 0 fcFdSail fcFdCpu m15 s15 evPost :=
    SailDWalk.step rfl rfl hm7 hs7_val ha7' (
    SailDWalk.step rfl rfl hm8 hs8_val ha8' (
    SailDWalk.step rfl rfl hm9 hs9_val ha9' (
    SailDWalk.step rfl rfl hm10 hs10_val ha10' (
    SailDWalk.step rfl rfl hm11 hs11_val ha11' (
    SailDWalk.step rfl rfl hm12 hs12_val ha12' (
    SailDWalk.step rfl rfl hm13 hs13_val ha13' (
    SailDWalk.step rfl rfl hm14 hs14_val ha14' (
    SailDWalk.done rfl hm15 hs15_val (hs15_val ▸ ha15)))))))))
  have hwFd := hLiftFd 0 m15 s15 evPost hwPost
  have hwAll : SailDWalk e.canRead 0 e.sail e.cpu m15 s15 evs := by
    have hWalk :=
      SailDWalk.step rfl rfl hm1 hs1_val ha1' (
      SailDWalk.step rfl rfl hm2 hs2_val ha2' (
      SailDWalk.step rfl rfl hm3 hs3_val ha3' (
      SailDWalk.step rfl rfl hm4 hs4_val ha4' (
      SailDWalk.step rfl rfl hm5 hs5_val ha5' (
      SailDWalk.call rfl hm6 hs6_val ha6' hwFd)))))
    simp only [evs, evPre, evPost, List.append_assoc, List.cons_append, List.nil_append]
    exact hWalk
  have hLen : evs.length = if 1 < GetCurrentEpoch.ref a.preset m a.state then 72 else 71 := by
    have hev : evs.length = 6 + evsFd.length + 9 := by
      dsimp only [evs, evPre, evPost]; simp only [List.length_append, List.length_cons, List.length_nil]
    rw [hev, hLenFd]; split <;> omega
  have hCalls : calls e evs = ["lantern_get_finality_delay", "lantern_get_previous_epoch",
      "lantern_get_current_epoch", "lantern_compute_epoch_at_slot", "lantern_saturating_sub"] := by
    have hTgt_reach : s5.reg 1#5 + loFd.signExtend 64 = fdBase := by rw [hs5_ra]; exact hReachFd
    have hTgt_2 : (s5.reg 1#5 + loFd.signExtend 64).toNat % 2 = 0 := by rw [hTgt_reach]; omega
    unfold calls; dsimp only [evs]
    rw [List.filterMap_append, List.filterMap_append, filterMap_option_map, filterMap_option_map, filterMap_option_map, hTgtFd]
    simp only [List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil,
      List.append_nil, List.nil_append, List.cons_append,
      evPre, evPost, mkEvent, targetAt, _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.targetAt,
      _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.targetAt,
      _root_.Lantern.RISCV64.lantern_get_previous_epoch.targetAt,
      _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.targetAt,
      i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14]
    rw [sail_update_even _ hTgt_2, hTgt_reach]
    simp [hNameFd, hName0, hName1, hName2, hName3]
  have hFilter_stk : ∀ k, 8 ≤ k → k ≤ 144 → ∀ w : Bool,
      ((DataAccess.addresses ⟨w, e.cpu.reg 2#5 - BitVec.ofNat 64 k, 8⟩).filter
        fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    intro k hk1 hk2 w; apply list_filter_mem_empty; intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩
    have hw : Within (e.cpu.reg 2#5 - BitVec.ofNat 64 k).toNat 8 ((e.cpu.reg 2#5 - BitVec.ofNat 64 k) + BitVec.ofNat 64 j) := by
      unfold Within; have := (hStkWin k hk1 hk2).noWrap; rw [addr_add_toNat (by omega)]; omega
    simp [hStkWithin k hk1 hk2 _ hw]
  have hda_c1 : dataAccessesAt s1 i1 = [⟨true, e.cpu.reg 2#5 - 16#64, 8⟩] := by
    rw [show dataAccessesAt s1 i1 = [⟨true, s1.reg 2#5 + 16#64, 8⟩] from rfl, hs1_sp, h32_add16]
  have hda_c2 : dataAccessesAt s2 i2 = [⟨true, e.cpu.reg 2#5 - 32#64, 8⟩] := by
    rw [show dataAccessesAt s2 i2 = [⟨true, s2.reg 2#5, 8⟩] from rfl, hs2_reg, hs1_sp]
  have hda_c6 : dataAccessesAt fcFdCpu i6 = [⟨false, e.cpu.reg 2#5 - 24#64, 8⟩] := by
    rw [show dataAccessesAt fcFdCpu i6 = [⟨false, fcFdCpu.reg 2#5 + 8#64, 8⟩] from rfl, hfcFd_sp', h32_add8]
  have hda_c9 : dataAccessesAt s9 i9 = [⟨false, e.cpu.reg 2#5 - 32#64, 8⟩] := by
    rw [show dataAccessesAt s9 i9 = [⟨false, s9.reg 2#5, 8⟩] from rfl,
      hs9_other 2#5 (by decide), hs8_other 2#5 (by decide), hs7_sp]
  have hda_c10 : dataAccessesAt s10 i10 = [⟨true, BitVec.ofNat 64 a.out, 8⟩] := by
    rw [show dataAccessesAt s10 i10 = [⟨true, s10.reg 11#5 + 0#64, 8⟩] from rfl, BitVec.add_zero, hs10_a1]
  have hda_c12 : dataAccessesAt s12 i12 = [⟨false, e.cpu.reg 2#5 - 16#64, 8⟩] := by
    rw [show dataAccessesAt s12 i12 = [⟨false, s12.reg 2#5 + 16#64, 8⟩] from rfl, hs12_sp, h32_add16]
  have hda_c0 : dataAccessesAt e.cpu i0 = [] := rfl
  have hda_c3 : dataAccessesAt s3 i3 = [] := rfl
  have hda_c4 : dataAccessesAt s4 (i4 hiFd) = [] := rfl
  have hda_c5 : dataAccessesAt s5 (i5 loFd) = [] := rfl
  have hda_c7 : dataAccessesAt s7 i7 = [] := rfl
  have hda_c8 : dataAccessesAt s8 i8 = [] := rfl
  have hda_c11 : dataAccessesAt s11 i11 = [] := rfl
  have hda_c13 : dataAccessesAt s13 i13 = [] := rfl
  have hda_c14 : dataAccessesAt s14 i14 = [] := rfl
  have hReads : dataBytes e false evs =
      (DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩ ++
       DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset a.preset), 8⟩).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    have hdb : ∀ (xs : List Event), dataBytes e false xs =
        (((xs.flatMap Event.accesses).filter fun da => !da.write).flatMap
          DataAccess.addresses).filter fun p => !decide (stack e p) && !decide (image e p) := fun _ => rfl
    rw [hdb]; dsimp only [evs]
    simp only [List.flatMap_append, List.filter_append, hRdFd]
    simp only [evPre, evPost, mkEvent, hda_c1, hda_c2, hda_c6, hda_c9, hda_c10, hda_c12]
    simp only [hda_c0, hda_c3, hda_c4, hda_c5, hda_c7, hda_c8, hda_c11, hda_c13, hda_c14]
    simp [hs6_sp,
      show e.cpu.reg 2#5 - 32#64 - 112#64 = e.cpu.reg 2#5 - 144#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 96#64 = e.cpu.reg 2#5 - 128#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 88#64 = e.cpu.reg 2#5 - 120#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 80#64 = e.cpu.reg 2#5 - 112#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 64#64 = e.cpu.reg 2#5 - 96#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 48#64 = e.cpu.reg 2#5 - 80#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 40#64 = e.cpu.reg 2#5 - 72#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 32#64 = e.cpu.reg 2#5 - 64#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 16#64 = e.cpu.reg 2#5 - 48#64 from by rw [BitVec.sub_sub]; rfl,
      hFilter_stk 144 (by decide) (by decide), hFilter_stk 128 (by decide) (by decide),
      hFilter_stk 120 (by decide) (by decide), hFilter_stk 112 (by decide) (by decide),
      hFilter_stk 96 (by decide) (by decide), hFilter_stk 80 (by decide) (by decide),
      hFilter_stk 72 (by decide) (by decide), hFilter_stk 64 (by decide) (by decide),
      hFilter_stk 48 (by decide) (by decide), hFilter_stk 24 (by decide) (by decide),
      hFilter_stk 32 (by decide) (by decide), hFilter_stk 16 (by decide) (by decide)]
  have hWrites : dataBytes e true evs = DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ := by
    have hdb : ∀ (xs : List Event), dataBytes e true xs =
        (((xs.flatMap Event.accesses).filter fun da => da.write).flatMap
          DataAccess.addresses).filter fun p => !decide (stack e p) && !decide (image e p) := fun _ => rfl
    rw [hdb]; dsimp only [evs]
    simp only [List.flatMap_append, List.filter_append, hWrFd]
    simp only [evPre, evPost, mkEvent, hda_c1, hda_c2, hda_c6, hda_c9, hda_c10, hda_c12]
    simp only [hda_c0, hda_c3, hda_c4, hda_c5, hda_c7, hda_c8, hda_c11, hda_c13, hda_c14]
    simp [hs6_sp, hs6_a1, tmpAddr,
      show e.cpu.reg 2#5 - 32#64 - 112#64 = e.cpu.reg 2#5 - 144#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 96#64 = e.cpu.reg 2#5 - 128#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 88#64 = e.cpu.reg 2#5 - 120#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 80#64 = e.cpu.reg 2#5 - 112#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 64#64 = e.cpu.reg 2#5 - 96#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 48#64 = e.cpu.reg 2#5 - 80#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 40#64 = e.cpu.reg 2#5 - 72#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 32#64 = e.cpu.reg 2#5 - 64#64 from by rw [BitVec.sub_sub]; rfl,
      show e.cpu.reg 2#5 - 32#64 - 16#64 = e.cpu.reg 2#5 - 48#64 from by rw [BitVec.sub_sub]; rfl,
      hFilter_stk 16 (by decide) (by decide), hFilter_stk 32 (by decide) (by decide),
      hFilter_stk 48 (by decide) (by decide), hFilter_stk 80 (by decide) (by decide),
      hFilter_stk 72 (by decide) (by decide), hFilter_stk 96 (by decide) (by decide),
      hFilter_stk 128 (by decide) (by decide), hFilter_stk 144 (by decide) (by decide),
      hFilter_stk 120 (by decide) (by decide), hFilter_stk 112 (by decide) (by decide),
      hFilter_stk 64 (by decide) (by decide), hFilter_stk 24 (by decide) (by decide)]
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have hw : spec.writable m a (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) := by
      change Within a.out 8 _; unfold Within
      rw [addr_add_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt]; unfold Fits at ho_fit; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt]; omega
    exact ⟨fun hst => (hadm.stackApart _ hst).2.2 hw, hadm.dataApart _ hw⟩
  have hStackUse : stackUse e evs ≤ 144 := by
    unfold stackUse; apply foldl_max_le _ 0 144 (Nat.zero_le 144)
    intro x hx; rw [List.mem_map] at hx; obtain ⟨ev, hev, rfl⟩ := hx
    have hsp_cases : ev.sp = e.cpu.reg 2#5 ∨ ev.sp = e.cpu.reg 2#5 - 32#64 ∨
        ev.sp = e.cpu.reg 2#5 - 80#64 ∨ ev.sp = e.cpu.reg 2#5 - 128#64 ∨ ev.sp = e.cpu.reg 2#5 - 144#64 := by
      simp only [evs, evPre, evPost, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with ((rfl | rfl | rfl | rfl | rfl | rfl) | hfd) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hs1_sp)
      · exact Or.inr (Or.inl ((hs2_reg 2#5).trans hs1_sp))
      · exact Or.inr (Or.inl ((hs3_reg 2#5).trans hs1_sp))
      · exact Or.inr (Or.inl hs4_sp)
      · exact Or.inr (Or.inl hs5_sp)
      · rcases hSpFd_ev ev hfd with h | h | h | h
        · exact Or.inr (Or.inl (h.trans hs6_sp))
        · exact Or.inr (Or.inr (Or.inl (by rw [h, hs6_sp, BitVec.sub_sub]; rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, hs6_sp, BitVec.sub_sub]; rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h, hs6_sp, BitVec.sub_sub]; rfl))))
      · exact Or.inr (Or.inl hfcFd_sp')
      · exact Or.inr (Or.inl hs7_sp)
      · exact Or.inr (Or.inl ((hs8_other 2#5 (by decide)).trans hs7_sp))
      · exact Or.inr (Or.inl ((hs9_other 2#5 (by decide)).trans ((hs8_other 2#5 (by decide)).trans hs7_sp)))
      · exact Or.inr (Or.inl ((hs10_other 2#5 (by decide)).trans ((hs9_other 2#5 (by decide)).trans ((hs8_other 2#5 (by decide)).trans hs7_sp))))
      · exact Or.inr (Or.inl ((hs11_reg 2#5).trans ((hs10_other 2#5 (by decide)).trans ((hs9_other 2#5 (by decide)).trans ((hs8_other 2#5 (by decide)).trans hs7_sp)))))
      · exact Or.inr (Or.inl hs12_sp)
      · exact Or.inr (Or.inl ((hs13_other 2#5 (by decide)).trans hs12_sp))
      · exact Or.inl hs14_sp
    rw [show (2 : Reg) = 2#5 from rfl]
    rcases hsp_cases with h | h | h | h | h
    · rw [h, BitVec.sub_self]; exact Nat.zero_le 144
    · rw [h, show e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 32#64) = 32#64 from by
        rw [BitVec.sub_eq_add_neg, BitVec.neg_sub, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]]; decide
    · rw [h, show e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 80#64) = 80#64 from by
        rw [BitVec.sub_eq_add_neg, BitVec.neg_sub, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]]; decide
    · rw [h, show e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 128#64) = 128#64 from by
        rw [BitVec.sub_eq_add_neg, BitVec.neg_sub, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]]; decide
    · rw [h, show e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 144#64) = 144#64 from by
        rw [BitVec.sub_eq_add_neg, BitVec.neg_sub, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]]; decide
  have hleak_lt : leakBit < 2 ^ 64 := by by_cases h : 4 < delay <;> simp [leakBit, h]
  have hRes_out : HoldsU64 s15.mem a.out leakBit := by
    refine ⟨hleak_lt, ?_⟩
    rw [hs15_mem, hs11_mem]
    have hu : u64At (store64Mem fcFdCpu.mem (addr a.out) (BitVec.ofNat 64 leakBit)) a.out =
        (BitVec.ofNat 64 leakBit).toNat :=
      Mem.u64At_store64Mem fcFdCpu.mem a.out (BitVec.ofNat 64 leakBit) ho_fit
    change u64At (store64Mem fcFdCpu.mem (addr a.out) (BitVec.ofNat 64 leakBit)) a.out = leakBit
    rw [hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hleak_lt]
  have hRes_ok : (s15.reg 10).toNat = Status.OK := by
    rw [show (10 : Reg) = 10#5 from rfl]; exact hs15_a0
  have hRes_s : spec.result m a (s15.reg 10).toNat s15.mem :=
    (result_iff hFinLe).mpr ⟨hRes_ok, hRes_out⟩
  have hRes : spec.result m a (project e s15 evs).status (project e s15 evs).after := hRes_s
  have hGuar : spec.Guarantees .riscv64 stepBound (stack e) m a (project e s15 evs) :=
    { result := hRes
      writes := fun p hp => by
        change p ∈ dataBytes e true evs at hp; rw [hWrites] at hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp; obtain ⟨j, hj, rfl⟩ := hp
        exact Or.inl (by
          change Within a.out 8 _; unfold Within
          rw [addr_add_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt]; unfold Fits at ho_fit; omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt]; omega)
      reads := fun p hp => by
        change p ∈ dataBytes e false evs at hp; rw [hReads, List.mem_filter] at hp; obtain ⟨hp_mem, _⟩ := hp
        simp only [List.mem_append, DataAccess.addresses, List.mem_map, List.mem_range] at hp_mem
        rcases hp_mem with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · have hmin := beaconStateMinBytes_ge56 a.preset
          exact Or.inl (by
            change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _; unfold Within
            rw [addr_add_toNat (by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
                Nat.mod_eq_of_lt (by have := finOff_lt_2p64 a.preset; unfold Fits at hs_fit; omega)]
              unfold Fits at hs_fit; omega),
              BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
              Nat.mod_eq_of_lt (by have := finOff_lt_2p64 a.preset; unfold Fits at hs_fit; omega)]
            omega)
        · exact Or.inl (by
            have := finOff_le a.preset
            change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _; unfold Within
            rw [addr_add_toNat (by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt (finOff_lt_2p64 a.preset),
                Nat.mod_eq_of_lt (by unfold Fits at hs_fit; omega)]
              unfold Fits at hs_fit; omega),
              BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt (finOff_lt_2p64 a.preset),
              Nat.mod_eq_of_lt (by unfold Fits at hs_fit; omega)]
            omega)
      unchanged := fun q hnw _ hns => by
        change s15.mem q = m q
        have hnw_out : ¬Within (BitVec.ofNat 64 a.out).toNat 8 q := fun hw => hnw (by
          change Within a.out 8 q; unfold Within at hw ⊢
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt] at hw; exact hw)
        rw [hs15_mem, hs11_mem, memWrite64_outside_addr _ _ _ hWinOut.noWrap q hnw_out]
        exact hfcFd_nonstk q hns
      rollback := fun hne => absurd hs15_a0 hne
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        change c ∈ calls e evs at hc; rw [hCalls] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [spec]
      stack := hStackUse
      steps := by change evs.length ≤ stepBound m a; rw [hLen]; unfold stepBound; split <;> omega
      effects := rfl }
  exact ⟨m15, s15, evs, hwAll, hGuar, ⟨hs15_pc, hs15_cs⟩, hReads, hWrites, hCalls, hLen⟩

end Lantern.Proofs.RISCV64.lantern_is_in_inactivity_leak
namespace Lantern.RISCV64.lantern_is_in_inactivity_leak

open Lantern.Proofs.RISCV64.lantern_is_in_inactivity_leak
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Reference
open Lantern.Reference.IsInInactivityLeak
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_in_inactivity_leak
open LeanRV64D LeanRV64D.Functions

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsInInactivityLeak.Args :=
  Lantern.Proofs.RISCV64.lantern_is_in_inactivity_leak.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.IsInInactivityLeak.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_is_in_inactivity_leak.stepBound

theorem equal :
    Lantern.Reference.IsInInactivityLeak.spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hpreset⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _, _, _, _⟩ :=
    eval_fn e m a hent hfix hadm hpreset
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hpreset.2.2.2.2.2.2.1]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    rw [hpreset.2.2.2.2.2.2.1] at hw'
    obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw' hwalk
    rw [hproj]
    exact ⟨hguar, hret⟩

theorem publicTrace :
    Lantern.Reference.IsInInactivityLeak.spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ ⟨⟨hfix₁, hadm₁⟩, hpr₁⟩ ⟨⟨hfix₂, hadm₂⟩, hpr₂⟩
    hsame hpubBytes hex₁ hex₂
  obtain ⟨fS₁, fC₁, evs₁, hwalk₁, _, _, hRd₁, hWr₁, hCal₁, hLen₁⟩ :=
    eval_fn e₁ m₁ a hent₁ hfix₁ hadm₁ hpr₁
  obtain ⟨fS₂, fC₂, evs₂, hwalk₂, _, _, hRd₂, hWr₂, hCal₂, hLen₂⟩ :=
    eval_fn e₂ m₂ a hent₂ hfix₂ hadm₂ hpr₂
  obtain ⟨evs₁', hw₁', hproj₁⟩ := hex₁
  rw [hpr₁.2.2.2.2.2.2.1] at hw₁'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw₁' hwalk₁
  obtain ⟨evs₂', hw₂', hproj₂⟩ := hex₂
  rw [hpr₂.2.2.2.2.2.2.1] at hw₂'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw₂' hwalk₂
  rcases hsame with ⟨hbase, htext, _, hbound, _, _, hsp, _⟩
  have hStkEq : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by unfold stack; rw [hsp, hbound]
  have hImgEq : ∀ p, image e₁ p ↔ image e₂ p := fun p => by unfold image; rw [hbase, htext]
  rw [hproj₁, hproj₂]
  have hRdEq : (project e₁ f₁.cpu evs₁').reads = (project e₂ f₂.cpu evs₂').reads := by
    change dataBytes e₁ false evs₁' = dataBytes e₂ false evs₂'
    rw [hRd₁, hRd₂]
    apply congrArg (fun f => List.filter f
      (DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩ ++
       DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset a.preset), 8⟩))
    funext p
    by_cases hs1 : stack e₁ p <;> by_cases hi1 : image e₁ p
    · simp [hs1, hi1, (hStkEq p).mp hs1, (hImgEq p).mp hi1]
    · simp [hs1, hi1, (hStkEq p).mp hs1, mt (hImgEq p).mpr hi1]
    · simp [hs1, hi1, mt (hStkEq p).mpr hs1, (hImgEq p).mp hi1]
    · simp [hs1, hi1, mt (hStkEq p).mpr hs1, mt (hImgEq p).mpr hi1]
  have hWrEq : (project e₁ f₁.cpu evs₁').writes = (project e₂ f₂.cpu evs₂').writes := by
    change dataBytes e₁ true evs₁' = dataBytes e₂ true evs₂'; rw [hWr₁, hWr₂]
  have hCalEq : (project e₁ f₁.cpu evs₁').calls = (project e₂ f₂.cpu evs₂').calls := by
    change calls e₁ evs₁' = calls e₂ evs₂'; rw [hCal₁, hCal₂]
  have hRefEq : GetCurrentEpoch.ref a.preset m₁ a.state = GetCurrentEpoch.ref a.preset m₂ a.state := by
    have hmin := beaconStateMinBytes_ge56 a.preset
    have hsame8 : ∀ k < 8, m₁ (BitVec.ofNat 64 (a.state + 48 + k)) = m₂ (BitVec.ofNat 64 (a.state + 48 + k)) := fun k hk => by
      apply hpubBytes
      · change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
        unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hent₁.2.1; unfold Fits at this; omega)]; omega
      · exact not_false
    have hu := u64At_of_sameBytes m₁ m₂ (a.state + 48) hsame8
    simp only [GetCurrentEpoch.ref, GetCurrentEpoch.stateAt, GetCurrentEpoch.beaconStateSlotOffset, hu]
  have hStepEq : (project e₁ f₁.cpu evs₁').steps = (project e₂ f₂.cpu evs₂').steps := by
    change evs₁'.length = evs₂'.length; rw [hLen₁, hLen₂, hRefEq]
  exact ⟨hRdEq, hWrEq, hCalEq, rfl, hStepEq⟩

section Witness

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) : Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) : (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + m = k
    · subst heq; simp
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      exact ih ⟨hk.1, by omega⟩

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
      have hne : ¬(base = base + (i' + 1)) := by omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      have hlen : i' < rest.length := by simp at hi; omega
      have ih' := ih (base + 1) i' hlen
      rw [show base + 1 + i' = base + (i' + 1) by omega] at ih'
      simpa [Std.ExtHashMap.get?_eq_getElem?] using ih'

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : ¬(base = k) := by simp at hk; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    have hk' : k < base + 1 ∨ base + 1 + rest.length ≤ k := by simp at hk; omega
    simpa [Std.ExtHashMap.get?_eq_getElem?] using ih (base + 1) hk'

private def nvHiFd : BitVec 20 := 0#20
private def nvLoFd : BitVec 12 := 0xf8#12
private def nvHi0 : BitVec 20 := 0#20
private def nvLo0 : BitVec 12 := 0xf6#12
private def nvHi1 : BitVec 20 := 0#20
private def nvLo1 : BitVec 12 := 0xf8#12
private def nvHi2 : BitVec 20 := 0#20
private def nvLo2 : BitVec 12 := 0x1e6#12
private def nvHi3 : BitVec 20 := 0#20
private def nvLo3 : BitVec 12 := 0x1f8#12

private def nvBase : Addr := 0x80000000#64
private def nvFdBase : Addr := 0x80000100#64
private def nvC0Base : Addr := 0x80000200#64
private def nvC1Base : Addr := 0x80000300#64
private def nvC2Base : Addr := 0x80000400#64
private def nvC3Base : Addr := 0x80000500#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨.mainnet, 0x81000000, 0x82000000⟩

private def nvMainBytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 36 => linkedByte nvHiFd nvLoFd i.1)
private def nvFdBytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 50 => _root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.linkedByte .mainnet nvHi0 nvLo0 i.1)
private def nvC0Bytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 40 => _root_.Lantern.RISCV64.lantern_get_previous_epoch.linkedByte nvHi1 nvLo1 nvHi2 nvLo2 i.1)
private def nvC1Bytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 22 => _root_.Lantern.Proofs.RISCV64.lantern_get_current_epoch.linkedByte nvHi3 nvLo3 i.1)
private def nvC2Bytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 20 => _root_.Lantern.RISCV64.lantern_saturating_sub.linkedByte i.1)
private def nvC3Bytes : List (BitVec 8) :=
  List.ofFn (fun i : Fin 10 => (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes .mainnet)[i.1]!.toBitVec)

private theorem nvMainBytes_len : nvMainBytes.length = 36 := List.length_ofFn
private theorem nvFdBytes_len : nvFdBytes.length = 50 := List.length_ofFn
private theorem nvC0Bytes_len : nvC0Bytes.length = 40 := List.length_ofFn
private theorem nvC1Bytes_len : nvC1Bytes.length = 22 := List.length_ofFn
private theorem nvC2Bytes_len : nvC2Bytes.length = 20 := List.length_ofFn
private theorem nvC3Bytes_len : nvC3Bytes.length = 10 := List.length_ofFn

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j => simpa using ih j (Nat.lt_of_succ_lt_succ hi)

private theorem list_ofFn_get! {n : Nat} (f : Fin n → BitVec 8) (i : Nat) (hi : i < n) :
    (List.ofFn f)[i]! = f ⟨i, hi⟩ := by
  rw [list_getElem!_eq (List.ofFn f) i (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn]

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 36 then nvMainBytes[p.toNat - 0x80000000]!
  else if 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 50 then nvFdBytes[p.toNat - 0x80000100]!
  else if 0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 40 then nvC0Bytes[p.toNat - 0x80000200]!
  else if 0x80000300 ≤ p.toNat ∧ p.toNat < 0x80000300 + 22 then nvC1Bytes[p.toNat - 0x80000300]!
  else if 0x80000400 ≤ p.toNat ∧ p.toNat < 0x80000400 + 20 then nvC2Bytes[p.toNat - 0x80000400]!
  else if 0x80000500 ≤ p.toNat ∧ p.toNat < 0x80000500 + 10 then nvC3Bytes[p.toNat - 0x80000500]!
  else 0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  let m0 := fillZeros ∅ 0x80000000 0x80000000
  let m1 := fillBytes m0 0x80000000 nvMainBytes
  let m2 := fillBytes m1 0x80000100 nvFdBytes
  let m3 := fillBytes m2 0x80000200 nvC0Bytes
  let m4 := fillBytes m3 0x80000300 nvC1Bytes
  let m5 := fillBytes m4 0x80000400 nvC2Bytes
  fillBytes m5 0x80000500 nvC3Bytes

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.state
      else if r = 11#5 then addr nvArgs.out
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine := scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees (fun a n => decide (RAMWindow a n)) nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  have hwin : RAMWindow p 1 := of_decide_eq_true hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  let m0 := fillZeros ∅ 0x80000000 0x80000000
  let m1 := fillBytes m0 0x80000000 nvMainBytes
  let m2 := fillBytes m1 0x80000100 nvFdBytes
  let m3 := fillBytes m2 0x80000200 nvC0Bytes
  let m4 := fillBytes m3 0x80000300 nvC1Bytes
  let m5 := fillBytes m4 0x80000400 nvC2Bytes
  by_cases hc3 : 0x80000500 ≤ p.toNat ∧ p.toNat < 0x80000500 + 10
  · have hlen : p.toNat - 0x80000500 < nvC3Bytes.length := by rw [nvC3Bytes_len]; omega
    have hhit := fillBytes_get?_hit m5 0x80000500 nvC3Bytes (p.toNat - 0x80000500) hlen
    rw [show 0x80000500 + (p.toNat - 0x80000500) = p.toNat by omega] at hhit; rw [hhit]; dsimp only [nvMem]
    have hM : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 36) := by omega
    have hF : ¬(0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 50) := by omega
    have h0 : ¬(0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 40) := by omega
    have h1 : ¬(0x80000300 ≤ p.toNat ∧ p.toNat < 0x80000300 + 22) := by omega
    have h2 : ¬(0x80000400 ≤ p.toNat ∧ p.toNat < 0x80000400 + 20) := by omega
    simp only [hM, hF, h0, h1, h2, hc3, and_self, ↓reduceIte]
    exact congrArg some (list_getElem!_eq nvC3Bytes (p.toNat - 0x80000500) hlen).symm
  · rw [fillBytes_get?_miss m5 0x80000500 nvC3Bytes p.toNat (by rw [nvC3Bytes_len]; omega)]
    by_cases hc2 : 0x80000400 ≤ p.toNat ∧ p.toNat < 0x80000400 + 20
    · have hlen : p.toNat - 0x80000400 < nvC2Bytes.length := by rw [nvC2Bytes_len]; omega
      have hhit := fillBytes_get?_hit m4 0x80000400 nvC2Bytes (p.toNat - 0x80000400) hlen
      rw [show 0x80000400 + (p.toNat - 0x80000400) = p.toNat by omega] at hhit; rw [hhit]; dsimp only [nvMem]
      have hM : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 36) := by omega
      have hF : ¬(0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 50) := by omega
      have h0 : ¬(0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 40) := by omega
      have h1 : ¬(0x80000300 ≤ p.toNat ∧ p.toNat < 0x80000300 + 22) := by omega
      simp only [hM, hF, h0, h1, hc2, and_self, ↓reduceIte]
      exact congrArg some (list_getElem!_eq nvC2Bytes (p.toNat - 0x80000400) hlen).symm
    · rw [fillBytes_get?_miss m4 0x80000400 nvC2Bytes p.toNat (by rw [nvC2Bytes_len]; omega)]
      by_cases hc1 : 0x80000300 ≤ p.toNat ∧ p.toNat < 0x80000300 + 22
      · have hlen : p.toNat - 0x80000300 < nvC1Bytes.length := by rw [nvC1Bytes_len]; omega
        have hhit := fillBytes_get?_hit m3 0x80000300 nvC1Bytes (p.toNat - 0x80000300) hlen
        rw [show 0x80000300 + (p.toNat - 0x80000300) = p.toNat by omega] at hhit; rw [hhit]; dsimp only [nvMem]
        have hM : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 36) := by omega
        have hF : ¬(0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 50) := by omega
        have h0 : ¬(0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 40) := by omega
        simp only [hM, hF, h0, hc1, and_self, ↓reduceIte]
        exact congrArg some (list_getElem!_eq nvC1Bytes (p.toNat - 0x80000300) hlen).symm
      · rw [fillBytes_get?_miss m3 0x80000300 nvC1Bytes p.toNat (by rw [nvC1Bytes_len]; omega)]
        by_cases hc0 : 0x80000200 ≤ p.toNat ∧ p.toNat < 0x80000200 + 40
        · have hlen : p.toNat - 0x80000200 < nvC0Bytes.length := by rw [nvC0Bytes_len]; omega
          have hhit := fillBytes_get?_hit m2 0x80000200 nvC0Bytes (p.toNat - 0x80000200) hlen
          rw [show 0x80000200 + (p.toNat - 0x80000200) = p.toNat by omega] at hhit; rw [hhit]; dsimp only [nvMem]
          have hM : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 36) := by omega
          have hF : ¬(0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 50) := by omega
          simp only [hM, hF, hc0, and_self, ↓reduceIte]
          exact congrArg some (list_getElem!_eq nvC0Bytes (p.toNat - 0x80000200) hlen).symm
        · rw [fillBytes_get?_miss m2 0x80000200 nvC0Bytes p.toNat (by rw [nvC0Bytes_len]; omega)]
          by_cases hcF : 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 50
          · have hlen : p.toNat - 0x80000100 < nvFdBytes.length := by rw [nvFdBytes_len]; omega
            have hhit := fillBytes_get?_hit m1 0x80000100 nvFdBytes (p.toNat - 0x80000100) hlen
            rw [show 0x80000100 + (p.toNat - 0x80000100) = p.toNat by omega] at hhit; rw [hhit]; dsimp only [nvMem]
            have hM : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 36) := by omega
            simp only [hM, hcF, and_self, ↓reduceIte]
            exact congrArg some (list_getElem!_eq nvFdBytes (p.toNat - 0x80000100) hlen).symm
          · rw [fillBytes_get?_miss m1 0x80000100 nvFdBytes p.toNat (by rw [nvFdBytes_len]; omega)]
            by_cases hcM : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 36
            · have hlen : p.toNat - 0x80000000 < nvMainBytes.length := by rw [nvMainBytes_len]; omega
              have hhit := fillBytes_get?_hit m0 0x80000000 nvMainBytes (p.toNat - 0x80000000) hlen
              rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hhit; rw [hhit]; dsimp only [nvMem]
              simp only [hcM, and_self, ↓reduceIte]
              exact congrArg some (list_getElem!_eq nvMainBytes (p.toNat - 0x80000000) hlen).symm
            · rw [fillBytes_get?_miss m0 0x80000000 nvMainBytes p.toNat
                  (by rw [nvMainBytes_len]; have := hwin.1; right; omega),
                fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hwin.1, by have := hwin.2; omega⟩]
              simp [nvMem, hcM, hcF, hc0, hc1, hc2, hc3]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hnvBase : nvBase.toNat = 0x80000000 := rfl
  have hnvFdBase : nvFdBase.toNat = 0x80000100 := rfl
  have hnvC0Base : nvC0Base.toNat = 0x80000200 := rfl
  have hnvC1Base : nvC1Base.toNat = 0x80000300 := rfl
  have hnvC2Base : nvC2Base.toNat = 0x80000400 := rfl
  have hnvC3Base : nvC3Base.toNat = 0x80000500 := rfl
  have hnvSp : nvSp.toNat = 0x90000000 := rfl
  have hnvRa : nvRa.toNat = 0x80001000 := rfl
  have hnvReg2 : nvCpu.reg 2 = nvSp := rfl
  have hBytesLen : bytes0.size = 36 := rfl
  have hFdBytesLen : (_root_.Lantern.Proofs.RISCV64.lantern_get_finality_delay.presetBytes .mainnet).size = 50 := rfl
  have hFdAlignedLen : fdTextAlignedBytes .mainnet = 52 := rfl
  let canWritePred : Addr → Nat → Bool := fun a n => decide (RAMWindow a n ∧ ∀ k < n,
    ¬Within nvBase.toNat 36 (a + BitVec.ofNat 64 k) ∧
    ¬Within nvFdBase.toNat 52 (a + BitVec.ofNat 64 k) ∧
    ¬Within nvC0Base.toNat 40 (a + BitVec.ofNat 64 k) ∧
    ¬Within nvC1Base.toNat 24 (a + BitVec.ofNat 64 k) ∧
    ¬Within nvC2Base.toNat 20 (a + BitVec.ofNat 64 k) ∧
    ¬Within nvC3Base.toNat 10 (a + BitVec.ofNat 64 k))
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 144
      canRead := fun a n => decide (RAMWindow a n)
      canWrite := canWritePred
      calleeName := fun a =>
        if a = nvFdBase then "lantern_get_finality_delay"
        else if a = nvC0Base then "lantern_get_previous_epoch"
        else if a = nvC1Base then "lantern_get_current_epoch"
        else if a = nvC2Base then "lantern_saturating_sub"
        else if a = nvC3Base then "lantern_compute_epoch_at_slot"
        else ""
      view := StateAgrees (fun a n => decide (RAMWindow a n)) nvSail nvCpu
      board := ScalarBoard nvSail
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → decide (RAMWindow p 1) = true
      placed := RAMWindow nvBase 36 ∧ nvBase.toNat % 4 = 0 ∧
        (∀ j < 36, decide (RAMWindow (nvBase + BitVec.ofNat 64 j) 1) = true) ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHiFd nvLoFd i
      execRun := SailDWalk (fun a n => decide (RAMWindow a n)) 0 }
  have hPlaced : e.placed :=
    ⟨by unfold RAMWindow; rw [hnvBase]; omega,
     by dsimp only [nvBase]; decide,
     fun j hj => decide_eq_true (by unfold RAMWindow; rw [addr_add_toNat (by rw [hnvBase]; omega), hnvBase]; omega),
     fun i hi => by
       rw [hBytesLen] at hi; change nvMem _ = _; dsimp only [nvMem]
       have hadd : (nvBase + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by
         rw [addr_add_toNat (by rw [hnvBase]; omega), hnvBase]
       have hcM : 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + 36 := by omega
       rw [hadd]; simp only [hcM, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
       dsimp only [nvMainBytes]; exact list_ofFn_get! _ i hi⟩
  have hpr : HasCalleePreset e .mainnet := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => of_decide_eq_true h, rfl,
      nvFdBase, nvC0Base, nvC1Base, nvC2Base, nvC3Base,
      nvHiFd, nvHi0, nvHi1, nvHi2, nvHi3, nvLoFd, nvLo0, nvLo1, nvLo2, nvLo3,
      rfl,
      by simp [e],
      by dsimp only [e, nvFdBase, nvC0Base]; decide,
      by dsimp only [e, nvFdBase, nvC0Base, nvC1Base]; decide,
      by dsimp only [e, nvFdBase, nvC0Base, nvC1Base, nvC2Base]; decide,
      by dsimp only [e, nvFdBase, nvC0Base, nvC1Base, nvC2Base, nvC3Base]; decide,
      by decide, by decide, by decide, by decide, by decide, rfl,
      by unfold RAMWindow; rw [hnvFdBase, hFdAlignedLen]; omega, by decide,
      fun j hj => decide_eq_true (by unfold RAMWindow; rw [hFdAlignedLen] at hj; rw [addr_add_toNat (by rw [hnvFdBase]; omega), hnvFdBase]; omega),
      fun q hq => by
        unfold Within at hq; rw [hnvFdBase, hFdAlignedLen] at hq
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2, hnvSp]; omega
        · simp only [e, image, Within, hnvBase, hBytesLen]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]; intro ⟨_, h⟩
          have h0 := (h 0 (by omega)).2.1; simp only [BitVec.add_zero] at h0
          exact h0 (by unfold Within; rw [hnvFdBase]; omega),
      fun i hi => by
        rw [hFdBytesLen] at hi; change nvMem _ = _; dsimp only [nvMem]
        have hadd : (nvFdBase + BitVec.ofNat 64 i).toNat = 0x80000100 + i := by
          rw [addr_add_toNat (by rw [hnvFdBase]; omega), hnvFdBase]
        have hM : ¬(0x80000000 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000000 + 36) := by omega
        have hF : 0x80000100 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000100 + 50 := by omega
        rw [hadd]; simp only [hM, hF, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        dsimp only [nvFdBytes]; exact list_ofFn_get! _ i hi,
      by unfold RAMWindow; rw [hnvC0Base]; omega, by decide,
      fun j hj => decide_eq_true (by unfold RAMWindow; rw [addr_add_toNat (by rw [hnvC0Base]; omega), hnvC0Base]; omega),
      fun q hq => by
        unfold Within at hq; rw [hnvC0Base] at hq
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2, hnvSp]; omega
        · simp only [e, image, Within, hnvBase, hBytesLen]; omega
        · unfold Within; rw [hnvFdBase, hFdAlignedLen]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]; intro ⟨_, h⟩
          have h0 := (h 0 (by omega)).2.2.1; simp only [BitVec.add_zero] at h0
          exact h0 (by unfold Within; rw [hnvC0Base]; omega),
      fun i hi => by
        change nvMem _ = _; dsimp only [nvMem]
        have hadd : (nvC0Base + BitVec.ofNat 64 i).toNat = 0x80000200 + i := by
          rw [addr_add_toNat (by rw [hnvC0Base]; omega), hnvC0Base]
        have hM : ¬(0x80000000 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000000 + 36) := by omega
        have hF : ¬(0x80000100 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000100 + 50) := by omega
        have h0 : 0x80000200 ≤ 0x80000200 + i ∧ 0x80000200 + i < 0x80000200 + 40 := by omega
        rw [hadd]; simp only [hM, hF, h0, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        dsimp only [nvC0Bytes]; exact list_ofFn_get! _ i hi,
      by unfold RAMWindow; rw [hnvC1Base]; omega, by decide,
      fun j hj => decide_eq_true (by unfold RAMWindow; rw [addr_add_toNat (by rw [hnvC1Base]; omega), hnvC1Base]; omega),
      fun q hq => by
        unfold Within at hq; rw [hnvC1Base] at hq
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2, hnvSp]; omega
        · simp only [e, image, Within, hnvBase, hBytesLen]; omega
        · unfold Within; rw [hnvFdBase, hFdAlignedLen]; omega
        · unfold Within; rw [hnvC0Base]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]; intro ⟨_, h⟩
          have h0 := (h 0 (by omega)).2.2.2.1; simp only [BitVec.add_zero] at h0
          exact h0 (by unfold Within; rw [hnvC1Base]; omega),
      fun i hi => by
        change nvMem _ = _; dsimp only [nvMem]
        have hadd : (nvC1Base + BitVec.ofNat 64 i).toNat = 0x80000300 + i := by
          rw [addr_add_toNat (by rw [hnvC1Base]; omega), hnvC1Base]
        have hM : ¬(0x80000000 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000000 + 36) := by omega
        have hF : ¬(0x80000100 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000100 + 50) := by omega
        have h0 : ¬(0x80000200 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000200 + 40) := by omega
        have h1 : 0x80000300 ≤ 0x80000300 + i ∧ 0x80000300 + i < 0x80000300 + 22 := by omega
        rw [hadd]; simp only [hM, hF, h0, h1, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        dsimp only [nvC1Bytes]; exact list_ofFn_get! _ i hi,
      by unfold RAMWindow; rw [hnvC3Base]; omega, by decide,
      fun j hj => decide_eq_true (by unfold RAMWindow; rw [addr_add_toNat (by rw [hnvC3Base]; omega), hnvC3Base]; omega),
      fun q hq => by
        unfold Within at hq; rw [hnvC3Base] at hq
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2, hnvSp]; omega
        · simp only [e, image, Within, hnvBase, hBytesLen]; omega
        · unfold Within; rw [hnvFdBase, hFdAlignedLen]; omega
        · unfold Within; rw [hnvC0Base]; omega
        · unfold Within; rw [hnvC1Base]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]; intro ⟨_, h⟩
          have h0 := (h 0 (by omega)).2.2.2.2.2; simp only [BitVec.add_zero] at h0
          exact h0 (by unfold Within; rw [hnvC3Base]; omega),
      fun i hi => by
        change nvMem _ = _; dsimp only [nvMem]
        have hadd : (nvC3Base + BitVec.ofNat 64 i).toNat = 0x80000500 + i := by
          rw [addr_add_toNat (by rw [hnvC3Base]; omega), hnvC3Base]
        have hM : ¬(0x80000000 ≤ 0x80000500 + i ∧ 0x80000500 + i < 0x80000000 + 36) := by omega
        have hF : ¬(0x80000100 ≤ 0x80000500 + i ∧ 0x80000500 + i < 0x80000100 + 50) := by omega
        have h0 : ¬(0x80000200 ≤ 0x80000500 + i ∧ 0x80000500 + i < 0x80000200 + 40) := by omega
        have h1 : ¬(0x80000300 ≤ 0x80000500 + i ∧ 0x80000500 + i < 0x80000300 + 22) := by omega
        have h2 : ¬(0x80000400 ≤ 0x80000500 + i ∧ 0x80000500 + i < 0x80000400 + 20) := by omega
        have h3 : 0x80000500 ≤ 0x80000500 + i ∧ 0x80000500 + i < 0x80000500 + 10 := by omega
        rw [hadd]; simp only [hM, hF, h0, h1, h2, h3, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        dsimp only [nvC3Bytes]; exact list_ofFn_get! _ i hi,
      by unfold RAMWindow; rw [hnvC2Base]; omega, by decide,
      fun j hj => decide_eq_true (by unfold RAMWindow; rw [addr_add_toNat (by rw [hnvC2Base]; omega), hnvC2Base]; omega),
      fun q hq => by
        unfold Within at hq; rw [hnvC2Base] at hq
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2, hnvSp]; omega
        · simp only [e, image, Within, hnvBase, hBytesLen]; omega
        · unfold Within; rw [hnvFdBase, hFdAlignedLen]; omega
        · unfold Within; rw [hnvC0Base]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]; intro ⟨_, h⟩
          have h0 := (h 0 (by omega)).2.2.2.2.1; simp only [BitVec.add_zero] at h0
          exact h0 (by unfold Within; rw [hnvC2Base]; omega),
      fun i hi => by
        change nvMem _ = _; dsimp only [nvMem]
        have hadd : (nvC2Base + BitVec.ofNat 64 i).toNat = 0x80000400 + i := by
          rw [addr_add_toNat (by rw [hnvC2Base]; omega), hnvC2Base]
        have hM : ¬(0x80000000 ≤ 0x80000400 + i ∧ 0x80000400 + i < 0x80000000 + 36) := by omega
        have hF : ¬(0x80000100 ≤ 0x80000400 + i ∧ 0x80000400 + i < 0x80000100 + 50) := by omega
        have h0 : ¬(0x80000200 ≤ 0x80000400 + i ∧ 0x80000400 + i < 0x80000200 + 40) := by omega
        have h1 : ¬(0x80000300 ≤ 0x80000400 + i ∧ 0x80000400 + i < 0x80000300 + 22) := by omega
        have h2 : 0x80000400 ≤ 0x80000400 + i ∧ 0x80000400 + i < 0x80000400 + 20 := by omega
        rw [hadd]; simp only [hM, hF, h0, h1, h2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        dsimp only [nvC2Bytes]; exact list_ofFn_get! _ i hi⟩
  have hEnt : spec.entry nvMem nvArgs := by
    refine ⟨by decide, by unfold Fits; simp [nvArgs, GetCurrentEpoch.beaconStateMinBytes],
      by decide, by unfold Fits; simp [nvArgs], by simp [Apart, nvArgs, GetCurrentEpoch.beaconStateMinBytes], Nat.zero_le _⟩
  refine ⟨e, nvMem, nvArgs, hEnt, ⟨⟨.mainnet, hpr⟩, ?_⟩, hpr⟩
  exact
    { board := nvSail_board
      view := nvSail_view
      placed := hPlaced
      imageRead := fun p hp => decide_eq_true (by
        unfold Within at hp; rw [hnvBase, hBytesLen] at hp; unfold RAMWindow; omega)
      memory := fun _ => rfl
      pc := by dsimp only [e]; rw [BitVec.add_zero]; rfl
      argCount := by decide
      argRegs := fun i hi => by
        simp only [argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
      argFit := fun x hx => by
        simp only [argsList, nvArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by dsimp only [e]; rw [hnvReg2, hnvSp]
      stackBound := rfl
      stackRAM := by dsimp only [e, spec, stackBytes]; rw [hnvReg2, hnvSp]; omega
      raEven := by dsimp only [e]; change nvRa.toNat % 2 = 0; rw [hnvRa]
      stackApart := fun p hst => by
        unfold stack at hst; dsimp only [e] at hst; rw [hnvReg2, hnvSp] at hst
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within; dsimp only [e]; rw [hnvBase, hBytesLen]; omega
        · change ¬Within nvArgs.state (GetCurrentEpoch.beaconStateMinBytes nvArgs.preset) p
          unfold Within; simp [nvArgs, GetCurrentEpoch.beaconStateMinBytes]; omega
        · change ¬Within nvArgs.out 8 p; unfold Within; simp [nvArgs]; omega
      dataApart := fun p hw him => by
        change Within nvArgs.out 8 p at hw
        unfold image Within at him; dsimp only [e] at him; rw [hnvBase, hBytesLen] at him
        unfold Within at hw; simp [nvArgs] at hw; omega
      stackPerm := fun p hst => by
        unfold stack at hst; dsimp only [e] at hst; rw [hnvReg2, hnvSp] at hst
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_⟩
        simp only [e, canWritePred, decide_eq_true_eq]
        refine ⟨by unfold RAMWindow; omega, fun k hk => ?_⟩
        have hk0 : k = 0 := by omega
        subst hk0; simp only [BitVec.add_zero]
        exact ⟨by unfold Within; rw [hnvBase]; omega, by unfold Within; rw [hnvFdBase]; omega,
          by unfold Within; rw [hnvC0Base]; omega, by unfold Within; rw [hnvC1Base]; omega,
          by unfold Within; rw [hnvC2Base]; omega, by unfold Within; rw [hnvC3Base]; omega⟩
      readPerm := fun p hr => by
        change Within nvArgs.state (GetCurrentEpoch.beaconStateMinBytes nvArgs.preset) p at hr
        unfold Within at hr; simp [nvArgs, GetCurrentEpoch.beaconStateMinBytes] at hr
        exact decide_eq_true (by unfold RAMWindow; omega)
      writePerm := fun p hw => by
        change Within nvArgs.out 8 p at hw; unfold Within at hw; simp [nvArgs] at hw
        refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_⟩
        simp only [e, canWritePred, decide_eq_true_eq]
        refine ⟨by unfold RAMWindow; omega, fun k hk => ?_⟩
        have hk0 : k = 0 := by omega
        subst hk0; simp only [BitVec.add_zero]
        exact ⟨by unfold Within; rw [hnvBase]; omega, by unfold Within; rw [hnvFdBase]; omega,
          by unfold Within; rw [hnvC0Base]; omega, by unfold Within; rw [hnvC1Base]; omega,
          by unfold Within; rw [hnvC2Base]; omega, by unfold Within; rw [hnvC3Base]; omega⟩ }

end Witness

end Lantern.RISCV64.lantern_is_in_inactivity_leak
