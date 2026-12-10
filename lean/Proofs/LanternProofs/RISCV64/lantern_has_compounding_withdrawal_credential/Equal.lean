import LanternReference.IsCompoundingWithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternModels.RISCV64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_has_compounding_withdrawal_credentialImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_is_compounding_withdrawal_credential.Equal

/-!
RISC-V (`RV64GC`, LP64D) `equal`, `publicTrace`, and `nonVacuity` proofs for
`lantern_has_compounding_withdrawal_credential` on the built-code image
`Lantern.Models.RISCV64.lantern_has_compounding_withdrawal_credential.{bytes0, relocations0}`,
composing `Lantern.RISCV64.lantern_is_compounding_withdrawal_credential.equal` across
`auipc ra, hi20; jalr ra, lo12(ra)` (`R_RISCV_CALL_PLT` at `+0x8`).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_has_compounding_withdrawal_credential
open Lantern.Reference
open Lantern.Reference.HasCompoundingWithdrawalCredential
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData

private abbrev CalleeBytes :=
  Lantern.Models.RISCV64.lantern_is_compounding_withdrawal_credential.bytes0

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 14

/-! ## Linked Built-Code Image (`bytes0` + `R_RISCV_CALL_PLT` at `+0x8`) -/

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| (0x00000097#32 : BitVec 32)

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| (0x000080e7#32 : BitVec 32)

def linkedByte (hi20 : BitVec 20) (lo12 : BitVec 12) (i : Nat) : BitVec 8 :=
  let w8 := auipcWord hi20
  let w12 := jalrWord lo12
  if i = 8 then w8.extractLsb' 0 8
  else if i = 9 then w8.extractLsb' 8 8
  else if i = 10 then w8.extractLsb' 16 8
  else if i = 11 then w8.extractLsb' 24 8
  else if i = 12 then w12.extractLsb' 0 8
  else if i = 13 then w12.extractLsb' 8 8
  else if i = 14 then w12.extractLsb' 16 8
  else if i = 15 then w12.extractLsb' 24 8
  else bytes0[i]!.toBitVec

private abbrev inst0 : instruction := .Make_instruction_C (.C_ADDI (0x30#6, .Regidx 2#5))
private abbrev inst1 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5))
private abbrev inst2 : instruction := .Make_instruction_I (.ITYPE (0x030#12, .Regidx 10#5, .Regidx 10#5, .ADDI))
private abbrev inst3 (hi20 : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC))
private abbrev inst4 (lo12 : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5))
private abbrev inst5 : instruction := .Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5))
private abbrev inst6 : instruction := .Make_instruction_C (.C_ADDI (0x10#6, .Regidx 2#5))
private abbrev inst7 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private abbrev cInst0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, true, 1))
private abbrev cInst1 : instruction := .Make_instruction_C (.C_ADDI (0x3e#6, .Regidx 12#5))
private abbrev cInst2 : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 12#5, .SLTIU))
private abbrev cInst3 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev cInst4 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev cInst5 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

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
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5)) => [⟨true, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5)) => [⟨false, s.reg 2#5, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, true, 1)) => [⟨false, s.reg 10#5, 1⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) => [⟨true, s.reg 11#5, 8⟩]
  | _ => []

def targetAt (s : CPU) : instruction → Option Addr
  | .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)) =>
      some (Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1)
  | _ => none

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i, targetAt s i⟩

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI (0x30#6, .Regidx 2#5)) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64)
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 1#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5) (s.reg 1#5) }
  | .Make_instruction_I (.ITYPE (0x030#12, .Regidx 10#5, .Regidx 10#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 10#5 (s.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64)
  | .Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)) =>
      { cpuPut s 1#5 (cpuAdvance s 4).pc with
        pc := Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1 }
  | .Make_instruction_C (.C_LDSP (0#6, .Regidx 1#5)) =>
      cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5))
  | .Make_instruction_C (.C_ADDI (0x10#6, .Regidx 2#5)) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64)
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | i =>
      Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s i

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
      obtain ⟨hm, hs, he⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) he⟩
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
      simp [isCall] at hCall₁; split at hCall₁ <;> cases hCall₁ <;> simp [isRet] at hRet₂
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      simp [isCall] at hCall₁; split at hCall₁ <;> cases hCall₁ <;> simp [isRet] at hRet₂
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
  ∃ calleeBase : Addr, ∃ hi20 : BitVec 20, ∃ lo12 : BitVec 12,
    relocations0 = [⟨0x8, "lantern_is_compounding_withdrawal_credential", "R_RISCV_CALL_PLT"⟩] ∧
    e.calleeName calleeBase = "lantern_is_compounding_withdrawal_credential" ∧
    (e.base + 8#64 + (hi20.signExtend 64 <<< 12)) + lo12.signExtend 64 = calleeBase ∧
    e.placed = (RAMWindow e.base 24 ∧ e.base.toNat % 4 = 0 ∧
      e.canRead (e.base + 22#64) 1 = true ∧ e.canRead (e.base + 23#64) 1 = true ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i) ∧
    RAMWindow calleeBase 16 ∧ calleeBase.toNat % 4 = 0 ∧
    (∀ p, Within calleeBase.toNat 16 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
    (∀ i < CalleeBytes.size,
      e.cpu.mem (calleeBase + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec)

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

private theorem dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1141#16).run s = .ok inst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe006#16).run s = .ok inst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x03050513#32).run s = .ok inst2 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec3 (s : SailMachine) (b : ScalarBoard s) (hi20 : BitVec 20) :
    (ext_decode (auipcWord hi20)).run s = .ok (inst3 hi20) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    show ∀ st, (encdec_uop_backwards 23#7).run st = .ok .AUIPC st from fun _ => rfl,
    auipc_ne_24595, auipc_ne_ntl, auipc_ne_32, auipc_ne_11_0,
    auipc_reg1, auipc_op, auipc_extract_31_12,
    Bool.and_false, ite_false, ite_true]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec4 (s : SailMachine) (b : ScalarBoard s) (lo12 : BitVec 12) :
    (ext_decode (jalrWord lo12)).run s = .ok (inst4 lo12) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_19_0, jalr_ne_pause, jalr_ne_lpad,
    jalr_rs1, jalr_funct3, jalr_rd, jalr_op, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]

private theorem dec5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6082#16).run s = .ok inst5 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec6 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0141#16).run s = .ok inst6 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec7 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok inst7 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

/-! ## Callee Decode Lemmas (to bridge `ScalarBoard` across `Callee.SailWalk`) -/

private theorem run_dec_reg (word : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem cDec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00054603#32).run s = .ok cInst0 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_dec_reg,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  congr

private theorem cDec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1679#16).run s = .ok cInst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_dec_reg,
    show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem cDec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00163613#32).run s = .ok cInst2 s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_dec_reg,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  congr

private theorem cDec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe190#16).run s = .ok cInst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem cDec4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok cInst4 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_dec_reg, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem cDec5 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok cInst5 s := dec7 s b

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

private theorem read16_linked (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (off : Nat) (hoff : off + 1 < 22)
    (hMem : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((linkedByte hi20 lo12 (off + 1)).append (linkedByte hi20 lo12 off)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

private theorem read32_linked (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (off : Nat) (hoff : off + 3 < 22)
    (hMem : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((linkedByte hi20 lo12 (off + 3)).append (linkedByte hi20 lo12 (off + 2))).append
        (linkedByte hi20 lo12 (off + 1))).append (linkedByte hi20 lo12 off)) := by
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

private theorem read16_callee (s : CPU) (base : Addr) (off : Nat) (hoff : off + 1 < 16)
    (hMem : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((CalleeBytes[off + 1]!.toBitVec).append (CalleeBytes[off]!.toBitVec)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

private theorem read32_callee (s : CPU) (base : Addr) (off : Nat) (hoff : off + 3 < 16)
    (hMem : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((CalleeBytes[off + 3]!.toBitVec).append (CalleeBytes[off + 2]!.toBitVec)).append
        (CalleeBytes[off + 1]!.toBitVec)).append (CalleeBytes[off]!.toBitVec)) := by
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

private theorem step_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some inst0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst0) := by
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
    rw [hPc, read16_linked s base hi20 lo12 0 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x1141#16 : BitVec 16) = true := by decide
  let exp0 : instruction :=
    .Make_instruction_I (.ITYPE ((0x30#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported inst0).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp0) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp0]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((0x30#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
  dsimp only at hexec
  rw [show ((0x30#6 : BitVec 6).signExtend 12).signExtend 64 = (0x30#6 : BitVec 6).signExtend 64 from by decide] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst0 exp0 2#5
      (s.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x1141#16 hw16 hrvc inst0 (dec0 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 2)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst1) := by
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
    rw [hPc, read16_linked s base hi20 lo12 2 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0xe006#16 : BitVec 16) = true := by decide
  let exp1 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 1#5, .Regidx 2#5, 8))
  have hexpand : (executeSupported inst1).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp1) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp1]; rfl
  have ha0 : s.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 2#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst1 1#5 2#5 0#12
      (by rwa [ha0]) (by rwa [ha0]) hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0xe006#16 hw16 hrvc inst1 (dec1 m hBoard) hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst1) := by
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp
    rw [hagree'.ram p hp]
    dsimp only [cpuStep, store64Mem]
    rw [ha0]
    rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m', stepScalar.run m = .ok (some inst2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst2) := by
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
    rw [hPc, read32_linked s base hi20 lo12 4 (by decide) hCode]; simp [linkedByte]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi20 lo12 4 (by decide) hCode]; simp [linkedByte]; decide
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _)
    0x030#12 10#5 10#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 inst2 10#5 (s.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) hexec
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
    0x03050513#32 hw32 hnrvc inst2 (dec2 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 8) :
    ∃ m', stepScalar.run m = .ok (some (inst3 hi20)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (inst3 hi20)) := by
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
  have hw32 : readValue s.mem s.pc 4 = auipcWord hi20 := by
    rw [hPc, read32_linked s base hi20 lo12 8 (by decide) hCode]
    simpa [linkedByte] using word32_bytes_roundtrip (auipcWord hi20)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi20 lo12 8 (by decide) hCode]
    simp only [linkedByte]
    exact isRVC_of_low3 _ _ (auipc_low_mod4 hi20)
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 1#5 hi20
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 (inst3 hi20) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64) hexec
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
    (auipcWord hi20) hw32 hnrvc (inst3 hi20) (dec3 m hBoard hi20) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 12)
    (hTargetMod : (s.reg 1#5 + lo12.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (inst4 lo12)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (inst4 lo12)) := by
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
  have hw32 : readValue s.mem s.pc 4 = jalrWord lo12 := by
    rw [hPc, read32_linked s base hi20 lo12 12 (by decide) hCode]
    simp only [linkedByte]
    exact word32_bytes_roundtrip (jalrWord lo12)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi20 lo12 12 (by decide) hCode]
    simp only [linkedByte]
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
    (jalrWord lo12) hw32 hnrvc (inst4 lo12) (dec4 m hBoard lo12) hret
  have hMask : Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1 =
      s.reg 1#5 + lo12.signExtend 64 := sail_update_even _ hTargetMod
  have hagree'' : StateAgrees canRead m' (cpuStep s (inst4 lo12)) := by
    simpa [cpuStep, hMask] using hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 16)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst5) := by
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
    rw [hPc, read16_linked s base hi20 lo12 16 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x6082#16 : BitVec 16) = true := by decide
  let exp5 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 2#5, .Regidx 1#5, false, 8))
  have hexpand : (executeSupported inst5).run (setNextPC m (cpuAdvance s 2).pc) =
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
    retire_gpr_expanded m s hAgree hBoard 2 inst5 exp5 1#5 (read64Mem s.mem (s.reg 2#5)) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x6082#16 hw16 hrvc inst5 (dec5 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 18) :
    ∃ m', stepScalar.run m = .ok (some inst6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst6) := by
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
    rw [hPc, read16_linked s base hi20 lo12 18 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x0141#16 : BitVec 16) = true := by decide
  let exp6 : instruction :=
    .Make_instruction_I (.ITYPE ((0x10#6 : BitVec 6).signExtend 12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported inst6).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp6) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp6]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((0x10#6 : BitVec 6).signExtend 12) 2#5 2#5 .ADDI
  dsimp only at hexec
  rw [show ((0x10#6 : BitVec 6).signExtend 12).signExtend 64 = (0x10#6 : BitVec 6).signExtend 64 from by decide] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst6 exp6 2#5
      (s.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0x0141#16 hw16 hrvc inst6 (dec6 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_7 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 24) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 22 p → canRead p 1 = true)
    (hPad22 : canRead (base + 22#64) 1 = true) (hPad23 : canRead (base + 23#64) 1 = true)
    (hCode : ∀ i < 22, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + BitVec.ofNat 64 20)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst7) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst7) := by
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
    rw [hPc, read16_linked s base hi20 lo12 20 (by decide) hCode]; simp [linkedByte]; decide
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let exp7 : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported inst7).run (setNextPC m (cpuAdvance s 2).pc) =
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
    retire_jump_expanded m s hAgree hBoard 2 inst7 exp7 (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) (fun _ => hSpan4) 0x8082#16 hw16 hrvc inst7 (dec7 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

/-! ## Callee Execution Determinism & `SailWalk` Embedding -/

private theorem callee_step_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 0)
    (hWin0 : RAMWindow (s.reg 10#5) 1) (hCan0 : canReadSpan canRead (s.reg 10#5) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some cInst0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s cInst0) := by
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
    rw [hPc, read32_callee s base 0 (by decide) hCode]; simp [CalleeBytes]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_callee s base 0 (by decide) hCode]; simp [CalleeBytes]; decide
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
    retire_gpr m s hAgree hBoard 4 cInst0 12#5 ((s.mem (s.reg 10#5)).zeroExtend 64) hex'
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
    0x00054603#32 hw32 hnrvc cInst0 (cDec0 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem callee_step_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m', stepScalar.run m = .ok (some cInst1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s cInst1) := by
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
    rw [hPc, read16_callee s base 4 (by decide) hCode]; simp [CalleeBytes]; decide
  have hrvc : isRVC (0x1679#16 : BitVec 16) = true := by decide
  let exp1 : instruction :=
    .Make_instruction_I (.ITYPE ((0x3e#6 : BitVec 6).signExtend 12, .Regidx 12#5, .Regidx 12#5, .ADDI))
  have hexpand : (executeSupported cInst1).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp1) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp1]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((0x3e#6 : BitVec 6).signExtend 12) 12#5 12#5 .ADDI
  dsimp only at hexec
  rw [show ((0x3e#6 : BitVec 6).signExtend 12).signExtend 64 = (0x3e#6 : BitVec 6).signExtend 64 from by decide] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 cInst1 exp1 12#5
      (s.reg 12#5 + (0x3e#6 : BitVec 6).signExtend 64) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x1679#16 hw16 hrvc cInst1 (cDec1 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem callee_step_2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m', stepScalar.run m = .ok (some cInst2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s cInst2) := by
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
    rw [hPc, read32_callee s base 6 (by decide) hCode]; simp [CalleeBytes]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_callee s base 6 (by decide) hCode]; simp [CalleeBytes]; decide
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _)
    1#12 12#5 12#5 .SLTIU
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 cInst2 12#5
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
    0x00163613#32 hw32 hnrvc cInst2 (cDec2 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem callee_step_3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 10)
    (hWin : RAMWindow (s.reg 11#5) 8) (hAlign : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some cInst3) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s cInst3) := by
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
    rw [hPc, read16_callee s base 10 (by decide) hCode]; simp [CalleeBytes]; decide
  have hrvc : isRVC (0xe190#16 : BitVec 16) = true := by decide
  let exp3 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8))
  have hexpand : (executeSupported cInst3).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp3) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp3]; rfl
  have ha0 : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 11#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 cInst3 12#5 11#5 0#12
      (by rwa [ha0]) (by rwa [ha0]) hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0xe190#16 hw16 hrvc cInst3 (cDec3 m hBoard) hret
  have hagree'' : StateAgrees canRead m'
      (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s cInst3) := by
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp
    rw [hagree'.ram p hp]
    dsimp only [Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep,
      Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.store64Mem]
    rw [ha0]; rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem callee_step_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 12) :
    ∃ m', stepScalar.run m = .ok (some cInst4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s cInst4) := by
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
    rw [hPc, read16_callee s base 12 (by decide) hCode]; simp [CalleeBytes]; decide
  have hrvc : isRVC (0x4501#16 : BitVec 16) = true := by decide
  let exp4 : instruction := .Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported cInst4).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp4) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp4]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((0#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
  dsimp only at hexec
  rw [show s.reg 0#5 = 0#64 from rfl] at hexec
  rw [show 0#64 + ((0#6 : BitVec 6).signExtend 12).signExtend 64 = (0#6 : BitVec 6).signExtend 64 from by decide] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 cInst4 exp4 10#5 ((0#6 : BitVec 6).signExtend 64) hexpand
      (by simpa [exp4, show zreg = .Regidx 0#5 from rfl] using hexec)
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x4501#16 hw16 hrvc cInst4 (cDec4 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem callee_step_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 16) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 16 p → canRead p 1 = true)
    (hCode : ∀ i < 16, s.mem (base + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 14)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some cInst5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s cInst5) := by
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
    rw [hPc, read16_callee s base 14 (by decide) hCode]; simp [CalleeBytes]; decide
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let exp5 : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported cInst5).run (setNextPC m (cpuAdvance s 2).pc) =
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
    retire_jump_expanded m s hAgree hBoard 2 cInst5 exp5 (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0x8082#16 hw16 hrvc cInst5 (cDec5 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem callee_SailWalk_unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.SailWalk canRead m s m₂' s₂' evs₂) :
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
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, congrArg (_ :: ·) hevs⟩

private theorem cpuStep_eq_callee {s : CPU} {i : instruction}
    (h1 : i = cInst0 ∨ i = cInst1 ∨ i = cInst2 ∨ i = cInst3 ∨ i = cInst4 ∨ i = cInst5) :
    cpuStep s i =
      Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s i := by
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem mkEvent_eq_callee {s : CPU} {i : instruction}
    (h1 : i = cInst0 ∨ i = cInst1 ∨ i = cInst2 ∨ i = cInst3 ∨ i = cInst4 ∨ i = cInst5) :
    mkEvent s i =
      ⟨s.pc, s.reg 2#5,
        Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.dataAccessesAt s i,
        none⟩ := by
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## Full Composition & `equal` Theorem -/

private theorem eval_caller_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e) (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (_hEnt : spec.entry m a) :
    ∃ calleeBase hi20 lo12 m1 m2 m3 m4 m5 s1 s2 s3 s4 s5,
      e.textBytes = bytes0.size ∧
      e.entryOffset = 0 ∧
      (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
      e.execRun = SailDWalk e.canRead 0 ∧
      e.calleeName calleeBase = "lantern_is_compounding_withdrawal_credential" ∧
      True ∧
      RAMWindow e.base 24 ∧
      e.base.toNat % 4 = 0 ∧
      e.canRead (e.base + 22#64) 1 = true ∧
      e.canRead (e.base + 23#64) 1 = true ∧
      (∀ p, Within e.base.toNat 22 p → e.canRead p 1 = true) ∧
      RAMWindow calleeBase 16 ∧
      calleeBase.toNat % 4 = 0 ∧
      (∀ p, Within calleeBase.toNat 16 p →
        e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
      (0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000) ∧
      (e.base.toNat + 24 ≤ 2 ^ 64) ∧
      (calleeBase.toNat + 16 ≤ 2 ^ 64) ∧
      stepScalar.run e.sail = .ok (some inst0) m1 ∧
      stepScalar.run m1 = .ok (some inst1) m2 ∧
      stepScalar.run m2 = .ok (some inst2) m3 ∧
      stepScalar.run m3 = .ok (some (inst3 hi20)) m4 ∧
      stepScalar.run m4 = .ok (some (inst4 lo12)) m5 ∧
      StateAgrees e.canRead m1 s1 ∧
      StateAgrees e.canRead m2 s2 ∧
      StateAgrees e.canRead m3 s3 ∧
      StateAgrees e.canRead m4 s4 ∧
      StateAgrees e.canRead m5 s5 ∧
      ScalarBoard m5 ∧
      s5.pc = calleeBase ∧
      s5.reg 1#5 = e.base + BitVec.ofNat 64 16 ∧
      s5.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      s5.reg 10#5 = addr (a.validator + 48) ∧
      s5.reg 11#5 = addr a.out ∧
      s1.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      s2.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      s3.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      s4.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      (s1.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 16 ∧
      RAMWindow (s1.reg 2#5) 8 ∧
      (s1.reg 2#5).toNat % 8 = 0 ∧
      (∀ j < 8, stack e (s1.reg 2#5 + BitVec.ofNat 64 j)) ∧
      (∀ j < 8, s5.mem (s1.reg 2#5 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8) ∧
      (∀ i < 16, s5.mem (calleeBase + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec) ∧
      (∀ i < 22, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i) ∧
      (∀ p, ¬stack e p → s5.mem p = m p) ∧
      s4.reg 1#5 + lo12.signExtend 64 = calleeBase ∧
      (s4.reg 1#5 + lo12.signExtend 64).toNat % 2 = 0 ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      s1 = cpuStep e.cpu inst0 ∧ s2 = cpuStep s1 inst1 ∧ s3 = cpuStep s2 inst2 ∧
      s4 = cpuStep s3 (inst3 hi20) ∧ s5 = cpuStep s4 (inst4 lo12) := by
  rcases hfix with
    ⟨hText, hEntryOff, hBoardEq, hViewEq, hImgReadEq, hCR, hExecEq,
     calleeBase, hi20, lo12, _hRelocs, hCalleeName, hRelocTarget, hPlacedEq,
     hCWin, hCAlign, hCProps, hCBytes⟩
  have hBoard0 : ScalarBoard e.sail := hBoardEq ▸ hadmBase.board
  have hAgree0 : StateAgrees e.canRead e.sail e.cpu := hViewEq ▸ hadmBase.view
  have hPlaced0 : RAMWindow e.base 24 := (hPlacedEq ▸ hadmBase.placed).1
  have hBase4 : e.base.toNat % 4 = 0 := (hPlacedEq ▸ hadmBase.placed).2.1
  have hPad22 : e.canRead (e.base + 22#64) 1 = true := (hPlacedEq ▸ hadmBase.placed).2.2.1
  have hPad23 : e.canRead (e.base + 23#64) 1 = true := (hPlacedEq ▸ hadmBase.placed).2.2.2.1
  have hCode0 : ∀ i < 22, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i :=
    (hPlacedEq ▸ hadmBase.placed).2.2.2.2
  have hBytesLen : bytes0.size = 22 := rfl
  have hImgRead0 : ∀ p, Within e.base.toNat 22 p → e.canRead p 1 = true := by
    intro p hp; exact (hImgReadEq ▸ hadmBase.imageRead) p (by simpa [image, hText, hBytesLen] using hp)
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    simpa [hEntryOff] using hadmBase.pc
  have hA0 : e.cpu.reg 10#5 = addr a.validator := by
    have h := hadmBase.argRegs 0 (by simp [argsList])
    simpa [argsList, addr] using h
  have hA1 : e.cpu.reg 11#5 = addr a.out := by
    have h := hadmBase.argRegs 1 (by simp [argsList])
    simpa [argsList, addr] using h
  have hStackBound : e.bound = 16 := by simpa [spec] using hadmBase.stackBound
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := hadmBase.spAligned
  have hSpRange : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    simpa [spec] using hadmBase.stackRAM
  have hNoWrapBase : e.base.toNat + 24 ≤ 2 ^ 64 := hPlaced0.noWrap
  have hNoWrapC : calleeBase.toNat + 16 ≤ 2 ^ 64 := hCWin.noWrap
  -- Step 0: c.addi sp, -16
  obtain ⟨m1, hs0, hBoard1, hAgree1⟩ :=
    step_0 e.sail e.cpu e.base hi20 lo12 hBoard0 hAgree0 hPlaced0 hBase4 hImgRead0 hCode0 hPc0
  let s1 := cpuStep e.cpu inst0
  have hs1_def : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (0x30#6 : BitVec 6).signExtend 64) := rfl
  have hPc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hPc0, BitVec.add_zero]
  have hSp1_eq : s1.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs1_def, cpuPut_reg]
    simp only [↓reduceIte]
    rw [BitVec.sub_eq_add_neg, show (0x30#6 : BitVec 6).signExtend 64 = (-16#64 : BitVec 64) from by decide]
    rfl
  have hSp1_nat : (s1.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 16 := by
    have hle : (16#64 : BitVec 64) ≤ e.cpu.reg 2#5 :=
      BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [hSp1_eq, BitVec.toNat_sub_of_le hle]
    rfl
  have hSp1_win : RAMWindow (s1.reg 2#5) 8 := by
    unfold RAMWindow; refine ⟨?_, ?_⟩ <;> rw [hSp1_nat] <;> omega
  have hSp1_align : (s1.reg 2#5).toNat % 8 = 0 := by
    rw [hSp1_nat]; omega
  have hSp1_stack : ∀ j < 8, stack e (s1.reg 2#5 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack
    have hsp1_le : (s1.reg 2#5).toNat ≤ 0x100000000 := by rw [hSp1_nat]; omega
    have hnat : (s1.reg 2#5 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 16 + j := by
      rw [BitVec.toNat_add, hSp1_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat - 16 + j < 2 ^ 64)]
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [hnat, hr2, hStackBound]; omega
  have hCode1 : ∀ i < 22, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := by
    intro i hi; rw [hs1_def, cpuPut_mem, cpuAdvance_mem]; exact hCode0 i hi
  -- Step 1: c.sdsp ra, 0(sp)
  obtain ⟨m2, hs1, hBoard2, hAgree2⟩ :=
    step_1 m1 s1 e.base hi20 lo12 hBoard1 hAgree1 hPlaced0 hBase4 hImgRead0 hCode1 hPc1 hSp1_win hSp1_align
  let s2 := cpuStep s1 inst1
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5) (s1.reg 1#5) } := rfl
  have hPc2 : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_def]; simp only [cpuAdvance, hPc1]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 2 + BitVec.ofNat 64 2 = BitVec.ofNat 64 4 from by decide]
  have hCode2 : ∀ i < 22, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := by
    intro i hi
    have hnot : ¬Within (s1.reg 2#5).toNat 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      have hst : stack e (e.base + BitVec.ofNat 64 i) := by
        unfold stack
        have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
        rw [hr2, hStackBound]; unfold Within at hw; rw [hSp1_nat] at hw; omega
      exact (hadmBase.stackApart _ hst).1 (by
        unfold image Within
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hnat, hText]; omega)
    rw [hs2_def]; dsimp only
    rw [store64Mem_outside s1.mem (s1.reg 2#5) (s1.reg 1#5) hSp1_win.noWrap _ hnot]
    exact hCode1 i hi
  -- Step 2: addi a0, a0, 48
  obtain ⟨m3, hs2, hBoard3, hAgree3⟩ :=
    step_2 m2 s2 e.base hi20 lo12 hBoard2 hAgree2 hPlaced0 hBase4 hImgRead0 hCode2 hPc2
  let s3 := cpuStep s2 inst2
  have hs3_def : s3 = cpuPut (cpuAdvance s2 4) 10#5 (s2.reg 10#5 + (0x030#12 : BitVec 12).signExtend 64) := rfl
  have hPc3 : s3.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs3_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc2, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = BitVec.ofNat 64 8 from by decide]
  have hCode3 : ∀ i < 22, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := by
    intro i hi; rw [hs3_def, cpuPut_mem, cpuAdvance_mem]; exact hCode2 i hi
  -- Step 3: auipc ra, hi20
  obtain ⟨m4, hs3, hBoard4, hAgree4⟩ :=
    step_3 m3 s3 e.base hi20 lo12 hBoard3 hAgree3 hPlaced0 hBase4 hImgRead0 hCode3 hPc3
  let s4 := cpuStep s3 (inst3 hi20)
  have hs4_def : s4 = cpuPut (cpuAdvance s3 4) 1#5 (s3.pc + (hi20 +++ 0#12).signExtend 64) := rfl
  have hPc4 : s4.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs4_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc3, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofNat 64 4 = BitVec.ofNat 64 12 from by decide]
  have hCode4 : ∀ i < 22, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := by
    intro i hi; rw [hs4_def, cpuPut_mem, cpuAdvance_mem]; exact hCode3 i hi
  have hRa4 : s4.reg 1#5 = e.base + 8#64 + (hi20.signExtend 64 <<< 12) := by
    rw [hs4_def, cpuPut_reg]
    simp only [↓reduceIte, hPc3, signExtend_auipc_shift]
    rfl
  have hTarget4 : s4.reg 1#5 + lo12.signExtend 64 = calleeBase := by
    rw [hRa4]; exact hRelocTarget
  have hTarget4Mod : (s4.reg 1#5 + lo12.signExtend 64).toNat % 2 = 0 := by
    rw [hTarget4]; omega
  -- Step 4: jalr ra, lo12(ra)
  obtain ⟨m5, hs4, hBoard5, hAgree5⟩ :=
    step_4 m4 s4 e.base hi20 lo12 hBoard4 hAgree4 hPlaced0 hBase4 hImgRead0 hCode4 hPc4 hTarget4Mod
  let s5 := cpuStep s4 (inst4 lo12)
  have hs5_def : s5 = { cpuPut s4 1#5 (cpuAdvance s4 4).pc with
      pc := Sail.BitVec.update (s4.reg 1#5 + lo12.signExtend 64) 0 0#1 } := rfl
  have hPc5 : s5.pc = calleeBase := by
    rw [hs5_def]; dsimp only
    rw [sail_update_even _ hTarget4Mod, hTarget4]
  have hRa5 : s5.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
    rw [hs5_def, cpu_with_pc_reg, cpuPut_reg]
    simp (config := {decide := true}) only [↓reduceIte, cpuAdvance, hPc4]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 12 + BitVec.ofNat 64 4 = BitVec.ofNat 64 16 from by decide]
  have hSp2_eq : s2.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by rw [hs2_def]; exact hSp1_eq
  have hSp3_eq : s3.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp2_eq
  have hSp4_eq : s4.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp3_eq
  have hSp5 : s5.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hs5_def, cpu_with_pc_reg, cpuPut_reg]
    simp (config := {decide := true}) only [↓reduceIte]; exact hSp4_eq
  have hA0_5 : s5.reg 10#5 = addr (a.validator + 48) := by
    have hs1_10 : s1.reg 10#5 = addr a.validator := by
      rw [hs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0
    have hs2_10 : s2.reg 10#5 = addr a.validator := by rw [hs2_def]; exact hs1_10
    have hs3_10 : s3.reg 10#5 = addr (a.validator + 48) := by
      rw [hs3_def, cpuPut_reg]
      simp only [↓reduceIte]
      rw [hs2_10, show (0x030#12 : BitVec 12).signExtend 64 = 48#64 from by decide, addr]
      change BitVec.ofNat 64 a.validator + BitVec.ofNat 64 48 = BitVec.ofNat 64 (a.validator + 48)
      rw [← BitVec.ofNat_add]
    have hs4_10 : s4.reg 10#5 = addr (a.validator + 48) := by
      rw [hs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs3_10
    rw [hs5_def, cpu_with_pc_reg, cpuPut_reg]
    simp (config := {decide := true}) only [↓reduceIte]; exact hs4_10
  have hA1_5 : s5.reg 11#5 = addr a.out := by
    have hs1_11 : s1.reg 11#5 = addr a.out := by
      rw [hs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1
    have hs2_11 : s2.reg 11#5 = addr a.out := by rw [hs2_def]; exact hs1_11
    have hs3_11 : s3.reg 11#5 = addr a.out := by
      rw [hs3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs2_11
    have hs4_11 : s4.reg 11#5 = addr a.out := by
      rw [hs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs3_11
    rw [hs5_def, cpu_with_pc_reg, cpuPut_reg]
    simp (config := {decide := true}) only [↓reduceIte]; exact hs4_11
  have hMem5_stack : ∀ j < 8, s5.mem (s1.reg 2#5 + BitVec.ofNat 64 j) =
      (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
    intro j hj
    have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]
    have hs2_mem : s2.mem (s1.reg 2#5 + BitVec.ofNat 64 j) =
        (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
      rw [hs2_def]; dsimp only
      rw [← hs1_1]
      exact store64Mem_byte s1.mem (s1.reg 2#5) (s1.reg 1#5) hSp1_win.noWrap j hj
    have h345 : s5.mem = s2.mem := by
      rw [hs5_def, cpu_with_pc_mem, cpuPut_mem, hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_def, cpuPut_mem, cpuAdvance_mem]
    rw [h345]; exact hs2_mem
  have hMem5_callee : ∀ i < 16, s5.mem (calleeBase + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec := by
    intro i hi
    have hwithin : Within calleeBase.toNat 16 (calleeBase + BitVec.ofNat 64 i) := by
      unfold Within
      have hnat : (calleeBase + BitVec.ofNat 64 i).toNat = calleeBase.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat]; omega
    have hns : ¬stack e (calleeBase + BitVec.ofNat 64 i) := (hCProps _ hwithin).2.1
    have hnot : ¬Within (s1.reg 2#5).toNat 8 (calleeBase + BitVec.ofNat 64 i) := by
      intro hw; apply hns
      unfold stack
      have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
      rw [hr2, hStackBound]; unfold Within at hw; rw [hSp1_nat] at hw; omega
    have h345 : s5.mem = s2.mem := by
      rw [hs5_def, cpu_with_pc_mem, cpuPut_mem, hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_def, cpuPut_mem, cpuAdvance_mem]
    rw [h345, hs2_def]; dsimp only
    rw [store64Mem_outside s1.mem (s1.reg 2#5) (s1.reg 1#5) hSp1_win.noWrap _ hnot, hs1_def, cpuPut_mem]
    exact hCBytes i hi
  have hMem5_caller : ∀ i < 22, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := hCode4
  have hMem5_outside_stack : ∀ p, ¬stack e p → s5.mem p = m p := by
    intro p hns
    have hnot : ¬Within (s1.reg 2#5).toNat 8 p := by
      intro hw; apply hns
      unfold stack
      have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
      rw [hr2, hStackBound]; unfold Within at hw; rw [hSp1_nat] at hw; omega
    have h345 : s5.mem = s2.mem := by
      rw [hs5_def, cpu_with_pc_mem, cpuPut_mem, hs4_def, cpuPut_mem, cpuAdvance_mem, hs3_def, cpuPut_mem, cpuAdvance_mem]
    rw [h345, hs2_def]; dsimp only
    rw [store64Mem_outside s1.mem (s1.reg 2#5) (s1.reg 1#5) hSp1_win.noWrap p hnot, hs1_def, cpuPut_mem]
    exact hadmBase.memory p
  have hPres5 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    rcases (by simpa [lp64dPreservedRegs] using hr :
      r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
      r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne2
    all_goals
      rw [hs5_def, cpu_with_pc_reg, cpuPut_reg]
      simp (config := {decide := true}) only [↓reduceIte]
      rw [hs4_def, cpuPut_reg, cpuAdvance_reg]
      simp (config := {decide := true}) only [↓reduceIte]
      rw [hs3_def, cpuPut_reg, cpuAdvance_reg]
      simp (config := {decide := true}) only [↓reduceIte]
      rw [hs2_def, cpu_with_mem_reg, cpuAdvance_reg, hs1_def, cpuPut_reg, cpuAdvance_reg]
      simp (config := {decide := true}) only [↓reduceIte]
  exact ⟨calleeBase, hi20, lo12, m1, m2, m3, m4, m5, s1, s2, s3, s4, s5,
    hText, hEntryOff, hCR, hExecEq, hCalleeName, trivial,
    hPlaced0, hBase4, hPad22, hPad23, hImgRead0, hCWin, hCAlign, hCProps,
    hSpRange, hNoWrapBase, hNoWrapC,
    hs0, hs1, hs2, hs3, hs4, hAgree1, hAgree2, hAgree3, hAgree4, hAgree5, hBoard5,
    hPc5, hRa5, hSp5, hA0_5, hA1_5,
    hSp1_eq, hSp2_eq, hSp3_eq, hSp4_eq,
    hSp1_nat, hSp1_win, hSp1_align, hSp1_stack,
    hMem5_stack, hMem5_callee, hMem5_caller, hMem5_outside_stack,
    hTarget4, hTarget4Mod, hPres5, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_callee_phase (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (calleeBase : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (m5 : SailMachine) (s1 s5 : CPU)
    (hText : e.textBytes = bytes0.size)
    (hBase4 : e.base.toNat % 4 = 0)
    (hCR : ∀ a, e.canRead a 1 = true → RAMWindow a 1)
    (hCWin : RAMWindow calleeBase 16) (hCAlign : calleeBase.toNat % 4 = 0)
    (hCProps : ∀ p, Within calleeBase.toNat 16 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hSpRange : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (hNoWrapBase : e.base.toNat + 24 ≤ 2 ^ 64)
    (hNoWrapC : calleeBase.toNat + 16 ≤ 2 ^ 64)
    (hBoard5 : ScalarBoard m5) (hAgree5 : StateAgrees e.canRead m5 s5)
    (hPc5 : s5.pc = calleeBase)
    (hRa5 : s5.reg 1#5 = e.base + BitVec.ofNat 64 16)
    (hSp5 : s5.reg 2#5 = e.cpu.reg 2#5 - 16#64)
    (hA0_5 : s5.reg 10#5 = addr (a.validator + 48))
    (hA1_5 : s5.reg 11#5 = addr a.out)
    (hSp1_eq : s1.reg 2#5 = e.cpu.reg 2#5 - 16#64)
    (hSp1_nat : (s1.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 16)
    (hSp1_stack : ∀ j < 8, stack e (s1.reg 2#5 + BitVec.ofNat 64 j))
    (hMem5_stack : ∀ j < 8, s5.mem (s1.reg 2#5 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8)
    (hMem5_callee : ∀ i < 16, s5.mem (calleeBase + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec)
    (hMem5_caller : ∀ i < 22, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hMem5_outside_stack : ∀ p, ¬stack e p → s5.mem p = m p) :
    ∃ mc1 mc2 mc3 mc4 mc5 mc6 cs1 cs2 cs3 cs4 cs5,
      ∃ (fCallee : Lantern.RISCV64.lantern_is_compounding_withdrawal_credential.machine.Final)
        (evsC : List Event),
      stepScalar.run m5 = .ok (some cInst0) mc1 ∧
      stepScalar.run mc1 = .ok (some cInst1) mc2 ∧
      stepScalar.run mc2 = .ok (some cInst2) mc3 ∧
      stepScalar.run mc3 = .ok (some cInst3) mc4 ∧
      stepScalar.run mc4 = .ok (some cInst4) mc5 ∧
      stepScalar.run mc5 = .ok (some cInst5) mc6 ∧
      StateAgrees e.canRead mc1 cs1 ∧
      StateAgrees e.canRead mc2 cs2 ∧
      StateAgrees e.canRead mc3 cs3 ∧
      StateAgrees e.canRead mc4 cs4 ∧
      StateAgrees e.canRead mc5 cs5 ∧
      StateAgrees e.canRead mc6 fCallee.cpu ∧
      fCallee.sail = mc6 ∧
      evsC = [mkEvent s5 cInst0, mkEvent cs1 cInst1, mkEvent cs2 cInst2,
              mkEvent cs3 cInst3, mkEvent cs4 cInst4, mkEvent cs5 cInst5] ∧
      ScalarBoard fCallee.sail ∧
      StateAgrees e.canRead fCallee.sail fCallee.cpu ∧
      fCallee.cpu.pc = e.base + BitVec.ofNat 64 16 ∧
      fCallee.cpu.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      fCallee.cpu.reg 2#5 = s1.reg 2#5 ∧
      cs1.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      cs2.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      cs3.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      cs4.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      cs5.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      cs3.reg 11#5 = addr a.out ∧
      (∀ j < 8, fCallee.cpu.mem (s1.reg 2#5 + BitVec.ofNat 64 j) =
        (e.cpu.reg 1#5).extractLsb' (8 * j) 8) ∧
      (∀ i < 22, fCallee.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i) ∧
      (∀ r ∈ lp64dPreservedRegs, fCallee.cpu.reg (BitVec.ofNat 5 r) = s5.reg (BitVec.ofNat 5 r)) ∧
      fCallee.cpu.reg 10#5 = (Status.OK : Addr) ∧
      HoldsU64 fCallee.cpu.mem a.out (if hasCompoundingBool m a then 1 else 0) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → fCallee.cpu.mem p = m p) ∧
      cs1 = cpuStep s5 cInst0 ∧ cs2 = cpuStep cs1 cInst1 ∧ cs3 = cpuStep cs2 cInst2 ∧
      cs4 = cpuStep cs3 cInst3 ∧ cs5 = cpuStep cs4 cInst4 ∧ fCallee.cpu = cpuStep cs5 cInst5 := by
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := hadmBase.spAligned
  have hBytesLen : bytes0.size = 22 := rfl
  let aCallee : IsCompoundingWithdrawalCredential.Args := ⟨a.validator + 48, a.out⟩
  have hEntCallee : IsCompoundingWithdrawalCredential.entry s5.mem aCallee := by
    unfold IsCompoundingWithdrawalCredential.entry aCallee
    dsimp only
    rcases hEnt with ⟨_hv8, hvFit, ho8, hoFit, hApart⟩
    unfold Fits at hvFit hoFit ⊢
    unfold Apart at hApart ⊢
    refine ⟨by omega, by omega, ho8, hoFit, by omega⟩
  let eCallee : Contract.Env :=
    { sail := m5
      cpu := s5
      base := calleeBase
      textBytes := CalleeBytes.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees e.canRead m5 s5
      board := ScalarBoard m5
      placed := RAMWindow calleeBase 16 ∧ calleeBase.toNat % 4 = 0 ∧
        ∀ i < 16, s5.mem (calleeBase + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec
      imageRead := ∀ p, Within calleeBase.toNat 16 p → e.canRead p 1 = true
      canRead := e.canRead
      canWrite := e.canWrite
      execRun := Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.SailWalk e.canRead }
  have hFixCallee : Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.fixEnv eCallee := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, hCR, rfl⟩
    have hImgEq : (∀ p, Within calleeBase.toNat 16 p → e.canRead p 1 = true) =
        (∀ p, image eCallee p → e.canRead p 1 = true) := by
      simp [image, eCallee]; rfl
    exact hImgEq
  have hAdmCallee : Admissible
      (IsCompoundingWithdrawalCredential.argsList aCallee)
      (IsCompoundingWithdrawalCredential.spec.stackBound .riscv64 s5.mem aCallee)
      (IsCompoundingWithdrawalCredential.spec.readable s5.mem aCallee)
      (IsCompoundingWithdrawalCredential.spec.writable s5.mem aCallee)
      eCallee s5.mem := by
    refine ⟨hBoard5, hAgree5, ⟨hCWin, hCAlign, hMem5_callee⟩, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; exact (hCProps p hp).1
    · change s5.pc = calleeBase + BitVec.ofNat 64 0
      simpa [BitVec.add_zero] using hPc5
    · simp [IsCompoundingWithdrawalCredential.argsList]
    · intro i hi
      simp only [IsCompoundingWithdrawalCredential.argsList, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simpa [IsCompoundingWithdrawalCredential.argsList, aCallee] using hA0_5
      · simpa [IsCompoundingWithdrawalCredential.argsList, aCallee] using hA1_5
    · intro x hx
      rcases hEntCallee with ⟨_, hvF, _, hoF, _⟩
      unfold Fits at hvF hoF
      simp only [IsCompoundingWithdrawalCredential.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · change (s5.reg 2#5).toNat % 16 = 0
      rw [hSp5, ← hSp1_eq, hSp1_nat]; omega
    · change 0x80000000 + 0 ≤ (s5.reg 2#5).toNat ∧ (s5.reg 2#5).toNat ≤ 0x100000000
      rw [hSp5, ← hSp1_eq, hSp1_nat]; omega
    · change (s5.reg 1#5).toNat % 2 = 0
      rw [hRa5]
      have : (e.base + BitVec.ofNat 64 16).toNat = e.base.toNat + 16 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this]; omega
    · intro p hp
      unfold stack at hp; simp [eCallee] at hp; omega
    · intro p hw him
      have hw0 : spec.writable m a p := hw
      have hwp := hadmBase.writePerm p hw0
      exact (hCProps p him).2.2.2 hwp.2
    · intro p hp
      unfold stack at hp; simp [eCallee] at hp; omega
    · intro p hp
      apply hadmBase.readPerm p
      change Within a.validator 128 p
      change Within (a.validator + 48) 32 p at hp
      unfold Within at hp ⊢
      omega
    · intro p hp
      exact hadmBase.writePerm p hp
  obtain ⟨⟨fCallee, rCallee, hExecC⟩, hUniqueC⟩ :=
    Lantern.RISCV64.lantern_is_compounding_withdrawal_credential.equal
      eCallee s5.mem aCallee hEntCallee ⟨hFixCallee, hAdmCallee⟩
  obtain ⟨hMatchC, hRetC⟩ := hUniqueC fCallee rCallee hExecC
  rcases hExecC with ⟨evsC, hWalkC, hrCallee⟩
  subst hrCallee
  have hCImgRead : ∀ p, Within calleeBase.toNat 16 p → e.canRead p 1 = true :=
    fun p hp => (hCProps p hp).1
  have hCWin0 : RAMWindow (s5.reg 10#5) 1 := by
    rw [hA0_5]
    exact hCR _ (hadmBase.readPerm _ (by
      change Within a.validator 128 (addr (a.validator + 48))
      unfold Within
      have hnat : (addr (a.validator + 48)).toNat = a.validator + 48 := by
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change entry m a at hEnt; unfold entry Fits at hEnt; omega)]
      rw [hnat]; omega))
  have hCCan0 : canReadSpan e.canRead (s5.reg 10#5) 1 = true := by
    rw [hA0_5]
    apply canReadSpan_of; intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [BitVec.add_zero] using hadmBase.readPerm _ (by
      change Within a.validator 128 (addr (a.validator + 48))
      unfold Within
      have hnat : (addr (a.validator + 48)).toNat = a.validator + 48 := by
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change entry m a at hEnt; unfold entry Fits at hEnt; omega)]
      rw [hnat]; omega)
  obtain ⟨mc1, hcs0, hCBoard1, hCAgree1⟩ :=
    callee_step_0 m5 s5 calleeBase hBoard5 hAgree5 hCWin hCAlign hCImgRead hMem5_callee
      (by simpa [BitVec.add_zero] using hPc5) hCWin0 hCCan0
  let cs1 := Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep s5 cInst0
  have hcs1_def : cs1 = cpuPut (cpuAdvance s5 4) 12#5 ((s5.mem (s5.reg 10#5)).zeroExtend 64) := rfl
  have hCPc1 : cs1.pc = calleeBase + BitVec.ofNat 64 4 := by
    rw [hcs1_def]; simp [cpuPut, writeRegCpu, cpuAdvance, hPc5]
  have hCMem1 : ∀ i < 16, cs1.mem (calleeBase + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec :=
    fun i hi => by rw [hcs1_def, cpuPut_mem, cpuAdvance_mem]; exact hMem5_callee i hi
  obtain ⟨mc2, hcs1, hCBoard2, hCAgree2⟩ :=
    callee_step_1 mc1 cs1 calleeBase hCBoard1 hCAgree1 hCWin hCAlign hCImgRead hCMem1 hCPc1
  let cs2 := Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs1 cInst1
  have hcs2_def : cs2 = cpuPut (cpuAdvance cs1 2) 12#5 (cs1.reg 12#5 + (0x3e#6 : BitVec 6).signExtend 64) := rfl
  have hCPc2 : cs2.pc = calleeBase + BitVec.ofNat 64 6 := by
    rw [hcs2_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc1, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 4 + BitVec.ofNat 64 2 = BitVec.ofNat 64 6 from by decide]
  have hCMem2 : ∀ i < 16, cs2.mem (calleeBase + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec :=
    fun i hi => by rw [hcs2_def, cpuPut_mem, cpuAdvance_mem]; exact hCMem1 i hi
  obtain ⟨mc3, hcs2, hCBoard3, hCAgree3⟩ :=
    callee_step_2 mc2 cs2 calleeBase hCBoard2 hCAgree2 hCWin hCAlign hCImgRead hCMem2 hCPc2
  let cs3 := Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs2 cInst2
  have hcs3_def : cs3 = cpuPut (cpuAdvance cs2 4) 12#5
      (if (cs2.reg 12#5).toNat < ((1#12 : BitVec 12).signExtend 64).toNat then 1#64 else 0#64) := rfl
  have hCPc3 : cs3.pc = calleeBase + BitVec.ofNat 64 10 := by
    rw [hcs3_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc2, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 6 + BitVec.ofNat 64 4 = BitVec.ofNat 64 10 from by decide]
  have hCMem3 : ∀ i < 16, cs3.mem (calleeBase + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec :=
    fun i hi => by rw [hcs3_def, cpuPut_mem, cpuAdvance_mem]; exact hCMem2 i hi
  have hCA1_3 : cs3.reg 11#5 = addr a.out := by
    have h1 : cs1.reg 11#5 = addr a.out := by
      rw [hcs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1_5
    have h2 : cs2.reg 11#5 = addr a.out := by
      rw [hcs2_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h1
    rw [hcs3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h2
  have hCWin3 : RAMWindow (cs3.reg 11#5) 8 := by
    rw [hCA1_3]
    apply ramWindow_of_canRead8 e.canRead hCR hEnt.2.2.2.1
    intro j hj
    exact (hadmBase.writePerm _ (addr_within_sub hEnt.2.2.2.1 (off := 0) (by omega) hj)).1
  have hCAlign3 : (cs3.reg 11#5).toNat % 8 = 0 := by
    rw [hCA1_3, addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := a.out) (b := 2 ^ 64)
        (by have hf := hEnt.2.2.2.1; unfold Fits at hf; omega)]
    exact hEnt.2.2.1
  obtain ⟨mc4, hcs3, hCBoard4, hCAgree4⟩ :=
    callee_step_3 mc3 cs3 calleeBase hCBoard3 hCAgree3 hCWin hCAlign hCImgRead hCMem3 hCPc3 hCWin3 hCAlign3
  let cs4 := Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs3 cInst3
  have hcs4_def : cs4 = { cpuAdvance cs3 2 with
      mem := Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.store64Mem
        cs3.mem (cs3.reg 11#5) (cs3.reg 12#5) } := rfl
  have hCPc4 : cs4.pc = calleeBase + BitVec.ofNat 64 12 := by
    rw [hcs4_def]; simp only [cpuAdvance, hCPc3]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 10 + BitVec.ofNat 64 2 = BitVec.ofNat 64 12 from by decide]
  have hCMem4 : ∀ i < 16, cs4.mem (calleeBase + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec := by
    intro i hi
    have hwithin : Within calleeBase.toNat 16 (calleeBase + BitVec.ofNat 64 i) := by
      unfold Within
      have hnat : (calleeBase + BitVec.ofNat 64 i).toNat = calleeBase.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat]; omega
    have hnot : ¬Within a.out 8 (calleeBase + BitVec.ofNat 64 i) := by
      intro hw
      have hwp := (hadmBase.writePerm _ hw).2
      exact (hCProps _ hwithin).2.2.2 hwp
    have hnot2 : ¬Within (cs3.reg 11#5).toNat 8 (calleeBase + BitVec.ofNat 64 i) := by
      rwa [hCA1_3, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change entry m a at hEnt; unfold entry Fits at hEnt; omega)]
    rw [hcs4_def]; dsimp only
    change store64Mem cs3.mem (cs3.reg 11#5) (cs3.reg 12#5) (calleeBase + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec
    rw [store64Mem_outside cs3.mem (cs3.reg 11#5) (cs3.reg 12#5) hCWin3.noWrap _ hnot2]
    exact hCMem3 i hi
  obtain ⟨mc5, hcs4, hCBoard5, hCAgree5⟩ :=
    callee_step_4 mc4 cs4 calleeBase hCBoard4 hCAgree4 hCWin hCAlign hCImgRead hCMem4 hCPc4
  let cs5 := Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs4 cInst4
  have hcs5_def : cs5 = cpuPut (cpuAdvance cs4 2) 10#5 ((0#6 : BitVec 6).signExtend 64) := rfl
  have hCPc5 : cs5.pc = calleeBase + BitVec.ofNat 64 14 := by
    rw [hcs5_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hCPc4, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 12 + BitVec.ofNat 64 2 = BitVec.ofNat 64 14 from by decide]
  have hCMem5 : ∀ i < 16, cs5.mem (calleeBase + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec :=
    fun i hi => by rw [hcs5_def, cpuPut_mem, cpuAdvance_mem]; exact hCMem4 i hi
  have hCRa5 : cs5.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
    have h1 : cs1.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
      rw [hcs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hRa5
    have h2 : cs2.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
      rw [hcs2_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h1
    have h3 : cs3.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
      rw [hcs3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h2
    have h4 : cs4.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
      rw [hcs4_def, cpu_with_mem_reg, cpuAdvance_reg]; exact h3
    rw [hcs5_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h4
  have hCRa5Mod : (cs5.reg 1#5).toNat % 2 = 0 := by
    rw [hCRa5, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := 16) (b := 2 ^ 64) (by omega),
      Nat.mod_eq_of_lt (a := e.base.toNat + 16) (b := 2 ^ 64) (by omega)]
    omega
  obtain ⟨mc6, hcs5, hCBoard6, hCAgree6⟩ :=
    callee_step_5 mc5 cs5 calleeBase hCBoard5 hCAgree5 hCWin hCAlign hCImgRead hCMem5 hCPc5 hCRa5Mod
  let cs6 := Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.cpuStep cs5 cInst5
  let evsC_concrete :=
    [mkEvent s5 cInst0, mkEvent cs1 cInst1, mkEvent cs2 cInst2,
     mkEvent cs3 cInst3, mkEvent cs4 cInst4, mkEvent cs5 cInst5]
  have hWalkC_concrete :
      Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.SailWalk
        e.canRead m5 s5 mc6 cs6 evsC_concrete :=
    .step (by intro h; unfold Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.inst5 at h; cases h)
      hcs0 rfl hCAgree1
      (.step (by intro h; unfold Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.inst5 at h; cases h)
        hcs1 rfl hCAgree2
        (.step (by intro h; unfold Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.inst5 at h; cases h)
          hcs2 rfl hCAgree3
          (.step (by intro h; unfold Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.inst5 at h; cases h)
            hcs3 rfl hCAgree4
            (.step (by intro h; unfold Lantern.Proofs.RISCV64.lantern_is_compounding_withdrawal_credential.inst5 at h; cases h)
              hcs4 rfl hCAgree5
              (.last rfl hcs5 rfl hCAgree6)))))
  obtain ⟨hmC_eq, hsC_eq, hevsC_eq⟩ := callee_SailWalk_unique hWalkC hWalkC_concrete
  have hBoardC : ScalarBoard fCallee.sail := hmC_eq ▸ hCBoard6
  have hAgreeC : StateAgrees e.canRead fCallee.sail fCallee.cpu := by
    rw [hmC_eq, hsC_eq]; exact hCAgree6
  have hPcC : fCallee.cpu.pc = e.base + BitVec.ofNat 64 16 := by
    have h := hRetC.1
    change fCallee.cpu.pc = s5.reg 1#5 at h
    rw [h, hRa5]
  have hSpC : fCallee.cpu.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    have h := hRetC.2 2 (by decide)
    change fCallee.cpu.reg 2#5 = s5.reg 2#5 at h
    rw [h, hSp5]
  have hSpC_eq_s1 : fCallee.cpu.reg 2#5 = s1.reg 2#5 := hSpC.trans hSp1_eq.symm
  have hcs1_sp : cs1.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hcs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp5
  have hcs2_sp : cs2.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hcs2_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hcs1_sp
  have hcs3_sp : cs3.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hcs3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hcs2_sp
  have hcs4_sp : cs4.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by rw [hcs4_def, cpu_with_mem_reg, cpuAdvance_reg]; exact hcs3_sp
  have hcs5_sp : cs5.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hcs5_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hcs4_sp
  have hMemC_stack : ∀ j < 8, fCallee.cpu.mem (s1.reg 2#5 + BitVec.ofNat 64 j) =
      (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
    intro j hj
    have hst := hSp1_stack j hj
    have hnw : ¬IsCompoundingWithdrawalCredential.writable s5.mem aCallee (s1.reg 2#5 + BitVec.ofNat 64 j) := by
      intro hw
      have hw' : spec.writable m a (s1.reg 2#5 + BitVec.ofNat 64 j) := hw
      exact (hadmBase.stackApart _ hst).2.2 hw'
    have hu := hMatchC.unchanged (s1.reg 2#5 + BitVec.ofNat 64 j) hnw
      (by simp [IsCompoundingWithdrawalCredential.spec])
      (by intro hst; change stack eCallee _ at hst; unfold stack at hst; dsimp only [eCallee] at hst; omega)
    change fCallee.cpu.mem (s1.reg 2#5 + BitVec.ofNat 64 j) = s5.mem (s1.reg 2#5 + BitVec.ofNat 64 j) at hu
    rw [hu, hMem5_stack j hj]
  have hMemC_caller : ∀ i < 22, fCallee.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := by
    intro i hi
    have hnot : ¬IsCompoundingWithdrawalCredential.writable s5.mem aCallee (e.base + BitVec.ofNat 64 i) := by
      intro hw
      have hw' : spec.writable m a (e.base + BitVec.ofNat 64 i) := hw
      apply hadmBase.dataApart _ hw'
      unfold image Within
      have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat, hText]; omega
    have hu := hMatchC.unchanged (e.base + BitVec.ofNat 64 i) hnot
      (by simp [IsCompoundingWithdrawalCredential.spec])
      (by intro hst; change stack eCallee _ at hst; unfold stack at hst; dsimp only [eCallee] at hst; omega)
    change fCallee.cpu.mem (e.base + BitVec.ofNat 64 i) = s5.mem (e.base + BitVec.ofNat 64 i) at hu
    rw [hu, hMem5_caller i hi]
  have ha0C : fCallee.cpu.reg 10#5 = (Status.OK : Addr) := by
    have h := hMatchC.result.1
    change (project eCallee fCallee.cpu evsC).status = 0 at h
    simp only [project] at h
    apply BitVec.eq_of_toNat_eq
    simpa [Status.OK] using h
  have hMemOutC : HoldsU64 fCallee.cpu.mem a.out (if hasCompoundingBool m a then 1 else 0) := by
    have hNotStack48 : ¬stack e (addr (a.validator + 48)) := by
      intro hst
      apply (hadmBase.stackApart _ hst).2.1
      change Within a.validator 128 (addr (a.validator + 48))
      unfold Within
      have hnat : (addr (a.validator + 48)).toNat = a.validator + 48 := by
        rw [addr, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (a := a.validator + 48) (b := 2 ^ 64)
            (by have hf := hEnt.2.1; unfold Fits at hf; omega)]
      rw [hnat]; omega
    have hBoolEq : hasCompoundingBool s5.mem a = hasCompoundingBool m a := by
      rw [hasCompoundingBool_eq, hasCompoundingBool_eq, hMem5_outside_stack _ hNotStack48]
    have hu2 := hMatchC.result.2
    dsimp only [IsCompoundingWithdrawalCredential.spec, IsCompoundingWithdrawalCredential.result, project, aCallee] at hu2
    rw [← hasCompoundingBool_eq_isCompounding s5.mem a, hBoolEq] at hu2
    exact hu2
  have hMemUnchC : ∀ p, ¬Within a.out 8 p → ¬stack e p → fCallee.cpu.mem p = m p := by
    intro p hnw hns
    have hnwC : ¬IsCompoundingWithdrawalCredential.writable s5.mem aCallee p := hnw
    have hu := hMatchC.unchanged p hnwC
      (by simp [IsCompoundingWithdrawalCredential.spec])
      (by intro hst; change stack eCallee _ at hst; unfold stack at hst; dsimp only [eCallee] at hst; omega)
    change fCallee.cpu.mem p = s5.mem p at hu
    rw [hu, hMem5_outside_stack p hns]
  refine ⟨mc1, mc2, mc3, mc4, mc5, mc6, cs1, cs2, cs3, cs4, cs5, fCallee, evsC,
    hcs0, hcs1, hcs2, hcs3, hcs4, hcs5,
    hCAgree1, hCAgree2, hCAgree3, hCAgree4, hCAgree5, ?_, hmC_eq, hevsC_eq,
    hBoardC, hAgreeC, hPcC, hSpC, hSpC_eq_s1,
    hcs1_sp, hcs2_sp, hcs3_sp, hcs4_sp, hcs5_sp, hCA1_3,
    hMemC_stack, hMemC_caller, ?_, ha0C, hMemOutC, hMemUnchC,
    rfl, rfl, rfl, rfl, rfl, hsC_eq⟩
  · rw [hsC_eq]; exact hCAgree6
  · intro r hr; exact hRetC.2 r hr

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e) (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ ms f evs,
      SailDWalk e.canRead 0 e.sail e.cpu ms f evs ∧
      evs.length = 14 ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 16) ∧
      (∃ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat = 16) ∧
      f.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      f.reg 10#5 = (Status.OK : Addr) ∧
      HoldsU64 f.mem a.out (if hasCompoundingBool m a then 1 else 0) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem p = m p) ∧
      dataBytes e false evs =
        (if decide (image e (addr (a.validator + 48))) then [] else [addr (a.validator + 48)]) ∧
      dataBytes e true evs = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) ∧
      calls e evs = ["lantern_is_compounding_withdrawal_credential"] := by
  obtain ⟨calleeBase, hi20, lo12, m1, m2, m3, m4, m5, s1, s2, s3, s4, s5,
    hText, _hEntryOff, hCR, _hExecEq, hCalleeName, _,
    hPlaced0, hBase4, hPad22, hPad23, hImgRead0, hCWin, hCAlign, hCProps,
    hSpRange, hNoWrapBase, hNoWrapC,
    hs0, hs1, hs2, hs3, hs4, hAgree1, hAgree2, hAgree3, hAgree4, hAgree5, hBoard5,
    hPc5, hRa5, hSp5, hA0_5, hA1_5,
    hSp1_eq, hSp2_eq, hSp3_eq, hSp4_eq,
    hSp1_nat, hSp1_win, hSp1_align, hSp1_stack,
    hMem5_stack, hMem5_callee, hMem5_caller, hMem5_outside_stack,
    hTarget4, hTarget4Mod, hPres5, hs1_step, hs2_step, hs3_step, hs4_step, hs5_step⟩ :=
    eval_caller_prefix e m a hfix hadmBase hEnt
  obtain ⟨mc1, mc2, mc3, mc4, mc5, mc6, cs1, cs2, cs3, cs4, cs5, fCallee, evsC,
    hcs0, hcs1, hcs2, hcs3, hcs4, hcs5,
    hCAgree1, hCAgree2, hCAgree3, hCAgree4, hCAgree5, hCAgree6, hmC_eq, hevsC_eq,
    hBoardC, hAgreeC, hPcC, hSpC, hSpC_eq_s1,
    hcs1_sp, hcs2_sp, hcs3_sp, hcs4_sp, hcs5_sp, hCA1_3,
    hMemC_stack, hMemC_caller, hRetC_pres, ha0C, hMemOutC, hMemUnchC,
    hcs1_step, hcs2_step, hcs3_step, hcs4_step, hcs5_step, hcs6_step⟩ :=
    eval_callee_phase e m a hadmBase hEnt calleeBase hi20 lo12 m5 s1 s5
      hText hBase4 hCR hCWin hCAlign hCProps hSpRange hNoWrapBase hNoWrapC
      hBoard5 hAgree5 hPc5 hRa5 hSp5 hA0_5 hA1_5 hSp1_eq hSp1_nat hSp1_stack
      hMem5_stack hMem5_callee hMem5_caller hMem5_outside_stack
  -- Step 5: c.ldsp ra, 0(sp)
  have hSpC_win : RAMWindow (fCallee.cpu.reg 2#5) 8 := by rw [hSpC_eq_s1]; exact hSp1_win
  have hSpC_align : (fCallee.cpu.reg 2#5).toNat % 8 = 0 := by rw [hSpC_eq_s1]; exact hSp1_align
  have hSpC_span : canReadSpan e.canRead (fCallee.cpu.reg 2#5) 8 = true := by
    rw [hSpC_eq_s1]
    apply canReadSpan_of; intro j hj
    exact (hadmBase.stackPerm _ (hSp1_stack j hj)).1
  obtain ⟨m6, hs5, hBoard6, hAgree6⟩ :=
    step_5 fCallee.sail fCallee.cpu e.base hi20 lo12 hBoardC hAgreeC hPlaced0 hBase4 hImgRead0
      hMemC_caller hPcC hSpC_win hSpC_align hSpC_span
  let s6 := cpuStep fCallee.cpu inst5
  have hs6_def : s6 = cpuPut (cpuAdvance fCallee.cpu 2) 1#5 (read64Mem fCallee.cpu.mem (fCallee.cpu.reg 2#5)) := rfl
  have hPc6 : s6.pc = e.base + BitVec.ofNat 64 18 := by
    rw [hs6_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPcC, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 16 + BitVec.ofNat 64 2 = BitVec.ofNat 64 18 from by decide]
  have hRa6 : s6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs6_def, cpuPut_reg]
    simp only [↓reduceIte, hSpC_eq_s1]
    rw [read64Mem]
    have hb : ∀ j < 8, fCallee.cpu.mem (s1.reg 2#5 + BitVec.ofNat 64 j) =
        (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := hMemC_stack
    have h0 := hb 0 (by omega); simp only [BitVec.add_zero] at h0
    have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
    have h4 := hb 4 (by omega); have h5 := hb 5 (by omega); have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    exact word64_bytes_roundtrip (e.cpu.reg 1#5)
  have hMem6_eq : s6.mem = fCallee.cpu.mem := by rw [hs6_def, cpuPut_mem, cpuAdvance_mem]
  -- Step 6: c.addi sp, 16
  obtain ⟨m7, hs6, hBoard7, hAgree7⟩ :=
    step_6 m6 s6 e.base hi20 lo12 hBoard6 hAgree6 hPlaced0 hBase4 hImgRead0
      (by intro i hi; rw [hMem6_eq]; exact hMemC_caller i hi) hPc6
  let s7 := cpuStep s6 inst6
  have hs7_def : s7 = cpuPut (cpuAdvance s6 2) 2#5 (s6.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) := rfl
  have hPc7 : s7.pc = e.base + BitVec.ofNat 64 20 := by
    rw [hs7_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc6, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 18 + BitVec.ofNat 64 2 = BitVec.ofNat 64 20 from by decide]
  have hSp7 : s7.reg 2#5 = e.cpu.reg 2#5 := by
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
      rw [hs6_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSpC
    rw [hs7_def, cpuPut_reg]
    simp only [↓reduceIte, hs6_sp,
      show (0x10#6 : BitVec 6).signExtend 64 = 16#64 from by decide]
    exact BitVec.sub_add_cancel _ _
  have hRa7 : s7.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs7_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hRa6
  have hMem7_eq : s7.mem = fCallee.cpu.mem := by rw [hs7_def, cpuPut_mem, cpuAdvance_mem, hMem6_eq]
  -- Step 7: c.jr ra
  obtain ⟨m8, hs7, hBoard8, hAgree8⟩ :=
    step_7 m7 s7 e.base hi20 lo12 hBoard7 hAgree7 hPlaced0 hBase4 hImgRead0 hPad22 hPad23
      (by intro i hi; rw [hMem7_eq]; exact hMemC_caller i hi) hPc7 (by rw [hRa7]; exact hadmBase.raEven)
  let s8 := cpuStep s7 inst7
  have hs8_def : s8 = { s7 with pc := s7.reg 1#5 } := rfl
  let evsAll :=
    [mkEvent e.cpu inst0, mkEvent s1 inst1, mkEvent s2 inst2, mkEvent s3 (inst3 hi20),
     mkEvent s4 (inst4 lo12)] ++
    evsC ++
    [mkEvent fCallee.cpu inst5, mkEvent s6 inst6, mkEvent s7 inst7]
  have hWalkAll : SailDWalk e.canRead 0 e.sail e.cpu m8 s8 evsAll := by
    have hTail : SailDWalk e.canRead 0 fCallee.sail fCallee.cpu m8 s8
        [mkEvent fCallee.cpu inst5, mkEvent s6 inst6, mkEvent s7 inst7] :=
      .step (by rfl) (by rfl) hs5 rfl hAgree6
        (.step (by rfl) (by rfl) hs6 rfl hAgree7
          (.done (by rfl) hs7 rfl hAgree8))
    have hCalleeSub : SailDWalk e.canRead 1 m5 s5 m8 s8
        (evsC ++ [mkEvent fCallee.cpu inst5, mkEvent s6 inst6, mkEvent s7 inst7]) := by
      rw [hevsC_eq]
      exact .step (by rfl) (by rfl) hcs0 hcs1_step hCAgree1
        (.step (by rfl) (by rfl) hcs1 hcs2_step hCAgree2
          (.step (by rfl) (by rfl) hcs2 hcs3_step hCAgree3
            (.step (by rfl) (by rfl) hcs3 hcs4_step hCAgree4
              (.step (by rfl) (by rfl) hcs4 hcs5_step hCAgree5
                (.ret (by rfl) hcs5 hcs6_step hCAgree6 (hmC_eq ▸ hTail))))))
    simpa [evsAll, List.cons_append] using
      SailDWalk.step (by rfl) (by rfl) hs0 hs1_step hAgree1
        (.step (by rfl) (by rfl) hs1 hs2_step hAgree2
          (.step (by rfl) (by rfl) hs2 hs3_step hAgree3
            (.step (by rfl) (by rfl) hs3 hs4_step hAgree4
              (.call (by rfl) hs4 hs5_step hAgree5 hCalleeSub))))
  refine ⟨m8, s8, evsAll, hWalkAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evsAll, hevsC_eq]
  · intro ev hev
    simp only [evsAll, hevsC_eq, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hev
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
      rw [hs6_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSpC
    have hsub16 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 16#64)).toNat ≤ 16 := by
      have hle : e.cpu.reg 2#5 - 16#64 ≤ e.cpu.reg 2#5 :=
        BitVec.le_def.mpr (by rw [← hSp1_eq, hSp1_nat]; omega)
      rw [BitVec.toNat_sub_of_le hle, ← hSp1_eq, hSp1_nat]; omega
    rcases hev with (hev | hev) | hev
    · rcases hev with rfl | rfl | rfl | rfl | rfl
      · simp [mkEvent]
      · simpa [mkEvent, hSp1_eq] using hsub16
      · simpa [mkEvent, hSp2_eq] using hsub16
      · simpa [mkEvent, hSp3_eq] using hsub16
      · simpa [mkEvent, hSp4_eq] using hsub16
    · rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [mkEvent, hSp5] using hsub16
      · simpa [mkEvent, hcs1_sp] using hsub16
      · simpa [mkEvent, hcs2_sp] using hsub16
      · simpa [mkEvent, hcs3_sp] using hsub16
      · simpa [mkEvent, hcs4_sp] using hsub16
      · simpa [mkEvent, hcs5_sp] using hsub16
    · rcases hev with rfl | rfl | rfl
      · simpa [mkEvent, hSpC] using hsub16
      · simpa [mkEvent, hs6_sp] using hsub16
      · simp [mkEvent, hSp7]
  · refine ⟨mkEvent s1 inst1, ?_, ?_⟩
    · simp [evsAll]
    · change (e.cpu.reg 2#5 - s1.reg 2#5).toNat = 16
      have hle : s1.reg 2#5 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [hSp1_nat]; omega)
      rw [BitVec.toNat_sub_of_le hle, hSp1_nat]; omega
  · rw [hs8_def, cpu_with_pc_reg]; exact hRa7
  · intro r hr
    by_cases hr2 : r = 2
    · subst hr2; rw [hs8_def, cpu_with_pc_reg]; exact hSp7
    · have hc := hRetC_pres r hr
      have hp5 := hPres5 r hr hr2
      rcases (by simpa [lp64dPreservedRegs] using hr :
        r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
        r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hr2
      all_goals
        rw [hs8_def, cpu_with_pc_reg, hs7_def, cpuPut_reg, cpuAdvance_reg]
        simp (config := {decide := true}) only [↓reduceIte]
        rw [hs6_def, cpuPut_reg, cpuAdvance_reg]
        simp (config := {decide := true}) only [↓reduceIte]
        rw [hc, hp5]
  · rw [hs8_def, cpu_with_pc_reg, hs7_def, cpuPut_reg, cpuAdvance_reg]
    simp (config := {decide := true}) only [↓reduceIte]
    rw [hs6_def, cpuPut_reg, cpuAdvance_reg]
    simp (config := {decide := true}) only [↓reduceIte]
    exact ha0C
  · have hmemEnd : s8.mem = fCallee.cpu.mem := by rw [hs8_def, cpu_with_pc_mem, hMem7_eq]
    rw [hmemEnd]; exact hMemOutC
  · intro p hnw hns
    have hmemEnd : s8.mem p = fCallee.cpu.mem p := by rw [hs8_def, cpu_with_pc_mem, hMem7_eq]
    rw [hmemEnd]; exact hMemUnchC p hnw hns
  · have hA0_not_stack : ¬stack e (addr (a.validator + 48)) := by
      intro hst
      apply (hadmBase.stackApart _ hst).2.1
      change Within a.validator 128 (addr (a.validator + 48))
      unfold Within
      have hnat : (addr (a.validator + 48)).toNat = a.validator + 48 := by
        rw [addr, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (a := a.validator + 48) (b := 2 ^ 64)
            (by have hf := hEnt.2.1; unfold Fits at hf; omega)]
      rw [hnat]; omega
    have hSpC_stack : ∀ j < 8, stack e (fCallee.cpu.reg 2#5 + BitVec.ofNat 64 j) := by
      simpa [hSpC_eq_s1] using hSp1_stack
    have hSpC_filt :
        ((List.range 8).map (fun k => fCallee.cpu.reg 2#5 + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩
      simp [hSpC_stack k hk]
    simp (config := {decide := true}) only [dataBytes, evsAll, hevsC_eq, mkEvent, dataAccessesAt,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.filter_append, List.filter_cons, List.filter_nil, List.nil_append, List.append_nil,
      ↓reduceIte, DataAccess.addresses,
      List.range_one, List.map_cons, List.map_nil, BitVec.add_zero]
    have hSpC_filt' :
        (List.map (fun i => fCallee.cpu.reg 2#5 + BitVec.ofNat 64 i) (List.range 8)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) = [] := hSpC_filt
    rw [hSpC_filt', List.append_nil, hA0_5]
    by_cases him : image e (addr (a.validator + 48)) <;> simp [him, hA0_not_stack]
  · have hOut_ok : ∀ k < 8,
        !decide (stack e (addr a.out + BitVec.ofNat 64 k)) &&
        !decide (image e (addr a.out + BitVec.ofNat 64 k)) = true := by
      intro k hk
      have hw : writable m a (addr a.out + BitVec.ofNat 64 k) :=
        addr_within_sub hEnt.2.2.2.1 (off := 0) (by omega) hk
      have hns : ¬stack e (addr a.out + BitVec.ofNat 64 k) := fun h =>
        (hadmBase.stackApart _ h).2.2 hw
      have hni : ¬image e (addr a.out + BitVec.ofNat 64 k) :=
        hadmBase.dataApart _ hw
      simp [hns, hni]
    have hSp1_filt :
        (List.map (fun i => s1.reg 2#5 + BitVec.ofNat 64 i) (List.range 8)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩
      simp [hSp1_stack k hk]
    have hcs3_a1 : cs3.reg 11#5 = addr a.out := hCA1_3
    simp (config := {decide := true}) only [dataBytes, evsAll, hevsC_eq, mkEvent, dataAccessesAt,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.filter_append, List.filter_cons, List.filter_nil, List.nil_append, List.append_nil,
      ↓reduceIte, DataAccess.addresses]
    rw [hSp1_filt, List.nil_append, hcs3_a1]
    rw [List.filter_eq_self.mpr]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    exact hOut_ok k hk
  · have hT4 : targetAt s4 (inst4 lo12) = some calleeBase := by
      change some (Sail.BitVec.update (s4.reg 1#5 + lo12.signExtend 64) 0 0#1) = some calleeBase
      rw [sail_update_even _ hTarget4Mod, hTarget4]
    dsimp only [calls, evsAll]
    rw [hevsC_eq]
    dsimp only [mkEvent]
    rw [hT4]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      Option.map_some, Option.map_none, targetAt]
    rw [hCalleeName]; rfl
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
  obtain ⟨ms, f, evs, hWalk, hLen, hStkLe, _, hPcRet, hPresRet, hA0Ret, hMemOut,
    hMemUnch, hReads, hWrites, hCalls⟩ :=
    eval_fn e m a hfix hadmBase hEnt
  have hExecEq : e.execRun = SailDWalk e.canRead 0 := hfix.2.2.2.2.2.2.1
  refine ⟨⟨⟨ms, f⟩, project e f evs, evs, by rw [hExecEq]; exact hWalk, rfl⟩, ?_⟩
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
    · simp at hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      left; change Within a.validator 128 _
      simpa only [BitVec.add_zero] using addr_within_sub hEnt.2.1 (off := 48) (by omega) (show 0 < 1 by omega)
  · intro p hnw _ hns
    simp only [project]
    exact hMemUnch p hnw hns
  · intro _ p hst; cases hst
  · intro _; rfl
  · simp only [project, hCalls, spec]; intro c hc; exact hc
  · simp only [project, stackUse, spec]
    apply foldl_max_le _ 0 16 (by omega)
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨ev, hev, rfl⟩
    exact hStkLe ev hev
  · simp only [project, hLen, stepBound]; exact Nat.le_refl _
  · simp only [project]; trivial

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub _ hex1 hex2
  change Lantern.Proofs.RISCV64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨hfix1, hadm1_base⟩
  rcases hadm2 with ⟨hfix2, hadm2_base⟩
  obtain ⟨ms1, f1', evs1, hw1, hlen1, _, _, _, _, _, _, _, hreads1, hwrites1, hcalls1⟩ :=
    eval_fn e₁ m₁ a hfix1 hadm1_base he1
  obtain ⟨ms2, f2', evs2, hw2, hlen2, _, _, _, _, _, _, _, hreads2, hwrites2, hcalls2⟩ :=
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [project, hreads1, hreads2]
    rw [decide_eq_decide.mpr him]
  · simp only [project, hwrites1, hwrites2]
  · simp [project, hcalls1, hcalls2]
  · rfl
  · simp [project, hlen1, hlen2]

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

private def nvHi20 : BitVec 20 := 0#20
private def nvLo12 : BitVec 12 := 0xf8#12

private def nvCallerBytes : List (BitVec 8) :=
  [0x41#8, 0x11#8, 0x06#8, 0xe0#8, 0x13#8, 0x05#8, 0x05#8, 0x03#8,
   0x97#8, 0x00#8, 0x00#8, 0x00#8, 0xe7#8, 0x80#8, 0x80#8, 0x0f#8,
   0x82#8, 0x60#8, 0x41#8, 0x01#8, 0x82#8, 0x80#8]

private def nvCalleeBytes : List (BitVec 8) :=
  [0x03#8, 0x46#8, 0x05#8, 0x00#8, 0x79#8, 0x16#8, 0x13#8, 0x36#8,
   0x16#8, 0x00#8, 0x90#8, 0xe1#8, 0x01#8, 0x45#8, 0x82#8, 0x80#8]

private theorem nvCallerBytes_length : nvCallerBytes.length = 22 := rfl
private theorem nvCalleeBytes_length : nvCalleeBytes.length = 16 := rfl

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j => simpa using ih j (Nat.lt_of_succ_lt_succ hi)

private theorem nvCallerBytes_eq (i : Nat) (hi : i < 22) :
    nvCallerBytes[i]'hi = linkedByte nvHi20 nvLo12 i := by
  match i with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21 =>
    simp [nvCallerBytes, linkedByte, auipcWord, jalrWord, nvHi20, nvLo12] <;> decide
  | n + 22 => omega

private theorem nvCalleeBytes_eq (i : Nat) (hi : i < 16) :
    nvCalleeBytes[i]'hi = CalleeBytes[i]!.toBitVec := by
  match i with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => decide +revert
  | n + 16 => omega

private def nvBase : Addr := 0x80000000#64
private def nvCalleeBase : Addr := 0x80000100#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x81000000, 0x82000000⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 22 then
    nvCallerBytes[p.toNat - 0x80000000]!
  else if 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 16 then
    nvCalleeBytes[p.toNat - 0x80000100]!
  else
    0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 nvCallerBytes)
    0x80000100 nvCalleeBytes

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.validator
      else if r = 11#5 then addr nvArgs.out
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees (fun a n => decide (RAMWindow a n)) nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  have hwin : RAMWindow p 1 := of_decide_eq_true hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  by_cases hc : 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 16
  · have hlen : p.toNat - 0x80000100 < nvCalleeBytes.length := by
      rw [nvCalleeBytes_length]; omega
    have hhit := fillBytes_get?_hit
      (fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 nvCallerBytes)
      0x80000100 nvCalleeBytes (p.toNat - 0x80000100) hlen
    rw [show 0x80000100 + (p.toNat - 0x80000100) = p.toNat by omega] at hhit
    rw [hhit]
    dsimp only [nvMem]
    have hnotCaller : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 22) := by omega
    simp only [hnotCaller, hc, and_self, ↓reduceIte]
    exact congrArg some (list_getElem!_eq nvCalleeBytes (p.toNat - 0x80000100) hlen).symm
  · have hmissC := fillBytes_get?_miss
      (fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 nvCallerBytes)
      0x80000100 nvCalleeBytes p.toNat (by rw [nvCalleeBytes_length]; omega)
    rw [hmissC]
    by_cases hk : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 22
    · have hlen : p.toNat - 0x80000000 < nvCallerBytes.length := by
        rw [nvCallerBytes_length]; omega
      have hhit := fillBytes_get?_hit (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
        nvCallerBytes (p.toNat - 0x80000000) hlen
      rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hhit
      rw [hhit]
      dsimp only [nvMem]
      simp only [hk, and_self, ↓reduceIte]
      exact congrArg some (list_getElem!_eq nvCallerBytes (p.toNat - 0x80000000) hlen).symm
    · have hmiss := fillBytes_get?_miss (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
        nvCallerBytes p.toNat (by rw [nvCallerBytes_length]; have := hwin.1; right; omega)
      rw [hmiss, fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hwin.1, by have := hwin.2; omega⟩]
      simp [nvMem, hk, hc]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hnvBase : nvBase.toNat = 0x80000000 := rfl
  have hnvCBase : nvCalleeBase.toNat = 0x80000100 := rfl
  have hnvSp : nvSp.toNat = 0x90000000 := rfl
  have hnvReg2 : nvCpu.reg 2 = nvSp := rfl
  have hBytesLen : bytes0.size = 22 := rfl
  have hCBytesLen : CalleeBytes.size = 16 := rfl
  let canWritePred : Addr → Nat → Bool := fun a n =>
    decide (RAMWindow a n ∧ ∀ k < n, ¬Within nvBase.toNat 22 (a + BitVec.ofNat 64 k) ∧
      ¬Within nvCalleeBase.toNat 16 (a + BitVec.ofNat 64 k))
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 16
      calleeName := fun a =>
        if a = nvCalleeBase then "lantern_is_compounding_withdrawal_credential" else ""
      view := StateAgrees (fun a n => decide (RAMWindow a n)) nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase 24 ∧ nvBase.toNat % 4 = 0 ∧
        decide (RAMWindow (nvBase + 22#64) 1) = true ∧
        decide (RAMWindow (nvBase + 23#64) 1) = true ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi20 nvLo12 i
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → decide (RAMWindow p 1) = true
      canRead := fun a n => decide (RAMWindow a n)
      canWrite := canWritePred
      execRun := SailDWalk (fun a n => decide (RAMWindow a n)) 0 }
  have hentry : spec.entry nvMem nvArgs := by
    change entry nvMem nvArgs
    unfold entry Fits Apart nvArgs
    decide
  refine ⟨e, nvMem, nvArgs, hentry, ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => of_decide_eq_true h, rfl,
    nvCalleeBase, nvHi20, nvLo12, rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [e]
  · decide
  · unfold RAMWindow; rw [hnvCBase]; omega
  · decide
  · intro p hp
    unfold Within at hp; rw [hnvCBase] at hp
    refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_, ?_, ?_⟩
    · simp only [e, stack, hnvReg2]; rw [hnvSp]; omega
    · simp only [e, image, Within, hBytesLen]; rw [hnvBase]; omega
    · simp only [e, canWritePred, decide_eq_true_eq]
      intro ⟨_, h⟩
      have h0 := h 0 (by omega)
      simp only [BitVec.add_zero] at h0
      apply h0.2
      unfold Within; rw [hnvCBase]; exact hp
  · intro i hi
    have hi' : i < 16 := by simpa [hCBytesLen] using hi
    change nvMem (nvCalleeBase + BitVec.ofNat 64 i) = CalleeBytes[i]!.toBitVec
    have hnat : (nvCalleeBase + BitVec.ofNat 64 i).toNat = 0x80000100 + i := by
      simp [nvCalleeBase]; omega
    have hc : 0x80000100 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000100 + 16 := by omega
    have hnc : ¬(0x80000000 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000000 + 22) := by omega
    dsimp only [nvMem]
    rw [hnat]
    simp only [hnc, hc, and_self, ↓reduceIte]
    have hlen : i < nvCalleeBytes.length := by rw [nvCalleeBytes_length]; exact hi'
    rw [show 0x80000100 + i - 0x80000100 = i by omega, list_getElem!_eq nvCalleeBytes i hlen]
    exact nvCalleeBytes_eq i hi'
  · refine ⟨nvSail_board, nvSail_view,
      ⟨by unfold RAMWindow; rw [hnvBase]; omega, by decide,
       by decide, by decide, ?_⟩,
      ?_, fun _ => rfl, by simp [e, nvCpu, nvBase], by decide, ?_, ?_, by decide, rfl, ?_,
      by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hi' : i < 22 := by simpa [hBytesLen] using hi
      change nvMem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi20 nvLo12 i
      have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by
        simp [nvBase]; omega
      have hk : 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + 22 := by omega
      dsimp only [nvMem]
      rw [hnat]
      simp only [hk, and_self, ↓reduceIte]
      have hlen : i < nvCallerBytes.length := by rw [nvCallerBytes_length]; exact hi'
      rw [show 0x80000000 + i - 0x80000000 = i by omega, list_getElem!_eq nvCallerBytes i hlen]
      exact nvCallerBytes_eq i hi'
    · intro p hp
      simp only [Within, hBytesLen] at hp
      rw [hnvBase] at hp
      exact decide_eq_true (by unfold RAMWindow; omega)
    · intro i hi
      simp [argsList] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
    · intro x hx
      simp [argsList, nvArgs] at hx
      rcases hx with rfl | rfl <;> omega
    · simp only [spec]; change 0x80000000 + 16 ≤ (nvCpu.reg 2).toNat ∧ (nvCpu.reg 2).toNat ≤ 0x100000000
      rw [hnvReg2, hnvSp]; omega
    · intro p hst
      simp only [e, stack, hnvReg2, nvArgs, spec, readable, writable, Within, image, hBytesLen] at hst ⊢
      rw [hnvBase]
      refine ⟨by omega, by omega, by omega⟩
    · intro p hw
      simp only [spec, writable, Within, nvArgs, image, e, hBytesLen] at hw ⊢
      rw [hnvBase]
      omega
    · intro p hst
      simp only [e, stack, hnvReg2] at hst
      rw [hnvSp] at hst
      refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_⟩
      simp only [e, canWritePred, decide_eq_true_eq]
      refine ⟨by unfold RAMWindow; omega, ?_⟩
      intro k hk
      unfold Within
      have hpk : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hpk, hnvBase, hnvCBase]; omega
    · intro p hr
      simp only [spec, readable, Within, nvArgs] at hr
      exact decide_eq_true (by unfold RAMWindow; omega)
    · intro p hw
      simp only [spec, writable, Within, nvArgs] at hw
      refine ⟨decide_eq_true (by unfold RAMWindow; omega), ?_⟩
      simp only [e, canWritePred, decide_eq_true_eq]
      refine ⟨by unfold RAMWindow; omega, ?_⟩
      intro k hk
      unfold Within
      have hpk : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hpk, hnvBase, hnvCBase]; omega

end Witness

end Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential

namespace Lantern.RISCV64.lantern_has_compounding_withdrawal_credential

abbrev machine : Lantern.Contract.Machine Lantern.Reference.HasCompoundingWithdrawalCredential.Args :=
  Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.HasCompoundingWithdrawalCredential.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.stepBound

theorem equal :
    Lantern.Reference.HasCompoundingWithdrawalCredential.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.equal

theorem publicTrace :
    Lantern.Reference.HasCompoundingWithdrawalCredential.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.HasCompoundingWithdrawalCredential.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.nonVacuity

end Lantern.RISCV64.lantern_has_compounding_withdrawal_credential
end
