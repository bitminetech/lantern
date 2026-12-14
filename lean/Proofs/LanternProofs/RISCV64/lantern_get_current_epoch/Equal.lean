import LanternReference.ComputeEpochAtSlot
import LanternReference.GetCurrentEpoch
import LanternModels.RISCV64.lantern_compute_epoch_at_slotImage
import LanternModels.RISCV64.lantern_get_current_epochImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_compute_epoch_at_slot.Equal

/-!
RISC-V (`RV64GC`, LP64D) `equal`, `publicTrace`, and `nonVacuity` proofs for
`lantern_get_current_epoch` on the built-code image
`Lantern.Models.RISCV64.lantern_get_current_epoch.{bytes0, relocations0}`,
composing `Lantern.RISCV64.lantern_compute_epoch_at_slot.equal` across
`auipc ra, hi20; jalr ra, lo12(ra)` (`R_RISCV_CALL_PLT` at `+0x8`).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_current_epoch

open LeanRV64D LeanRV64D.Functions
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_current_epoch
open Lantern.Reference
open Lantern.Reference.GetCurrentEpoch
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData

private abbrev CalleeBytes (p : Preset) : ByteArray :=
  Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes p

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 13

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

private abbrev cInst0 : instruction := .Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))
private abbrev cInst1 (p : Preset) : instruction :=
  .Make_instruction_C (.C_SRLI (if p = .mainnet then 5#6 else 3#6, ⟨4#3⟩))
private abbrev cInst2 : instruction := .Make_instruction_C (.C_SD (0#5, ⟨3#3⟩, ⟨4#3⟩))
private abbrev cInst3 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev cInst4 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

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
  | i => Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses i s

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
      Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU i s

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
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ q, image e q → e.canRead q 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  ∃ calleeBase : Addr, ∃ hi20 : BitVec 20, ∃ lo12 : BitVec 12,
    relocations0 = [⟨0x8, "lantern_compute_epoch_at_slot", "R_RISCV_CALL_PLT"⟩] ∧
    e.calleeName calleeBase = "lantern_compute_epoch_at_slot" ∧
    (e.base + 8#64 + (hi20.signExtend 64 <<< 12)) + lo12.signExtend 64 = calleeBase ∧
    e.placed = (RAMWindow e.base 24 ∧ e.base.toNat % 4 = 0 ∧
      e.canRead (e.base + 22#64) 1 = true ∧ e.canRead (e.base + 23#64) 1 = true ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i) ∧
    RAMWindow calleeBase 12 ∧ calleeBase.toNat % 4 = 0 ∧
    (∀ j < 12, e.canRead (calleeBase + BitVec.ofNat 64 j) 1 = true) ∧
    (∀ q, Within calleeBase.toNat 10 q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
    (∀ i < (CalleeBytes p).size,
      e.cpu.mem (calleeBase + BitVec.ofNat 64 i) = (CalleeBytes p)[i]!.toBitVec)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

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

private theorem cDec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6110#16).run s = .ok cInst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem cDec1_mainnet (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8215#16).run s = .ok (cInst1 .mainnet) s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem cDec1_minimal (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x820d#16).run s = .ok (cInst1 .minimal) s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem cDec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe190#16).run s = .ok cInst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem cDec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok cInst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_dec_reg, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem cDec4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok cInst4 s := dec7 s b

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

private theorem read16_callee (s : CPU) (base : Addr) (p : Preset) (off : Nat) (hoff : off + 1 < 10)
    (hMem : ∀ i < 10, s.mem (base + BitVec.ofNat 64 i) = (CalleeBytes p)[i]!.toBitVec) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      (((CalleeBytes p)[off + 1]!.toBitVec).append ((CalleeBytes p)[off]!.toBitVec)) := by
  rw [readValue_two, read16Mem]
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) hoff
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h1, h0]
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


/-! ## Callee Steps (`lantern_compute_epoch_at_slot`) -/

private theorem callee_step_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (p : Preset)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 12) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ j < 12, canRead (base + BitVec.ofNat 64 j) 1 = true)
    (hCode : ∀ i < 10, s.mem (base + BitVec.ofNat 64 i) = (CalleeBytes p)[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 0)
    (hWin0 : RAMWindow (s.reg 10#5) 8) (hAlign0 : (s.reg 10#5).toNat % 8 = 0)
    (hCan0 : canReadSpan canRead (s.reg 10#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some cInst0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst0 s) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc, BitVec.add_zero]; omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 0) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 0) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; rw [hPc, BitVec.add_zero]; exact hImgRead j (by omega)
  have hw16 : readValue s.mem s.pc 2 = 0x6110#16 := by
    rw [hPc, read16_callee s base p 0 (by decide) hCode]; cases p <;> rfl
  have hrvc : isRVC (0x6110#16 : BitVec 16) = true := by decide
  let exp0 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, false, 8))
  have hexpand : (executeSupported cInst0).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp0) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp0]; rfl
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
  have hex := execute_LOAD8_RAM (canRead := canRead) (setNextPC m (cpuAdvance s 2).pc) s
    10#5 12#5 0#12 hboardNext (hAgree.regs.next _) hramNext
  have ha0 : s.reg 10#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 10#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  rw [ha0] at hex
  have hex' := hex hWin0 hAlign0 hCan0
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 cInst0 exp0 12#5 (read64Mem s.mem (s.reg 10#5)) hexpand hex'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x6110#16 hw16 hrvc cInst0 (cDec0 m hBoard) hret
  have hcreg2 : Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨2#3⟩ = 10#5 := rfl
  have hcreg4 : Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 := rfl
  have hmr_eq : Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead64 s.mem (s.reg 10#5) =
      read64Mem s.mem (s.reg 10#5) := by
    have ha21 : s.reg 10#5 + 2#64 + 1#64 = s.reg 10#5 + 3#64 := by rw [BitVec.add_assoc]; rfl
    have ha41 : s.reg 10#5 + 4#64 + 1#64 = s.reg 10#5 + 5#64 := by rw [BitVec.add_assoc]; rfl
    have ha42 : s.reg 10#5 + 4#64 + 2#64 = s.reg 10#5 + 6#64 := by rw [BitVec.add_assoc]; rfl
    have ha61 : s.reg 10#5 + 6#64 + 1#64 = s.reg 10#5 + 7#64 := by rw [BitVec.add_assoc]; rfl
    simp only [Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead64,
      Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead32,
      Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead16,
      Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead8,
      read64Mem, ha21, ha41, ha42, ha61]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb : ∀ (a b c d e f g h : BitVec 8) (j : Nat) (hj : j < 64),
        (BitVec.append (BitVec.append (BitVec.append h g) (BitVec.append f e))
          (BitVec.append (BitVec.append d c) (BitVec.append b a))).getLsbD j =
        ((((((((h.append g).append f).append e).append d).append c).append b).append a)).getLsbD j := by
      intro a b c d e f g h j hj
      simp only [getLsbD_bvAppend]
      have h_cases : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) ∨
          (32 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 48) ∨ (48 ≤ j ∧ j < 56) ∨ (56 ≤ j ∧ j < 64) := by omega
      rcases h_cases with hc | hc | hc | hc | hc | hc | hc | hc
      · simp [show j < 8 by omega, show j < 16 by omega, show j < 32 by omega]
      · simp [show ¬(j < 8) by omega, show j < 16 by omega, show j < 32 by omega,
          show j - 8 < 8 by omega]
      · simp [show ¬(j < 8) by omega, show ¬(j < 16) by omega, show j < 32 by omega,
          show ¬(j - 8 < 8) by omega, show j - 8 - 8 < 8 by omega,
          show j - 16 = j - 8 - 8 by omega]
      · simp [show ¬(j < 8) by omega, show ¬(j < 16) by omega, show j < 32 by omega,
          show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega,
          show ¬(j - 16 < 8) by omega,
          show j - 8 - 8 - 8 < 8 by omega, show j - 16 - 8 = j - 8 - 8 - 8 by omega]
      · simp [show ¬(j < 8) by omega, show ¬(j < 32) by omega, show j - 32 < 16 by omega,
          show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega,
          show ¬(j - 8 - 8 - 8 < 8) by omega, show j - 32 < 8 by omega,
          show j - 8 - 8 - 8 - 8 = j - 32 by omega]
      · simp [show ¬(j < 8) by omega, show ¬(j < 32) by omega, show j - 32 < 16 by omega,
          show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega,
          show ¬(j - 8 - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 - 8 < 8) by omega,
          show ¬(j - 32 < 8) by omega, show j - 32 - 8 < 8 by omega,
          show j - 8 - 8 - 8 - 8 - 8 = j - 32 - 8 by omega]
      · simp [show ¬(j < 8) by omega, show ¬(j < 32) by omega, show ¬(j - 32 < 16) by omega,
          show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega,
          show ¬(j - 8 - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 - 8 < 8) by omega,
          show ¬(j - 8 - 8 - 8 - 8 - 8 < 8) by omega, show j - 32 - 16 < 8 by omega,
          show j - 8 - 8 - 8 - 8 - 8 - 8 = j - 32 - 16 by omega]
      · simp [show ¬(j < 8) by omega, show ¬(j < 32) by omega, show ¬(j - 32 < 16) by omega,
          show ¬(j - 8 < 8) by omega, show ¬(j - 8 - 8 < 8) by omega,
          show ¬(j - 8 - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 - 8 < 8) by omega,
          show ¬(j - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(j - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
          show ¬(j - 32 - 16 < 8) by omega, show j - 8 - 8 - 8 - 8 - 8 - 8 - 8 = j - 32 - 16 - 8 by omega]
    exact hb _ _ _ _ _ _ _ _ i hi
  have hcpu_eq : Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst0 s =
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5)) := by
    dsimp only [Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, cInst0]
    rw [hcreg2, hcreg4, show zero_extend (m := 64) ((0#5 : BitVec 5) +++ 0b000#3) = 0#64 from rfl,
      BitVec.add_zero, hmr_eq]
    by_cases h0 : (12#5 : Reg) = 0#5
    · cases h0
    · simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuPut, writeRegCpu, cpuAdvance]
  have hagree'' : StateAgrees canRead m'
      (Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst0 s) := by
    rw [hcpu_eq]; exact hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem callee_step_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (p : Preset)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 12) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ j < 12, canRead (base + BitVec.ofNat 64 j) 1 = true)
    (hCode : ∀ i < 10, s.mem (base + BitVec.ofNat 64 i) = (CalleeBytes p)[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 2) :
    ∃ m', stepScalar.run m = .ok (some (cInst1 p)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU (cInst1 p) s) := by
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
    apply canReadSpan_of; intro j hj
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hImgRead (2 + j) (by omega)
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 2 < 2 ^ 64)] at hm4
    omega
  let hw : BitVec 16 := if p = .mainnet then 0x8215#16 else 0x820d#16
  have hw16 : readValue s.mem s.pc 2 = hw := by
    rw [hPc, read16_callee s base p 2 (by decide) hCode]; cases p <;> rfl
  have hrvc : isRVC hw = true := by cases p <;> decide
  let sh : BitVec 6 := if p = .mainnet then 5#6 else 3#6
  let exp1 : instruction := .Make_instruction_S (.SHIFTIOP (sh, .Regidx 12#5, .Regidx 12#5, .SRLI))
  have hexpand : (executeSupported (cInst1 p)).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp1) (setNextPC m (cpuAdvance s 2).pc) := by
    cases p <;> dsimp only [executeSupported, executeScalar, cInst1, exp1, sh] <;> rfl
  have hexec := exec_SHIFTIOP (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    sh 12#5 12#5 .SRLI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 (cInst1 p) exp1 12#5 (s.reg 12#5 >>> sh.toNat) hexpand hexec
  have hdec : (ext_decode_compressed hw).run m = .ok (cInst1 p) m := by
    cases p
    · exact cDec1_mainnet m hBoard
    · exact cDec1_minimal m hBoard
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 hw hw16 hrvc (cInst1 p) hdec hret
  have hcreg4 : Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 := rfl
  have hcpu_eq : Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU (cInst1 p) s =
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 12#5 >>> sh.toNat) := by
    cases p <;>
      simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, hcreg4,
        Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuPut, writeRegCpu, cpuAdvance, sh]
  have hagree'' : StateAgrees canRead m'
      (Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU (cInst1 p) s) := by
    rw [hcpu_eq]; exact hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem callee_step_2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (p : Preset)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 12) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ j < 12, canRead (base + BitVec.ofNat 64 j) 1 = true)
    (hCode : ∀ i < 10, s.mem (base + BitVec.ofNat 64 i) = (CalleeBytes p)[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 4)
    (hWin : RAMWindow (s.reg 11#5) 8) (hAlign : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some cInst2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst2 s) := by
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
    apply canReadSpan_of; intro j hj
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hImgRead (4 + j) (by omega)
  have hw16 : readValue s.mem s.pc 2 = 0xe190#16 := by
    rw [hPc, read16_callee s base p 4 (by decide) hCode]; cases p <;> rfl
  have hrvc : isRVC (0xe190#16 : BitVec 16) = true := by decide
  let exp2 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8))
  have hexpand : (executeSupported cInst2).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp2) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp2]; rfl
  have ha0 : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 11#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 cInst2 12#5 11#5 0#12
      (by rwa [ha0]) (by rwa [ha0]) hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0xe190#16 hw16 hrvc cInst2 (cDec2 m hBoard) hret
  have hcreg3 : Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨3#3⟩ = 11#5 := rfl
  have hcreg4 : Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 := rfl
  have hnat : ∀ k < 8, BitVec.ofNat 64 ((s.reg 11#5).toNat + k) = s.reg 11#5 + BitVec.ofNat 64 k := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    have hfit := hWin.noWrap
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmemWrite_unfold : ∀ q,
      Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite64 s.mem (s.reg 11#5) (s.reg 12#5) q =
      store64Mem s.mem (s.reg 11#5) (s.reg 12#5) q := by
    intro q
    simp only [Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite64,
      Lantern.RISCV64.lantern_compute_epoch_at_slot.writeByteList,
      Lantern.RISCV64.lantern_compute_epoch_at_slot.storeBytes,
      Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite8,
      List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
      Nat.add_assoc, Nat.reduceAdd, Nat.mul_zero, Nat.mul_add, Nat.mul_one, Nat.reduceMul,
      List.foldl_cons, List.foldl_nil,
      hnat 1 (by omega), hnat 2 (by omega), hnat 3 (by omega),
      hnat 4 (by omega), hnat 5 (by omega), hnat 6 (by omega), hnat 7 (by omega),
      Nat.add_zero, BitVec.ofNat_toNat]
    rfl
  have hagree'' : StateAgrees canRead m'
      (Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst2 s) := by
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro q hq
    rw [hagree'.ram q hq]
    dsimp only [Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU]
    rw [hcreg3, hcreg4, show zero_extend (m := 64) ((0#5 : BitVec 5) +++ 0b000#3) = 0#64 from rfl,
      BitVec.add_zero, hmemWrite_unfold q]
    simp only [ha0]
    rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem callee_step_3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (p : Preset)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 12) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ j < 12, canRead (base + BitVec.ofNat 64 j) 1 = true)
    (hCode : ∀ i < 10, s.mem (base + BitVec.ofNat 64 i) = (CalleeBytes p)[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m', stepScalar.run m = .ok (some cInst3) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst3 s) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 6 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 6 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 6) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 6 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 6 < 2 ^ 64)] at hm4
    omega
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hImgRead (6 + j) (by omega)
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 : s.pc.toNat % 4 = 0 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 6 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 6 < 2 ^ 64)] at hm4
    omega
  have hw16 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hPc, read16_callee s base p 6 (by decide) hCode]; cases p <;> rfl
  have hrvc : isRVC (0x4501#16 : BitVec 16) = true := by decide
  let exp3 : instruction := .Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported cInst3).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp3) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp3]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((0#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
  dsimp only at hexec
  rw [show s.reg 0#5 = 0#64 from rfl] at hexec
  rw [show 0#64 + ((0#6 : BitVec 6).signExtend 12).signExtend 64 = (0#6 : BitVec 6).signExtend 64 from by decide] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 cInst3 exp3 10#5 ((0#6 : BitVec 6).signExtend 64) hexpand
      (by simpa [exp3, show zreg = .Regidx 0#5 from rfl] using hexec)
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0x4501#16 hw16 hrvc cInst3 (cDec3 m hBoard) hret
  have hcpu_eq : Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst3 s =
      cpuPut (cpuAdvance s 2) 10#5 ((0#6 : BitVec 6).signExtend 64) := by
    simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU,
      Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuPut, writeRegCpu, cpuAdvance]
  have hagree'' : StateAgrees canRead m'
      (Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst3 s) := by
    rw [hcpu_eq]; exact hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem callee_step_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (p : Preset)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 12) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ j < 12, canRead (base + BitVec.ofNat 64 j) 1 = true)
    (hCode : ∀ i < 10, s.mem (base + BitVec.ofNat 64 i) = (CalleeBytes p)[i]!.toBitVec)
    (hPc : s.pc = base + BitVec.ofNat 64 8)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some cInst4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m'
        (Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst4 s) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 8 < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by
    simpa only [← hPc] using hPlaced.offset (k := 8) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 8) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hImgRead (8 + j) (by omega)
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_callee s base p 8 (by decide) hCode]; cases p <;> rfl
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let exp4 : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hexpand : (executeSupported cInst4).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp4) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp4]; rfl
  have hMask : Sail.BitVec.update (s.reg 1#5 + (0#12 : BitVec 12).signExtend 64) 0 0#1 = s.reg 1#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact sail_update_even _ hRa2
  have hAnd : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
    cases k with
    | zero =>
      have hz : (s.reg 1#5).getLsbD 0 = false := by
        change Nat.testBit (s.reg 1#5).toNat 0 = false
        rw [Nat.testBit_zero]; simp [hRa2]
      rw [hz]; rfl
    | succ k' =>
      have h1 : (1 : Addr).getLsbD (k' + 1) = false := by
        change Nat.testBit (1 : Addr).toNat (k' + 1) = false
        rw [show (1 : Addr).toNat = 1 from rfl, Nat.testBit_succ]; simp
      rw [h1]; simp
  have hjalr := run_JALR_any (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    (hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc))
    0#12 1#5 0#5 (cpuAdvance s 2).pc (lookup_setNextPC m _) (by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hRa2)
  have hjalr' : (executeSupported exp4).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    dsimp only [exp4]
    rw [show (zreg : regidx) = .Regidx 0#5 from rfl]
    simpa [show s.reg 1#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 1#5 by
      rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]] using hjalr
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 cInst4 exp4 (s.reg 1#5) hexpand hjalr'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by decide)) (fun _ => hSpan 4 (by decide))
    0x8082#16 hw16 hrvc cInst4 (cDec4 m hBoard) hret
  have hagree'' : StateAgrees canRead m'
      (Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst4 s) := by
    refine ⟨⟨?_, ?_⟩, hagree'.ram⟩
    · dsimp only [Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, cInst4]
      rw [show s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 from hAnd]
      exact hagree'.regs.pc
    · intro r; exact hagree'.regs.gprs r
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem callee_SailStep_unique {allow : Addr → Bool} {m : SailMachine} {c : CPU}
    {ast₁ ast₂ : instruction} {m₁ m₂ : SailMachine} {c₁ c₂ : CPU} {ev₁ ev₂ : Event}
    (h₁ : Lantern.RISCV64.lantern_compute_epoch_at_slot.SailStep allow m c ast₁ m₁ c₁ ev₁)
    (h₂ : Lantern.RISCV64.lantern_compute_epoch_at_slot.SailStep allow m c ast₂ m₂ c₂ ev₂) :
    ast₁ = ast₂ ∧ m₁ = m₂ ∧ c₁ = c₂ ∧ ev₁ = ev₂ := by
  have heq : EStateM.Result.ok (some ast₁) m₁ = .ok (some ast₂) m₂ := h₁.1.symm.trans h₂.1
  injection heq with hs hm
  injection hs with hast
  subst hast hm
  exact ⟨rfl, rfl, h₁.2.2.2.2.1.trans h₂.2.2.2.2.1.symm, h₁.2.2.2.2.2.trans h₂.2.2.2.2.2.symm⟩

private theorem callee_SailRun_unique {allow : Addr → Bool}
    {m mf₁ mf₂ : SailMachine} {c cf₁ cf₂ : CPU} {evs₁ evs₂ : List Event}
    (h1 : Lantern.RISCV64.lantern_compute_epoch_at_slot.SailRun allow m c mf₁ cf₁ evs₁)
    (h2 : Lantern.RISCV64.lantern_compute_epoch_at_slot.SailRun allow m c mf₂ cf₂ evs₂) :
    mf₁ = mf₂ ∧ cf₁ = cf₂ ∧ evs₁ = evs₂ := by
  induction h1 generalizing mf₂ cf₂ evs₂ with
  | done m m' c c' ast ev hret hs =>
    cases h2 with
    | done _ _ _ _ ast2 ev2 hret2 hs2 =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := callee_SailStep_unique hs hs2
      exact ⟨rfl, rfl, rfl⟩
    | step _ _ _ _ _ _ ast2 ev2 evs2 hnot hs2 _ =>
      obtain ⟨rfl, _⟩ := callee_SailStep_unique hs hs2
      rw [hret] at hnot; cases hnot
  | step m m' mf c c' cf ast ev evs hnot hs _ ih =>
    cases h2 with
    | done _ _ _ _ ast2 ev2 hret2 hs2 =>
      obtain ⟨rfl, _⟩ := callee_SailStep_unique hs hs2
      rw [hnot] at hret2; cases hret2
    | step _ _ _ _ _ _ ast2 ev2 evs2 hnot2 hs2 hr2 =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := callee_SailStep_unique hs hs2
      obtain ⟨rm, rc, revs⟩ := ih hr2
      exact ⟨rm, rc, congrArg (ev :: ·) revs⟩

private theorem cpuStep_eq_callee {s : CPU} {i : instruction} (p : Preset)
    (h1 : i = cInst0 ∨ i = cInst1 p ∨ i = cInst2 ∨ i = cInst3 ∨ i = cInst4)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    cpuStep s i =
      Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU i s := by
  rcases h1 with rfl | rfl | rfl | rfl | rfl
  · rfl
  · cases p <;> rfl
  · rfl
  · rfl
  · have hAnd : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
      cases k with
      | zero =>
        have hz : (s.reg 1#5).getLsbD 0 = false := by
          change Nat.testBit (s.reg 1#5).toNat 0 = false
          rw [Nat.testBit_zero]; simp [hRa2]
        rw [hz]; rfl
      | succ k' =>
        have h1 : (1 : Addr).getLsbD (k' + 1) = false := by
          change Nat.testBit (1 : Addr).toNat (k' + 1) = false
          rw [show (1 : Addr).toNat = 1 from rfl, Nat.testBit_succ]; simp
        rw [h1]; simp
    change ({ s with pc := s.reg 1#5 } : CPU) = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
    rw [hAnd]

private theorem readLE_eq_of_pointwise (m1 m2 : Lantern.Reference.Memory) (a k : Nat)
    (h : ∀ j < k, m1 (addr (a + j)) = m2 (addr (a + j))) :
    readLE m1 a k = readLE m2 a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold readLE
    have hb : byteAt m1 a = byteAt m2 a := by simpa [byteAt] using h 0 (by omega)
    have htail := ih (a + 1) fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) (by omega)
    rw [hb, htail]

private theorem mkEvent_eq_callee {s : CPU} {i : instruction} (p : Preset)
    (h1 : i = cInst0 ∨ i = cInst1 p ∨ i = cInst2 ∨ i = cInst3 ∨ i = cInst4) :
    mkEvent s i =
      Lantern.RISCV64.lantern_compute_epoch_at_slot.mkEv i s := by
  rcases h1 with rfl | rfl | rfl | rfl | rfl
  · rfl
  · cases p <;> rfl
  · rfl
  · rfl
  · rfl

/-! ## Full Composition & `equal` Theorem -/

private theorem eval_caller_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hCP : HasCalleePreset e a.preset) (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (_hEnt : spec.entry m a) :
    ∃ calleeBase hi20 lo12 m1 m2 m3 m4 m5 s1 s2 s3 s4 s5,
      e.textBytes = bytes0.size ∧
      e.entryOffset = 0 ∧
      (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
      e.execRun = SailDWalk e.canRead 0 ∧
      e.calleeName calleeBase = "lantern_compute_epoch_at_slot" ∧
      True ∧
      RAMWindow e.base 24 ∧
      e.base.toNat % 4 = 0 ∧
      e.canRead (e.base + 22#64) 1 = true ∧
      e.canRead (e.base + 23#64) 1 = true ∧
      (∀ p, Within e.base.toNat 22 p → e.canRead p 1 = true) ∧
      RAMWindow calleeBase 12 ∧
      calleeBase.toNat % 4 = 0 ∧
      (∀ j < 12, e.canRead (calleeBase + BitVec.ofNat 64 j) 1 = true) ∧
      (∀ p, Within calleeBase.toNat 10 p →
        e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
      (0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000) ∧
      (e.base.toNat + 24 ≤ 2 ^ 64) ∧
      (calleeBase.toNat + 12 ≤ 2 ^ 64) ∧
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
      s5.reg 10#5 = addr (a.state + 48) ∧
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
      (∀ i < 10, s5.mem (calleeBase + BitVec.ofNat 64 i) = (CalleeBytes a.preset)[i]!.toBitVec) ∧
      (∀ i < 22, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i) ∧
      (∀ p, ¬stack e p → s5.mem p = m p) ∧
      s4.reg 1#5 + lo12.signExtend 64 = calleeBase ∧
      (s4.reg 1#5 + lo12.signExtend 64).toNat % 2 = 0 ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      s1 = cpuStep e.cpu inst0 ∧ s2 = cpuStep s1 inst1 ∧ s3 = cpuStep s2 inst2 ∧
      s4 = cpuStep s3 (inst3 hi20) ∧ s5 = cpuStep s4 (inst4 lo12) := by
  rcases hCP with
    ⟨hText, hEntryOff, hBoardEq, hViewEq, hImgReadEq, hCR, hExecEq,
     calleeBase, hi20, lo12, _hRelocs, hCalleeName, hRelocTarget, hPlacedEq,
     hCWin, hCAlign, hCAllow12, hCProps, hCBytes⟩
  have hBoard0 : ScalarBoard e.sail := hBoardEq ▸ hadmBase.board
  have hAgree0 : StateAgrees e.canRead e.sail e.cpu := hViewEq ▸ hadmBase.view
  have hPlaced0 : RAMWindow e.base 24 := (hPlacedEq ▸ hadmBase.placed).1
  have hBase4 : e.base.toNat % 4 = 0 := (hPlacedEq ▸ hadmBase.placed).2.1
  have hPad22 : e.canRead (e.base + 22#64) 1 = true := (hPlacedEq ▸ hadmBase.placed).2.2.1
  have hPad23 : e.canRead (e.base + 23#64) 1 = true := (hPlacedEq ▸ hadmBase.placed).2.2.2.1
  have hCode0 : ∀ i < 22, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i :=
    (hPlacedEq ▸ hadmBase.placed).2.2.2.2
  have hBytesLen : bytes0.size = 22 := rfl
  have hCBytesLen : (CalleeBytes a.preset).size = 10 := by cases a.preset <;> rfl
  have hImgRead0 : ∀ p, Within e.base.toNat 22 p → e.canRead p 1 = true := by
    intro p hp; exact (hImgReadEq ▸ hadmBase.imageRead) p (by simpa [image, hText, hBytesLen] using hp)
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    simpa [hEntryOff] using hadmBase.pc
  have hA0 : e.cpu.reg 10#5 = addr a.state := by
    have h := hadmBase.argRegs 0 (by simp [argsList])
    simpa [argsList, addr] using h
  have hA1 : e.cpu.reg 11#5 = addr a.out := by
    have h := hadmBase.argRegs 1 (by simp [argsList])
    simpa [argsList, addr] using h
  have hStackBound : e.bound = 16 := by simpa [spec, stackBytes] using hadmBase.stackBound
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := hadmBase.spAligned
  have hSpRange : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    simpa [spec, stackBytes] using hadmBase.stackRAM
  have hNoWrapBase : e.base.toNat + 24 ≤ 2 ^ 64 := hPlaced0.noWrap
  have hNoWrapC : calleeBase.toNat + 12 ≤ 2 ^ 64 := hCWin.noWrap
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
  have hTarget4 : s4.reg 1#5 + lo12.signExtend 64 = calleeBase := by
    rw [hs4_def, cpuPut_reg]
    simp (config := {decide := true}) only [↓reduceIte]
    rw [hPc3]
    rw [signExtend_auipc_shift, hRelocTarget]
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
  have hA0_5 : s5.reg 10#5 = addr (a.state + 48) := by
    have hs1_10 : s1.reg 10#5 = addr a.state := by
      rw [hs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA0
    have hs2_10 : s2.reg 10#5 = addr a.state := by rw [hs2_def]; exact hs1_10
    have hs3_10 : s3.reg 10#5 = addr (a.state + 48) := by
      rw [hs3_def, cpuPut_reg]
      simp (config := {decide := true}) only [↓reduceIte]
      rw [hs2_10, show (0x030#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 48 from by decide,
        addr, ← BitVec.ofNat_add]
    have hs4_10 : s4.reg 10#5 = addr (a.state + 48) := by
      rw [hs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs3_10
    rw [hs5_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs4_10
  have hA1_5 : s5.reg 11#5 = addr a.out := by
    have h1 : s1.reg 11#5 = addr a.out := by
      rw [hs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1
    have h2 : s2.reg 11#5 = addr a.out := by rw [hs2_def]; exact h1
    have h3 : s3.reg 11#5 = addr a.out := by
      rw [hs3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h2
    have h4 : s4.reg 11#5 = addr a.out := by
      rw [hs4_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h3
    rw [hs5_def, cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h4
  have hMem5_stack : ∀ j < 8, s5.mem (s1.reg 2#5 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
    intro j hj
    have h1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs5_def, cpu_with_pc_mem, cpuPut_mem, hs4_def, cpuPut_mem, cpuAdvance_mem,
      hs3_def, cpuPut_mem, cpuAdvance_mem, hs2_def]
    dsimp only
    rw [store64Mem_byte s1.mem (s1.reg 2#5) (s1.reg 1#5) hSp1_win.noWrap j hj, h1]
  have hMem5_outside_stack : ∀ p, ¬stack e p → s5.mem p = m p := by
    intro p hns
    have hnw : ¬Within (s1.reg 2#5).toNat 8 p := by
      intro hw; apply hns; unfold stack
      have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
      rw [hr2, hStackBound]; unfold Within at hw; rw [hSp1_nat] at hw; omega
    rw [hs5_def, cpu_with_pc_mem, cpuPut_mem, hs4_def, cpuPut_mem, cpuAdvance_mem,
      hs3_def, cpuPut_mem, cpuAdvance_mem, hs2_def]
    dsimp only
    rw [store64Mem_outside s1.mem (s1.reg 2#5) (s1.reg 1#5) hSp1_win.noWrap p hnw,
      hs1_def, cpuPut_mem, cpuAdvance_mem, hadmBase.memory]
  have hMem5_callee : ∀ i < 10, s5.mem (calleeBase + BitVec.ofNat 64 i) = (CalleeBytes a.preset)[i]!.toBitVec := by
    intro i hi
    have hnot : ¬stack e (calleeBase + BitVec.ofNat 64 i) := by
      apply (hCProps _ _).2.1
      unfold Within
      have hnat : (calleeBase + BitVec.ofNat 64 i).toNat = calleeBase.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat]; omega
    rw [hMem5_outside_stack _ hnot, ← hadmBase.memory]
    exact hCBytes i (by rw [hCBytesLen]; exact hi)
  have hMem5_caller : ∀ i < 22, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := by
    intro i hi; rw [hs5_def, cpu_with_pc_mem, cpuPut_mem, hs4_def, cpuPut_mem, cpuAdvance_mem,
      hs3_def, cpuPut_mem, cpuAdvance_mem]; exact hCode2 i hi
  have hPres5 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    rcases (by simpa [lp64dPreservedRegs] using hr :
      r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨
      r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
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
    hPlaced0, hBase4, hPad22, hPad23, hImgRead0, hCWin, hCAlign, hCAllow12, hCProps,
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
    (hCWin : RAMWindow calleeBase 12) (hCAlign : calleeBase.toNat % 4 = 0)
    (hCAllow12 : ∀ j < 12, e.canRead (calleeBase + BitVec.ofNat 64 j) 1 = true)
    (hCProps : ∀ p, Within calleeBase.toNat 10 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hSpRange : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (hNoWrapBase : e.base.toNat + 24 ≤ 2 ^ 64)
    (hNoWrapC : calleeBase.toNat + 12 ≤ 2 ^ 64)
    (hBoard5 : ScalarBoard m5) (hAgree5 : StateAgrees e.canRead m5 s5)
    (hPc5 : s5.pc = calleeBase)
    (hRa5 : s5.reg 1#5 = e.base + BitVec.ofNat 64 16)
    (hSp5 : s5.reg 2#5 = e.cpu.reg 2#5 - 16#64)
    (hA0_5 : s5.reg 10#5 = addr (a.state + 48))
    (hA1_5 : s5.reg 11#5 = addr a.out)
    (hSp1_eq : s1.reg 2#5 = e.cpu.reg 2#5 - 16#64)
    (hSp1_nat : (s1.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 16)
    (hSp1_stack : ∀ j < 8, stack e (s1.reg 2#5 + BitVec.ofNat 64 j))
    (hMem5_stack : ∀ j < 8, s5.mem (s1.reg 2#5 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8)
    (hMem5_callee : ∀ i < 10, s5.mem (calleeBase + BitVec.ofNat 64 i) = (CalleeBytes a.preset)[i]!.toBitVec)
    (hMem5_caller : ∀ i < 22, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hMem5_outside_stack : ∀ p, ¬stack e p → s5.mem p = m p) :
    ∃ mc1 mc2 mc3 mc4 mc5 cs1 cs2 cs3 cs4,
      ∃ (fCallee : Lantern.Proofs.RISCV64.Contract.Final)
        (evsC : List Event),
      stepScalar.run m5 = .ok (some cInst0) mc1 ∧
      stepScalar.run mc1 = .ok (some (cInst1 a.preset)) mc2 ∧
      stepScalar.run mc2 = .ok (some cInst2) mc3 ∧
      stepScalar.run mc3 = .ok (some cInst3) mc4 ∧
      stepScalar.run mc4 = .ok (some cInst4) mc5 ∧
      StateAgrees e.canRead mc1 cs1 ∧
      StateAgrees e.canRead mc2 cs2 ∧
      StateAgrees e.canRead mc3 cs3 ∧
      StateAgrees e.canRead mc4 cs4 ∧
      StateAgrees e.canRead mc5 fCallee.cpu ∧
      fCallee.sail = mc5 ∧
      evsC = [mkEvent s5 cInst0, mkEvent cs1 (cInst1 a.preset), mkEvent cs2 cInst2,
              mkEvent cs3 cInst3, mkEvent cs4 cInst4] ∧
      ScalarBoard fCallee.sail ∧
      StateAgrees e.canRead fCallee.sail fCallee.cpu ∧
      fCallee.cpu.pc = e.base + BitVec.ofNat 64 16 ∧
      fCallee.cpu.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      fCallee.cpu.reg 2#5 = s1.reg 2#5 ∧
      cs1.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      cs2.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      cs3.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      cs4.reg 2#5 = e.cpu.reg 2#5 - 16#64 ∧
      cs2.reg 11#5 = addr a.out ∧
      (∀ j < 8, fCallee.cpu.mem (s1.reg 2#5 + BitVec.ofNat 64 j) =
        (e.cpu.reg 1#5).extractLsb' (8 * j) 8) ∧
      (∀ i < 22, fCallee.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i) ∧
      (∀ r ∈ lp64dPreservedRegs, fCallee.cpu.reg (BitVec.ofNat 5 r) = s5.reg (BitVec.ofNat 5 r)) ∧
      fCallee.cpu.reg 10#5 = (Status.OK : Addr) ∧
      HoldsU64 fCallee.cpu.mem a.out (ref a.preset m a.state) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → fCallee.cpu.mem p = m p) ∧
      cs1 = cpuStep s5 cInst0 ∧ cs2 = cpuStep cs1 (cInst1 a.preset) ∧ cs3 = cpuStep cs2 cInst2 ∧
      cs4 = cpuStep cs3 cInst3 ∧ fCallee.cpu = cpuStep cs4 cInst4 := by
  have hBytesLen : bytes0.size = 22 := rfl
  have hMin48 : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
  let aCallee : ComputeEpochAtSlot.Args := ⟨a.preset, a.state + 48, a.out⟩
  have hEntCallee : Lantern.Reference.ComputeEpochAtSlot.spec.entry s5.mem aCallee := by
    unfold Lantern.Reference.ComputeEpochAtSlot.spec aCallee
    dsimp only
    rcases hEnt with ⟨hs8, hsFit, ho8, hoFit, hApart⟩
    unfold Fits at hsFit hoFit ⊢
    unfold Apart at hApart ⊢
    refine ⟨?_, ho8, by omega, by omega, by omega⟩
    have h48 : 48 % 8 = 0 := rfl
    omega
  let allow : Addr → Bool := fun p => e.canRead p 1
  let eCallee : Contract.Env :=
    { sail := m5
      cpu := s5
      base := calleeBase
      textBytes := 10
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := Lantern.RISCV64.lantern_compute_epoch_at_slot.RegistersAgree m5 s5 ∧
        Lantern.RISCV64.lantern_compute_epoch_at_slot.RAMAgreesOn allow s5.mem m5
      board := Lantern.RISCV64.lantern_compute_epoch_at_slot.ScalarBoard m5
      placed := Lantern.RISCV64.lantern_compute_epoch_at_slot.Placed calleeBase
      imageRead := Lantern.RISCV64.lantern_compute_epoch_at_slot.ImageLoaded calleeBase
        (Lantern.RISCV64.lantern_compute_epoch_at_slot.presetBytes a.preset) s5.mem
      canRead := fun p n => (List.range n).all fun k => allow (p + BitVec.ofNat 64 k)
      canWrite := fun p n => ((List.range n).all fun k => allow (p + BitVec.ofNat 64 k)) &&
        decide (∀ k, k < n → ¬Lantern.Reference.Within calleeBase.toNat 10 (p + BitVec.ofNat 64 k))
      execRun := Lantern.RISCV64.lantern_compute_epoch_at_slot.SailRun allow }
  let pv : Lantern.Models.RISCV64.lantern_compute_epoch_at_slot.Variant :=
    if a.preset = .mainnet then ⟨none, .mainnet, some .phase0, 0⟩
    else ⟨none, .minimal, some .phase0, 1⟩
  have hpv_mem : pv ∈ Lantern.Models.RISCV64.lantern_compute_epoch_at_slot.variants := by
    cases hp : a.preset <;> simp only [pv, hp] <;> decide
  have hpv_preset : pv.preset = a.preset := by cases hp : a.preset <;> simp [pv, hp]
  have hCImg : Lantern.RISCV64.lantern_compute_epoch_at_slot.HasImage eCallee pv := by
    refine ⟨rfl, rfl, allow, ⟨hCR, hCAllow12⟩, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · constructor <;> intro h
      · exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
      · exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
    · rfl
    · rfl
    · rw [hpv_preset]
  have hAdmCallee : Admissible
      (ComputeEpochAtSlot.argList aCallee)
      (ComputeEpochAtSlot.spec.stackBound .riscv64 s5.mem aCallee)
      (ComputeEpochAtSlot.spec.readable s5.mem aCallee)
      (ComputeEpochAtSlot.spec.writable s5.mem aCallee)
      eCallee s5.mem := by
    refine ⟨⟨hBoard5.misa, hBoard5.privilege, hBoard5.status, hBoard5.security,
        hBoard5.pmpConfig, hBoard5.pmpAddresses, hBoard5.htif, hBoard5.pma⟩,
      ⟨⟨hAgree5.regs.pc, hAgree5.regs.gprs⟩, hAgree5.ram⟩,
      ⟨by omega, hCWin.1, hCWin.2⟩,
      (fun j hj => by simpa [UInt8.toBitVec] using hMem5_callee j hj), fun _ => rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s5.pc = calleeBase + BitVec.ofNat 64 0
      simpa [BitVec.add_zero] using hPc5
    · simp [ComputeEpochAtSlot.argList]
    · intro i hi
      simp only [ComputeEpochAtSlot.argList, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simpa [ComputeEpochAtSlot.argList, aCallee] using hA0_5
      · simpa [ComputeEpochAtSlot.argList, aCallee] using hA1_5
    · intro x hx
      rcases hEntCallee with ⟨_, _, hsF, hoF, _⟩
      unfold Fits at hsF hoF
      simp only [ComputeEpochAtSlot.argList, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · change (s5.reg 2#5).toNat % 16 = 0
      have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := hadmBase.spAligned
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
      have hp0 : spec.readable m a p := by
        change Within a.state (beaconStateMinBytes a.preset) p
        change Within (a.state + 48) 8 p at hp
        unfold Within at hp ⊢
        omega
      simpa [eCallee, allow, List.range_one] using hadmBase.readPerm p hp0
    · intro p hp
      have hp0 : spec.writable m a p := hp
      have hwp := hadmBase.writePerm p hp0
      have hni : ¬Within calleeBase.toNat 10 p := fun hc => (hCProps p hc).2.2.2 hwp.2
      simp only [eCallee, allow, List.range_one, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · simpa [BitVec.add_zero] using hwp.1
      · constructor
        · simpa [BitVec.add_zero] using hwp.1
        · intro k hk
          have hk0 : k = 0 := by omega
          subst hk0; simpa [BitVec.add_zero] using hni
  have hPresetMatch : Lantern.RISCV64.lantern_compute_epoch_at_slot.PresetMatch eCallee a.preset :=
    ⟨pv, hpv_mem, hpv_preset, hCImg⟩
  have hFixCallee : Lantern.RISCV64.lantern_compute_epoch_at_slot.fixEnv eCallee :=
    ⟨pv, hpv_mem, hCImg⟩
  obtain ⟨⟨fCallee, rCallee, hExecC⟩, hUniqueC⟩ :=
    Lantern.RISCV64.lantern_compute_epoch_at_slot.equal
      eCallee s5.mem aCallee hEntCallee ⟨⟨hFixCallee, hAdmCallee⟩, hPresetMatch⟩
  obtain ⟨hMatchC, hRetC⟩ := hUniqueC fCallee rCallee hExecC
  rcases hExecC with ⟨evsC, hWalkC, hrCallee⟩
  subst hrCallee
  have hCWin0 : RAMWindow (s5.reg 10#5) 8 := by
    rw [hA0_5]
    apply ramWindow_of_canRead8 e.canRead hCR (by unfold Fits; have := hEnt.2.1; unfold Fits at this; omega)
    intro j hj
    exact hadmBase.readPerm _ (addr_within_sub hEnt.2.1 (off := 48) (by omega) hj)
  have hCAlign0 : (s5.reg 10#5).toNat % 8 = 0 := by
    rw [hA0_5, addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := a.state + 48) (b := 2 ^ 64)
        (by have := hEnt.2.1; unfold Fits at this; omega)]
    have hs8 := hEnt.1; omega
  have hCCan0 : canReadSpan e.canRead (s5.reg 10#5) 8 = true := by
    rw [hA0_5]
    apply canReadSpan_of; intro j hj
    exact hadmBase.readPerm _ (addr_within_sub hEnt.2.1 (off := 48) (by omega) hj)
  -- Concrete 5-step execution of callee
  obtain ⟨mc1, hcs0, hCBoard1, hCAgree1⟩ :=
    callee_step_0 m5 s5 calleeBase a.preset hBoard5 hAgree5 hCWin hCAlign hCAllow12 hMem5_callee
      (by simpa [BitVec.add_zero] using hPc5) hCWin0 hCAlign0 hCCan0
  let cs1 := Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst0 s5
  have hcreg2 : Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨2#3⟩ = 10#5 := rfl
  have hcreg3 : Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨3#3⟩ = 11#5 := rfl
  have hcreg4 : Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨4#3⟩ = 12#5 := rfl
  have hcs1_def : cs1 = Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut (cpuAdvance s5 2) 12#5
      (Lantern.RISCV64.lantern_compute_epoch_at_slot.memRead64 s5.mem (s5.reg 10#5)) := by
    dsimp only [cs1, Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, cInst0]
    rw [hcreg2, hcreg4, show zero_extend (m := 64) ((0#5 : BitVec 5) +++ 0b000#3) = 0#64 from rfl,
      BitVec.add_zero]
    rfl
  have hCPc1 : cs1.pc = calleeBase + BitVec.ofNat 64 2 := by
    rw [hcs1_def]; simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuAdvance, hPc5]
  have hCMem1 : ∀ i < 10, cs1.mem (calleeBase + BitVec.ofNat 64 i) = (CalleeBytes a.preset)[i]!.toBitVec :=
    fun i hi => by
      rw [hcs1_def]
      simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuAdvance]
      exact hMem5_callee i hi
  obtain ⟨mc2, hcs1, hCBoard2, hCAgree2⟩ :=
    callee_step_1 mc1 cs1 calleeBase a.preset hCBoard1 hCAgree1 hCWin hCAlign hCAllow12 hCMem1 hCPc1
  let cs2 := Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU (cInst1 a.preset) cs1
  have hcs2_def : cs2 = Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut (cpuAdvance cs1 2) 12#5
      (cs1.reg 12#5 >>> (if a.preset = .mainnet then (5#6 : BitVec 6).toNat else (3#6 : BitVec 6).toNat)) := by
    cases hp : a.preset <;>
    simp [cs2, Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, hcreg4, hp, cpuAdvance] <;> rfl
  have hCPc2 : cs2.pc = calleeBase + BitVec.ofNat 64 4 := by
    rw [hcs2_def]
    simp only [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuAdvance,
      show (12#5 : Reg) ≠ 0#5 by decide, ↓reduceIte, hCPc1, BitVec.add_assoc]
    rfl
  have hCMem2 : ∀ i < 10, cs2.mem (calleeBase + BitVec.ofNat 64 i) = (CalleeBytes a.preset)[i]!.toBitVec :=
    fun i hi => by
      rw [hcs2_def]
      simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuAdvance]
      exact hCMem1 i hi
  have hCA1_2 : cs2.reg 11#5 = addr a.out := by
    have h1 : cs1.reg 11#5 = addr a.out := by
      rw [hcs1_def]
      simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, CPU.reg, cpuAdvance,
        show (11#5 : Reg) ≠ 0#5 by decide, show (11#5 : Reg) ≠ 12#5 by decide]
      exact hA1_5
    rw [hcs2_def]
    simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, CPU.reg, cpuAdvance,
      show (11#5 : Reg) ≠ 0#5 by decide, show (11#5 : Reg) ≠ 12#5 by decide]
    exact h1
  have hCWin2 : RAMWindow (cs2.reg 11#5) 8 := by
    rw [hCA1_2]
    apply ramWindow_of_canRead8 e.canRead hCR hEnt.2.2.2.1
    intro j hj
    exact (hadmBase.writePerm _ (addr_within_sub hEnt.2.2.2.1 (off := 0) (by omega) hj)).1
  have hCAlign2 : (cs2.reg 11#5).toNat % 8 = 0 := by
    rw [hCA1_2, addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := a.out) (b := 2 ^ 64)
        (by have hf := hEnt.2.2.2.1; unfold Fits at hf; omega)]
    exact hEnt.2.2.1
  obtain ⟨mc3, hcs2, hCBoard3, hCAgree3⟩ :=
    callee_step_2 mc2 cs2 calleeBase a.preset hCBoard2 hCAgree2 hCWin hCAlign hCAllow12 hCMem2 hCPc2
      hCWin2 hCAlign2
  let cs3 := Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst2 cs2
  have hcs3_def : cs3 = { cpuAdvance cs2 2 with
      mem := Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite64 cs2.mem (cs2.reg 11#5) (cs2.reg 12#5) } := by
    dsimp only [cs3, Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, cInst2]
    rw [hcreg3, hcreg4, show zero_extend (m := 64) ((0#5 : BitVec 5) +++ 0b000#3) = 0#64 from rfl,
      BitVec.add_zero]
    rfl
  have hCPc3 : cs3.pc = calleeBase + BitVec.ofNat 64 6 := by
    rw [hcs3_def]; simp only [cpuAdvance, hCPc2, BitVec.add_assoc]; rfl
  have hCMem3 : ∀ i < 10, cs3.mem (calleeBase + BitVec.ofNat 64 i) = (CalleeBytes a.preset)[i]!.toBitVec := by
    intro i hi
    have hwithin : Within calleeBase.toNat 10 (calleeBase + BitVec.ofNat 64 i) := by
      unfold Within
      have hnat : (calleeBase + BitVec.ofNat 64 i).toNat = calleeBase.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat]; omega
    have hnot : ∀ k < 8, calleeBase + BitVec.ofNat 64 i ≠ cs2.reg 11#5 + BitVec.ofNat 64 k := by
      intro k hk heq
      have hw : spec.writable m a (calleeBase + BitVec.ofNat 64 i) := by
        rw [heq, hCA1_2]
        exact addr_within_sub hEnt.2.2.2.1 (off := 0) (by omega) hk
      exact (hCProps _ hwithin).2.2.2 (hadmBase.writePerm _ hw).2
    have hnat_c2 : ∀ k < 8, BitVec.ofNat 64 ((cs2.reg 11#5).toNat + k) = cs2.reg 11#5 + BitVec.ofNat 64 k := by
      intro k hk; apply BitVec.eq_of_toNat_eq
      have hfit := hCWin2.noWrap
      rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hcs3_def]; dsimp only
    simp only [Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite64,
      Lantern.RISCV64.lantern_compute_epoch_at_slot.writeByteList,
      Lantern.RISCV64.lantern_compute_epoch_at_slot.storeBytes,
      Lantern.RISCV64.lantern_compute_epoch_at_slot.memWrite8,
      List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
      Nat.add_assoc, Nat.reduceAdd, List.foldl_cons, List.foldl_nil,
      Nat.add_zero, show BitVec.ofNat 64 (cs2.reg 11#5).toNat = cs2.reg 11#5 from by
        apply BitVec.eq_of_toNat_eq; simp,
      hnat_c2 1 (by omega), hnat_c2 2 (by omega),
      hnat_c2 3 (by omega), hnat_c2 4 (by omega), hnat_c2 5 (by omega),
      hnat_c2 6 (by omega), hnat_c2 7 (by omega)]
    have hn0 : calleeBase + BitVec.ofNat 64 i ≠ cs2.reg 11#5 := by
      simpa [BitVec.add_zero] using hnot 0 (by omega)
    simp only [hn0, hnot 1 (by omega), hnot 2 (by omega), hnot 3 (by omega),
      hnot 4 (by omega), hnot 5 (by omega), hnot 6 (by omega), hnot 7 (by omega), ↓reduceIte]
    exact hCMem2 i hi
  obtain ⟨mc4, hcs3, hCBoard4, hCAgree4⟩ :=
    callee_step_3 mc3 cs3 calleeBase a.preset hCBoard3 hCAgree3 hCWin hCAlign hCAllow12 hCMem3 hCPc3
  let cs4 := Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst3 cs3
  have hcs4_def : cs4 = Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut (cpuAdvance cs3 2) 10#5 0#64 := by
    simp [cs4, Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU, cpuAdvance]; rfl
  have hCPc4 : cs4.pc = calleeBase + BitVec.ofNat 64 8 := by
    rw [hcs4_def]; simp only [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuAdvance,
      show (10#5 : Reg) ≠ 0#5 by decide, ↓reduceIte, hCPc3, BitVec.add_assoc]; rfl
  have hCMem4 : ∀ i < 10, cs4.mem (calleeBase + BitVec.ofNat 64 i) = (CalleeBytes a.preset)[i]!.toBitVec :=
    fun i hi => by
      rw [hcs4_def]
      simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, cpuAdvance]
      exact hCMem3 i hi
  have hCRa4 : cs4.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
    have h1 : cs1.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
      rw [hcs1_def]
      simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, CPU.reg, cpuAdvance,
        show (1#5 : Reg) ≠ 0#5 by decide, show (1#5 : Reg) ≠ 12#5 by decide]
      exact hRa5
    have h2 : cs2.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
      rw [hcs2_def]
      simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, CPU.reg, cpuAdvance,
        show (1#5 : Reg) ≠ 0#5 by decide, show (1#5 : Reg) ≠ 12#5 by decide]
      exact h1
    have h3 : cs3.reg 1#5 = e.base + BitVec.ofNat 64 16 := by
      rw [hcs3_def]; exact h2
    rw [hcs4_def]
    simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, CPU.reg, cpuAdvance,
      show (1#5 : Reg) ≠ 0#5 by decide, show (1#5 : Reg) ≠ 10#5 by decide]
    exact h3
  have hCRa4Mod : (cs4.reg 1#5).toNat % 2 = 0 := by
    rw [hCRa4, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := 16) (b := 2 ^ 64) (by omega),
      Nat.mod_eq_of_lt (a := e.base.toNat + 16) (b := 2 ^ 64) (by omega)]
    omega
  obtain ⟨mc5, hcs4, hCBoard5, hCAgree5⟩ :=
    callee_step_4 mc4 cs4 calleeBase a.preset hCBoard4 hCAgree4 hCWin hCAlign hCAllow12 hCMem4 hCPc4 hCRa4Mod
  let cs5 := Lantern.RISCV64.lantern_compute_epoch_at_slot.stepCPU cInst4 cs4
  have hcs1_sp : cs1.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hcs1_def]
    simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, CPU.reg, cpuAdvance,
      show (2#5 : Reg) ≠ 0#5 by decide, show (2#5 : Reg) ≠ 12#5 by decide]
    exact hSp5
  have hcs2_sp : cs2.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hcs2_def]
    simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, CPU.reg, cpuAdvance,
      show (2#5 : Reg) ≠ 0#5 by decide, show (2#5 : Reg) ≠ 12#5 by decide]
    exact hcs1_sp
  have hcs3_sp : cs3.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by rw [hcs3_def]; exact hcs2_sp
  have hcs4_sp : cs4.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    rw [hcs4_def]
    simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, CPU.reg, cpuAdvance,
      show (2#5 : Reg) ≠ 0#5 by decide, show (2#5 : Reg) ≠ 10#5 by decide]
    exact hcs3_sp
  have hcs1_sail : Lantern.RISCV64.lantern_compute_epoch_at_slot.SailStep allow m5 s5 cInst0 mc1 cs1
      (Lantern.RISCV64.lantern_compute_epoch_at_slot.mkEv cInst0 s5) :=
    ⟨hcs0, ⟨hCAgree1.regs.pc, hCAgree1.regs.gprs⟩, hCAgree1.ram,
      ⟨hCBoard1.misa, hCBoard1.privilege, hCBoard1.status, hCBoard1.security,
        hCBoard1.pmpConfig, hCBoard1.pmpAddresses, hCBoard1.htif, hCBoard1.pma⟩, rfl, rfl⟩
  have hcs2_sail : Lantern.RISCV64.lantern_compute_epoch_at_slot.SailStep allow mc1 cs1 (cInst1 a.preset) mc2 cs2
      (Lantern.RISCV64.lantern_compute_epoch_at_slot.mkEv (cInst1 a.preset) cs1) :=
    ⟨hcs1, ⟨hCAgree2.regs.pc, hCAgree2.regs.gprs⟩, hCAgree2.ram,
      ⟨hCBoard2.misa, hCBoard2.privilege, hCBoard2.status, hCBoard2.security,
        hCBoard2.pmpConfig, hCBoard2.pmpAddresses, hCBoard2.htif, hCBoard2.pma⟩, rfl, rfl⟩
  have hcs3_sail : Lantern.RISCV64.lantern_compute_epoch_at_slot.SailStep allow mc2 cs2 cInst2 mc3 cs3
      (Lantern.RISCV64.lantern_compute_epoch_at_slot.mkEv cInst2 cs2) :=
    ⟨hcs2, ⟨hCAgree3.regs.pc, hCAgree3.regs.gprs⟩, hCAgree3.ram,
      ⟨hCBoard3.misa, hCBoard3.privilege, hCBoard3.status, hCBoard3.security,
        hCBoard3.pmpConfig, hCBoard3.pmpAddresses, hCBoard3.htif, hCBoard3.pma⟩, rfl, rfl⟩
  have hcs4_sail : Lantern.RISCV64.lantern_compute_epoch_at_slot.SailStep allow mc3 cs3 cInst3 mc4 cs4
      (Lantern.RISCV64.lantern_compute_epoch_at_slot.mkEv cInst3 cs3) :=
    ⟨hcs3, ⟨hCAgree4.regs.pc, hCAgree4.regs.gprs⟩, hCAgree4.ram,
      ⟨hCBoard4.misa, hCBoard4.privilege, hCBoard4.status, hCBoard4.security,
        hCBoard4.pmpConfig, hCBoard4.pmpAddresses, hCBoard4.htif, hCBoard4.pma⟩, rfl, rfl⟩
  have hcs5_sail : Lantern.RISCV64.lantern_compute_epoch_at_slot.SailStep allow mc4 cs4 cInst4 mc5 cs5
      (Lantern.RISCV64.lantern_compute_epoch_at_slot.mkEv cInst4 cs4) :=
    ⟨hcs4, ⟨hCAgree5.regs.pc, hCAgree5.regs.gprs⟩, hCAgree5.ram,
      ⟨hCBoard5.misa, hCBoard5.privilege, hCBoard5.status, hCBoard5.security,
        hCBoard5.pmpConfig, hCBoard5.pmpAddresses, hCBoard5.htif, hCBoard5.pma⟩, rfl, rfl⟩
  let evsC_concrete :=
    [Lantern.RISCV64.lantern_compute_epoch_at_slot.mkEv cInst0 s5,
     Lantern.RISCV64.lantern_compute_epoch_at_slot.mkEv (cInst1 a.preset) cs1,
     Lantern.RISCV64.lantern_compute_epoch_at_slot.mkEv cInst2 cs2,
     Lantern.RISCV64.lantern_compute_epoch_at_slot.mkEv cInst3 cs3,
     Lantern.RISCV64.lantern_compute_epoch_at_slot.mkEv cInst4 cs4]
  have hWalkC_concrete :
      Lantern.RISCV64.lantern_compute_epoch_at_slot.SailRun allow m5 s5 mc5 cs5 evsC_concrete :=
    .step _ _ _ _ _ _ _ _ _ rfl hcs1_sail
      (.step _ _ _ _ _ _ _ _ _ (by cases a.preset <;> rfl) hcs2_sail
        (.step _ _ _ _ _ _ _ _ _ rfl hcs3_sail
          (.step _ _ _ _ _ _ _ _ _ rfl hcs4_sail
            (.done _ _ _ _ _ _ rfl hcs5_sail))))
  have hWalkC_sail :
      Lantern.RISCV64.lantern_compute_epoch_at_slot.SailRun allow m5 s5 fCallee.sail fCallee.cpu evsC :=
    hWalkC
  obtain ⟨hmC_eq, hsC_eq, hevsC_eq0⟩ := callee_SailRun_unique hWalkC_sail hWalkC_concrete
  have hevsC_eq : evsC = [mkEvent s5 cInst0, mkEvent cs1 (cInst1 a.preset), mkEvent cs2 cInst2,
      mkEvent cs3 cInst3, mkEvent cs4 cInst4] := by
    rw [hevsC_eq0]
    simp only [evsC_concrete,
      ← mkEvent_eq_callee a.preset (Or.inl rfl),
      ← mkEvent_eq_callee a.preset (Or.inr (Or.inl rfl)),
      ← mkEvent_eq_callee a.preset (Or.inr (Or.inr (Or.inl rfl))),
      ← mkEvent_eq_callee a.preset (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      ← mkEvent_eq_callee a.preset (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  have hBoardC : ScalarBoard fCallee.sail := hmC_eq ▸ hCBoard5
  have hAgreeC : StateAgrees e.canRead fCallee.sail fCallee.cpu := by
    rw [hmC_eq, hsC_eq]; exact hCAgree5
  have hPcC : fCallee.cpu.pc = e.base + BitVec.ofNat 64 16 := by
    have h := hRetC.1
    change fCallee.cpu.pc = s5.reg 1#5 at h
    rw [h, hRa5]
  have hSpC : fCallee.cpu.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
    have h := hRetC.2 2 (by decide)
    change fCallee.cpu.reg 2#5 = s5.reg 2#5 at h
    rw [h, hSp5]
  have hSpC_eq_s1 : fCallee.cpu.reg 2#5 = s1.reg 2#5 := hSpC.trans hSp1_eq.symm
  have hMemC_stack : ∀ j < 8, fCallee.cpu.mem (s1.reg 2#5 + BitVec.ofNat 64 j) =
      (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := by
    intro j hj
    have hst := hSp1_stack j hj
    have hnw : ¬ComputeEpochAtSlot.spec.writable s5.mem aCallee (s1.reg 2#5 + BitVec.ofNat 64 j) := by
      intro hw
      have hw' : spec.writable m a (s1.reg 2#5 + BitVec.ofNat 64 j) := hw
      exact (hadmBase.stackApart _ hst).2.2 hw'
    have hu := hMatchC.unchanged (s1.reg 2#5 + BitVec.ofNat 64 j) hnw
      (by simp [ComputeEpochAtSlot.spec])
      (by intro hst; change stack eCallee _ at hst; unfold stack at hst; dsimp only [eCallee] at hst; omega)
    change fCallee.cpu.mem (s1.reg 2#5 + BitVec.ofNat 64 j) = s5.mem (s1.reg 2#5 + BitVec.ofNat 64 j) at hu
    rw [hu, hMem5_stack j hj]
  have hMemC_caller : ∀ i < 22, fCallee.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := by
    intro i hi
    have hnot : ¬ComputeEpochAtSlot.spec.writable s5.mem aCallee (e.base + BitVec.ofNat 64 i) := by
      intro hw
      have hw' : spec.writable m a (e.base + BitVec.ofNat 64 i) := hw
      apply hadmBase.dataApart _ hw'
      unfold image Within
      have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hnat, hText]; omega
    have hu := hMatchC.unchanged (e.base + BitVec.ofNat 64 i) hnot
      (by simp [ComputeEpochAtSlot.spec])
      (by intro hst; change stack eCallee _ at hst; unfold stack at hst; dsimp only [eCallee] at hst; omega)
    change fCallee.cpu.mem (e.base + BitVec.ofNat 64 i) = s5.mem (e.base + BitVec.ofNat 64 i) at hu
    rw [hu, hMem5_caller i hi]
  have ha0C : fCallee.cpu.reg 10#5 = (Status.OK : Addr) := by
    have h := hMatchC.result.1
    change (project eCallee fCallee.cpu evsC).status = 0 at h
    simp only [project] at h
    apply BitVec.eq_of_toNat_eq
    simpa [Status.OK] using h
  have hMemOutC : HoldsU64 fCallee.cpu.mem a.out (ref a.preset m a.state) := by
    have hu64_eq : u64At s5.mem (a.state + 48) = u64At m (a.state + beaconStateSlotOffset) := by
      apply readLE_eq_of_pointwise
      intro j hj
      have hin : Within a.state (beaconStateMinBytes a.preset) (addr (a.state + 48 + j)) := by
        unfold Within
        have hfit := hEnt.2.1; unfold Fits at hfit
        have hlt64 : a.state + 48 + j < 2 ^ 64 := by omega
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
        omega
      have hnst : ¬stack e (addr (a.state + 48 + j)) := fun hst => (hadmBase.stackApart _ hst).2.1 hin
      exact hMem5_outside_stack _ hnst
    have hu2 := hMatchC.result.2
    dsimp only [Lantern.Reference.ComputeEpochAtSlot.spec, project, aCallee] at hu2
    rw [ref_eq_computeEpochAtSlot, ← hu64_eq]
    exact hu2
  have hMemUnchC : ∀ p, ¬Within a.out 8 p → ¬stack e p → fCallee.cpu.mem p = m p := by
    intro p hnw hns
    have hnwC : ¬ComputeEpochAtSlot.spec.writable s5.mem aCallee p := hnw
    have hu := hMatchC.unchanged p hnwC
      (by simp [ComputeEpochAtSlot.spec])
      (by intro hst; change stack eCallee _ at hst; unfold stack at hst; dsimp only [eCallee] at hst; omega)
    change fCallee.cpu.mem p = s5.mem p at hu
    rw [hu, hMem5_outside_stack p hns]
  have hcs5_eq : fCallee.cpu = cpuStep cs4 cInst4 :=
    hsC_eq.trans (cpuStep_eq_callee a.preset (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hCRa4Mod).symm
  refine ⟨mc1, mc2, mc3, mc4, mc5, cs1, cs2, cs3, cs4, fCallee, evsC,
    hcs0, hcs1, hcs2, hcs3, hcs4,
    hCAgree1, hCAgree2, hCAgree3, hCAgree4, ?_, hmC_eq, hevsC_eq,
    hBoardC, hAgreeC, hPcC, hSpC, hSpC_eq_s1,
    hcs1_sp, hcs2_sp, hcs3_sp, hcs4_sp, hCA1_2,
    hMemC_stack, hMemC_caller, ?_, ha0C, hMemOutC, hMemUnchC,
    (cpuStep_eq_callee a.preset (Or.inl rfl) (by rw [hRa5, ← hCRa4]; exact hCRa4Mod)).symm,
    (cpuStep_eq_callee a.preset (Or.inr (Or.inl rfl)) (by
      have h1 : cs1.reg 1#5 = s5.reg 1#5 := by
        rw [hcs1_def]
        simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, CPU.reg, cpuAdvance,
          show (1#5 : Reg) ≠ 0#5 by decide, show (1#5 : Reg) ≠ 12#5 by decide]
      rw [h1, hRa5, ← hCRa4]; exact hCRa4Mod)).symm,
    (cpuStep_eq_callee a.preset (Or.inr (Or.inr (Or.inl rfl))) (by
      have h2 : cs2.reg 1#5 = cs1.reg 1#5 := by
        rw [hcs2_def]
        simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, CPU.reg, cpuAdvance,
          show (1#5 : Reg) ≠ 0#5 by decide, show (1#5 : Reg) ≠ 12#5 by decide]
      have h1 : cs1.reg 1#5 = s5.reg 1#5 := by
        rw [hcs1_def]
        simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, CPU.reg, cpuAdvance,
          show (1#5 : Reg) ≠ 0#5 by decide, show (1#5 : Reg) ≠ 12#5 by decide]
      rw [h2, h1, hRa5, ← hCRa4]; exact hCRa4Mod)).symm,
    (cpuStep_eq_callee a.preset (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by
      have h3 : cs3.reg 1#5 = cs2.reg 1#5 := by
        rw [hcs3_def]; rfl
      have h2 : cs2.reg 1#5 = cs1.reg 1#5 := by
        rw [hcs2_def]
        simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, CPU.reg, cpuAdvance,
          show (1#5 : Reg) ≠ 0#5 by decide, show (1#5 : Reg) ≠ 12#5 by decide]
      have h1 : cs1.reg 1#5 = s5.reg 1#5 := by
        rw [hcs1_def]
        simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.cpuPut, CPU.reg, cpuAdvance,
          show (1#5 : Reg) ≠ 0#5 by decide, show (1#5 : Reg) ≠ 12#5 by decide]
      rw [h3, h2, h1, hRa5, ← hCRa4]; exact hCRa4Mod)).symm,
    hcs5_eq⟩
  · rw [hsC_eq]; exact hCAgree5
  · intro r hr; exact hRetC.2 r hr

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hCP : HasCalleePreset e a.preset) (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ ms f evs,
      SailDWalk e.canRead 0 e.sail e.cpu ms f evs ∧
      evs.length = 13 ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 16) ∧
      (∃ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat = 16) ∧
      f.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      f.reg 10#5 = (Status.OK : Addr) ∧
      HoldsU64 f.mem a.out (ref a.preset m a.state) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem p = m p) ∧
      dataBytes e false evs =
        ((List.range 8).map (fun k => addr (a.state + 48) + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs = (List.range 8).map (fun k => addr a.out + BitVec.ofNat 64 k) ∧
      calls e evs = ["lantern_compute_epoch_at_slot"] := by
  obtain ⟨calleeBase, hi20, lo12, m1, m2, m3, m4, m5, s1, s2, s3, s4, s5,
    hText, _hEntryOff, hCR, _hExecEq, hCalleeName, _,
    hPlaced0, hBase4, hPad22, hPad23, hImgRead0, hCWin, hCAlign, hCAllow12, hCProps,
    hSpRange, hNoWrapBase, hNoWrapC,
    hs0, hs1, hs2, hs3, hs4, hAgree1, hAgree2, hAgree3, hAgree4, hAgree5, hBoard5,
    hPc5, hRa5, hSp5, hA0_5, hA1_5,
    hSp1_eq, hSp2_eq, hSp3_eq, hSp4_eq,
    hSp1_nat, hSp1_win, hSp1_align, hSp1_stack,
    hMem5_stack, hMem5_callee, hMem5_caller, hMem5_outside_stack,
    hTarget4, hTarget4Mod, hPres5, hs1_step, hs2_step, hs3_step, hs4_step, hs5_step⟩ :=
    eval_caller_prefix e m a hCP hadmBase hEnt
  obtain ⟨mc1, mc2, mc3, mc4, mc5, cs1, cs2, cs3, cs4, fCallee, evsC,
    hcs0, hcs1, hcs2, hcs3, hcs4,
    hCAgree1, hCAgree2, hCAgree3, hCAgree4, hCAgree5, hmC_eq, hevsC_eq,
    hBoardC, hAgreeC, hPcC, hSpC, hSpC_eq_s1,
    hcs1_sp, hcs2_sp, hcs3_sp, hcs4_sp, hCA2_a1,
    hMemC_stack, hMemC_caller, hRetC_pres, ha0C, hMemOutC, hMemUnchC,
    hcs1_step, hcs2_step, hcs3_step, hcs4_step, hcs5_step⟩ :=
    eval_callee_phase e m a hadmBase hEnt calleeBase hi20 lo12 m5 s1 s5
      hText hBase4 hCR hCWin hCAlign hCAllow12 hCProps hSpRange hNoWrapBase hNoWrapC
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
    step_5 fCallee.sail fCallee.cpu e.base hi20 lo12 hBoardC hAgreeC hPlaced0 hBase4
      hImgRead0 hMemC_caller hPcC hSpC_win hSpC_align hSpC_span
  let s6 := cpuStep fCallee.cpu inst5
  have hs6_def : s6 = cpuPut (cpuAdvance fCallee.cpu 2) 1#5 (read64Mem fCallee.cpu.mem (fCallee.cpu.reg 2#5)) := rfl
  have hPc6 : s6.pc = e.base + BitVec.ofNat 64 18 := by
    rw [hs6_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPcC, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 16 + BitVec.ofNat 64 2 = BitVec.ofNat 64 18 from by decide]
  have hMem6_caller : ∀ i < 22, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := by
    intro i hi; rw [hs6_def, cpuPut_mem, cpuAdvance_mem]; exact hMemC_caller i hi
  have hRa6 : s6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs6_def, cpuPut_reg]
    simp (config := {decide := true}) only [↓reduceIte]
    rw [hSpC_eq_s1]
    have hb := hMemC_stack
    have h0 := hb 0 (by omega); simp only [BitVec.add_zero] at h0
    have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
    have h4 := hb 4 (by omega); have h5 := hb 5 (by omega); have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
    rw [read64Mem, h0, h1, h2, h3, h4, h5, h6, h7]
    exact word64_bytes_roundtrip (e.cpu.reg 1#5)
  -- Step 6: c.addi sp, 16
  obtain ⟨m7, hs6, hBoard7, hAgree7⟩ :=
    step_6 m6 s6 e.base hi20 lo12 hBoard6 hAgree6 hPlaced0 hBase4 hImgRead0 hMem6_caller hPc6
  let s7 := cpuStep s6 inst6
  have hs7_def : s7 = cpuPut (cpuAdvance s6 2) 2#5 (s6.reg 2#5 + (0x10#6 : BitVec 6).signExtend 64) := rfl
  have hPc7 : s7.pc = e.base + BitVec.ofNat 64 20 := by
    rw [hs7_def]; simp (config := {decide := true}) only [cpuPut, writeRegCpu, cpuAdvance, hPc6, ↓reduceIte]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 18 + BitVec.ofNat 64 2 = BitVec.ofNat 64 20 from by decide]
  have hMem7_caller : ∀ i < 22, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := by
    intro i hi; rw [hs7_def, cpuPut_mem, cpuAdvance_mem]; exact hMem6_caller i hi
  have hMem7_eq : s7.mem = fCallee.cpu.mem := by
    rw [hs7_def, cpuPut_mem, cpuAdvance_mem, hs6_def, cpuPut_mem, cpuAdvance_mem]
  have hRa7 : s7.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs7_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hRa6
  have hRa7Mod : (s7.reg 1#5).toNat % 2 = 0 := by rw [hRa7]; exact hadmBase.raEven
  have hSp7 : s7.reg 2#5 = e.cpu.reg 2#5 := by
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 - 16#64 := by
      rw [hs6_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSpC
    rw [hs7_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs6_sp, show (0x10#6 : BitVec 6).signExtend 64 = 16#64 from by decide]
    bv_omega
  -- Step 7: c.jr ra
  obtain ⟨m8, hs7, _, hAgree8⟩ :=
    step_7 m7 s7 e.base hi20 lo12 hBoard7 hAgree7 hPlaced0 hBase4 hImgRead0 hPad22 hPad23 hMem7_caller hPc7 hRa7Mod
  let s8 := cpuStep s7 inst7
  have hs8_def : s8 = { s7 with pc := s7.reg 1#5 } := rfl
  let evsAll :=
    [mkEvent e.cpu inst0, mkEvent s1 inst1, mkEvent s2 inst2, mkEvent s3 (inst3 hi20), mkEvent s4 (inst4 lo12)] ++
    evsC ++
    [mkEvent fCallee.cpu inst5, mkEvent s6 inst6, mkEvent s7 inst7]
  have hWalkPost : SailDWalk e.canRead 0 fCallee.sail fCallee.cpu m8 s8
      [mkEvent fCallee.cpu inst5, mkEvent s6 inst6, mkEvent s7 inst7] :=
    .step rfl rfl hs5 rfl hAgree6
      (.step rfl rfl hs6 rfl hAgree7
        (.done rfl hs7 rfl hAgree8))
  have hWalkCallee : SailDWalk e.canRead 1 m5 s5 m8 s8
      (evsC ++ [mkEvent fCallee.cpu inst5, mkEvent s6 inst6, mkEvent s7 inst7]) := by
    rw [hevsC_eq]
    refine .step rfl rfl hcs0 hcs1_step hCAgree1
      (.step (by cases a.preset <;> rfl) (by cases a.preset <;> rfl) hcs1 hcs2_step hCAgree2
        (.step rfl rfl hcs2 hcs3_step hCAgree3
          (.step rfl rfl hcs3 hcs4_step hCAgree4
            (.ret rfl hcs4 hcs5_step (hmC_eq ▸ hAgreeC) (hmC_eq ▸ hWalkPost)))))
  have hWalkAll : SailDWalk e.canRead 0 e.sail e.cpu m8 s8 evsAll := by
    dsimp only [evsAll]
    exact .step rfl rfl hs0 hs1_step hAgree1
      (.step rfl rfl hs1 hs2_step hAgree2
        (.step rfl rfl hs2 hs3_step hAgree3
          (.step rfl rfl hs3 hs4_step hAgree4
            (.call rfl hs4 hs5_step hAgree5 hWalkCallee))))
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
    · rcases hev with rfl | rfl | rfl | rfl | rfl
      · simpa [mkEvent, hSp5] using hsub16
      · simpa [mkEvent, hcs1_sp] using hsub16
      · simpa [mkEvent, hcs2_sp] using hsub16
      · simpa [mkEvent, hcs3_sp] using hsub16
      · simpa [mkEvent, hcs4_sp] using hsub16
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
  · have hSpC_filt :
        ((List.range 8).map (fun k => fCallee.cpu.reg 2#5 + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩
      simp [show fCallee.cpu.reg 2#5 = s1.reg 2#5 from hSpC_eq_s1, hSp1_stack k hk]
    have hda_c0 : dataAccessesAt s5 cInst0 = [{ write := false, address := s5.reg 10#5, bytes := 8 }] := by
      simp only [dataAccessesAt, Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg, creg2reg_idx]
      rw [show zero_extend (m := 5) (1#1 +++ (2#3 : BitVec 3)) = 10#5 from rfl,
        show zero_extend (m := 64) ((0#5 : BitVec 5) +++ (0#3 : BitVec 3)) = 0#64 from rfl, BitVec.add_zero]
    have hda_c1 : dataAccessesAt cs1 (cInst1 a.preset) = [] := by cases a.preset <;> rfl
    have hda_c2 : dataAccessesAt cs2 cInst2 = [{ write := true, address := cs2.reg 11#5, bytes := 8 }] := by
      simp only [dataAccessesAt, Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses]
      rw [show Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨3#3⟩ = 11#5 from rfl,
        show zero_extend (m := 64) ((0#5 : BitVec 5) +++ 0b000#3) = 0#64 from rfl, BitVec.add_zero]
    have hda_c3 : dataAccessesAt cs3 cInst3 = [] := rfl
    have hda_c4 : dataAccessesAt cs4 cInst4 = [] := rfl
    have hda_i0 : dataAccessesAt e.cpu inst0 = [] := rfl
    have hda_i1 : dataAccessesAt s1 inst1 = [{ write := true, address := s1.reg 2#5, bytes := 8 }] := rfl
    have hda_i2 : dataAccessesAt s2 inst2 = [] := rfl
    have hda_i3 : dataAccessesAt s3 (inst3 hi20) = [] := rfl
    have hda_i4 : dataAccessesAt s4 (inst4 lo12) = [] := rfl
    have hda_i5 : dataAccessesAt fCallee.cpu inst5 = [{ write := false, address := fCallee.cpu.reg 2#5, bytes := 8 }] := rfl
    have hda_i6 : dataAccessesAt s6 inst6 = [] := rfl
    have hda_i7 : dataAccessesAt s7 inst7 = [] := rfl
    simp (config := {decide := true}) only [dataBytes, evsAll, hevsC_eq, mkEvent,
      hda_c0, hda_c1, hda_c2, hda_c3, hda_c4,
      hda_i0, hda_i1, hda_i2, hda_i3, hda_i4, hda_i5, hda_i6, hda_i7,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.filter_append, List.filter_cons, List.filter_nil, List.nil_append, List.append_nil,
      DataAccess.addresses, ↓reduceIte]
    rw [hSpC_filt, List.append_nil, hA0_5]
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
    have hda_c0 : dataAccessesAt s5 cInst0 = [{ write := false, address := s5.reg 10#5, bytes := 8 }] := by
      simp only [dataAccessesAt, Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses,
        Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg, creg2reg_idx]
      rw [show zero_extend (m := 5) (1#1 +++ (2#3 : BitVec 3)) = 10#5 from rfl,
        show zero_extend (m := 64) ((0#5 : BitVec 5) +++ (0#3 : BitVec 3)) = 0#64 from rfl, BitVec.add_zero]
    have hda_c1 : dataAccessesAt cs1 (cInst1 a.preset) = [] := by cases a.preset <;> rfl
    have hda_c2 : dataAccessesAt cs2 cInst2 = [{ write := true, address := cs2.reg 11#5, bytes := 8 }] := by
      simp only [dataAccessesAt, Lantern.RISCV64.lantern_compute_epoch_at_slot.dataAccesses]
      rw [show Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg ⟨3#3⟩ = 11#5 from rfl,
        show zero_extend (m := 64) ((0#5 : BitVec 5) +++ 0b000#3) = 0#64 from rfl, BitVec.add_zero]
    have hda_c3 : dataAccessesAt cs3 cInst3 = [] := rfl
    have hda_c4 : dataAccessesAt cs4 cInst4 = [] := rfl
    have hda_i0 : dataAccessesAt e.cpu inst0 = [] := rfl
    have hda_i1 : dataAccessesAt s1 inst1 = [{ write := true, address := s1.reg 2#5, bytes := 8 }] := rfl
    have hda_i2 : dataAccessesAt s2 inst2 = [] := rfl
    have hda_i3 : dataAccessesAt s3 (inst3 hi20) = [] := rfl
    have hda_i4 : dataAccessesAt s4 (inst4 lo12) = [] := rfl
    have hda_i5 : dataAccessesAt fCallee.cpu inst5 = [{ write := false, address := fCallee.cpu.reg 2#5, bytes := 8 }] := rfl
    have hda_i6 : dataAccessesAt s6 inst6 = [] := rfl
    have hda_i7 : dataAccessesAt s7 inst7 = [] := rfl
    simp (config := {decide := true}) only [dataBytes, evsAll, hevsC_eq, mkEvent,
      hda_c0, hda_c1, hda_c2, hda_c3, hda_c4,
      hda_i0, hda_i1, hda_i2, hda_i3, hda_i4, hda_i5, hda_i6, hda_i7,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.filter_append, List.filter_cons, List.filter_nil, List.nil_append, List.append_nil,
      DataAccess.addresses, ↓reduceIte]
    rw [hSp1_filt, List.nil_append, hCA2_a1]
    rw [List.filter_eq_self.mpr]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    exact hOut_ok k hk
  · have hT4 : targetAt s4 (inst4 lo12) = some calleeBase := by
      change some (Sail.BitVec.update (s4.reg 1#5 + lo12.signExtend 64) 0 0#1) = some calleeBase
      rw [sail_update_even _ hTarget4Mod, hTarget4]
    have ht_c0 : targetAt s5 cInst0 = none := rfl
    have ht_c1 : targetAt cs1 (cInst1 a.preset) = none := by cases a.preset <;> rfl
    have ht_c2 : targetAt cs2 cInst2 = none := rfl
    have ht_c3 : targetAt cs3 cInst3 = none := rfl
    have ht_c4 : targetAt cs4 cInst4 = none := rfl
    dsimp only [calls, evsAll]
    rw [hevsC_eq]
    dsimp only [mkEvent]
    rw [hT4, ht_c0, ht_c1, ht_c2, ht_c3, ht_c4]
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
  rcases hadm with ⟨⟨⟨_, hfix⟩, hadmBase⟩, hCP⟩
  obtain ⟨ms, f, evs, hWalk, hLen, hStkLe, _, hPcRet, hPresRet, hA0Ret, hMemOut,
    hMemUnch, hReads, hWrites, hCalls⟩ :=
    eval_fn e m a hCP hadmBase hEnt
  have hExecEq : e.execRun = SailDWalk e.canRead 0 := hCP.2.2.2.2.2.2.1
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
    simp only [project, hReads, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
    left; change Within a.state (beaconStateMinBytes a.preset) _
    have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    exact addr_within_sub hEnt.2.1 (off := 48) (by omega) hk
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
  rcases hadm1 with ⟨⟨_, hadm1_base⟩, hCP1⟩
  rcases hadm2 with ⟨⟨_, hadm2_base⟩, hCP2⟩
  obtain ⟨ms1, f1', evs1, hw1, hlen1, _, _, _, _, _, _, _, hreads1, hwrites1, hcalls1⟩ :=
    eval_fn e₁ m₁ a hCP1 hadm1_base he1
  obtain ⟨ms2, f2', evs2, hw2, hlen2, _, _, _, _, _, _, _, hreads2, hwrites2, hcalls2⟩ :=
    eval_fn e₂ m₂ a hCP2 hadm2_base he2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  have hExecEq1 : e₁.execRun = SailDWalk e₁.canRead 0 := hCP1.2.2.2.2.2.2.1
  have hExecEq2 : e₂.execRun = SailDWalk e₂.canRead 0 := hCP2.2.2.2.2.2.2.1
  rw [hExecEq1] at hw1'
  rw [hExecEq2] at hw2'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw1' hw1
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw2' hw2
  rcases hpub with ⟨hbase, htext, _, hbound, _, _, hsp, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [project, hreads1, hreads2]
    apply List.filter_congr
    intro p _
    have hsp' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hsp
    have hstk : stack e₁ p ↔ stack e₂ p := by simp [stack, hbound, hsp']
    have himg : image e₁ p ↔ image e₂ p := by simp [image, hbase, htext]
    rw [decide_eq_decide.mpr hstk, decide_eq_decide.mpr himg]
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
  [0x10#8, 0x61#8, 0x15#8, 0x82#8, 0x90#8, 0xe1#8, 0x01#8, 0x45#8, 0x82#8, 0x80#8]

private theorem nvCallerBytes_length : nvCallerBytes.length = 22 := rfl
private theorem nvCalleeBytes_length : nvCalleeBytes.length = 10 := rfl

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

private theorem nvCalleeBytes_eq (i : Nat) (hi : i < 10) :
    nvCalleeBytes[i]'hi = (CalleeBytes .mainnet)[i]!.toBitVec := by
  match i with
  | 0|1|2|3|4|5|6|7|8|9 => decide +revert
  | n + 10 => omega

private def nvBase : Addr := 0x80000000#64
private def nvCalleeBase : Addr := 0x80000100#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨.mainnet, 0x81000000, 0x82000000⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 22 then
    nvCallerBytes[p.toNat - 0x80000000]!
  else if 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 10 then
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
      else if r = 10#5 then addr nvArgs.state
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
  by_cases hc : 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 10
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
  have hCBytesLen : (CalleeBytes .mainnet).size = 10 := rfl
  let canWritePred : Addr → Nat → Bool := fun a n =>
    decide (RAMWindow a n ∧ ∀ k < n, ¬Within nvBase.toNat 22 (a + BitVec.ofNat 64 k) ∧
      ¬Within nvCalleeBase.toNat 10 (a + BitVec.ofNat 64 k))
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 16
      calleeName := fun a =>
        if a = nvCalleeBase then "lantern_compute_epoch_at_slot" else ""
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
    unfold entry Fits Apart nvArgs beaconStateMinBytes
    decide
  have hCP : HasCalleePreset e .mainnet := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => of_decide_eq_true h, rfl,
      nvCalleeBase, nvHi20, nvLo12, rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [e]
    · decide
    · unfold RAMWindow; rw [hnvCBase]; omega
    · decide
    · intro j hj
      exact decide_eq_true (by
        unfold RAMWindow
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hnvCBase,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega)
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
      have hi' : i < 10 := by simpa [hCBytesLen] using hi
      change nvMem (nvCalleeBase + BitVec.ofNat 64 i) = (CalleeBytes .mainnet)[i]!.toBitVec
      have hnat : (nvCalleeBase + BitVec.ofNat 64 i).toNat = 0x80000100 + i := by
        simp [nvCalleeBase]; omega
      have hc : 0x80000100 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000100 + 10 := by omega
      have hnc : ¬(0x80000000 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000000 + 22) := by omega
      dsimp only [nvMem]
      rw [hnat]
      simp only [hnc, hc, and_self, ↓reduceIte]
      have hlen : i < nvCalleeBytes.length := by rw [nvCalleeBytes_length]; exact hi'
      rw [show 0x80000100 + i - 0x80000100 = i by omega, list_getElem!_eq nvCalleeBytes i hlen]
      exact nvCalleeBytes_eq i hi'
  refine ⟨e, nvMem, nvArgs, hentry, ⟨⟨⟨.mainnet, hCP⟩, ?_⟩, hCP⟩⟩
  refine ⟨nvSail_board, nvSail_view,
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
  · simp only [spec, stackBytes]; change 0x80000000 + 16 ≤ (nvCpu.reg 2).toNat ∧ (nvCpu.reg 2).toNat ≤ 0x100000000
    rw [hnvReg2, hnvSp]; omega
  · intro p hst
    simp only [e, stack, hnvReg2, nvArgs, spec, stackBytes, readable, writable, Within, image, hBytesLen, beaconStateMinBytes] at hst ⊢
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
    simp only [spec, readable, Within, nvArgs, beaconStateMinBytes] at hr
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

end Lantern.Proofs.RISCV64.lantern_get_current_epoch

namespace Lantern.RISCV64.lantern_get_current_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetCurrentEpoch.Args :=
  Lantern.Proofs.RISCV64.lantern_get_current_epoch.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.GetCurrentEpoch.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_get_current_epoch.stepBound

theorem equal :
    Lantern.Reference.GetCurrentEpoch.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_get_current_epoch.equal

theorem publicTrace :
    Lantern.Reference.GetCurrentEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_get_current_epoch.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.GetCurrentEpoch.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_get_current_epoch.nonVacuity

end Lantern.RISCV64.lantern_get_current_epoch
end
