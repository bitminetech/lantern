import LanternReference.U256Lo
import LanternReference.IsValidTerminalPowBlock
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_u256_loImage
import LanternModels.RISCV64.lantern_is_valid_terminal_pow_blockImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_u256_lo.Equal

/-!
RISC-V (`RV64GC`, LP64D) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_is_valid_terminal_pow_block` (`bellatrix`, `mainnet` and `minimal`),
composing `Lantern.RISCV64.lantern_u256_lo.equal` across the two `auipc`+`jalr` call sites at
`+0x14` and `+0x2e`.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_valid_terminal_pow_block

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_valid_terminal_pow_block
open Lantern.Reference
open Lantern.Reference.IsValidTerminalPowBlock
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.IsValidTerminalPowBlock.spec

def argsList (a : Args) : List Nat :=
  [a.block, a.parent, a.config, a.out]

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 96

/-! ## Linked Image & Concrete Caller Instructions -/

private theorem bytes0_size : bytes0.size = 74 := by decide

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| 0x00000097#32

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| 0x000080e7#32

def linkedByte (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12) (i : Nat) :
    BitVec 8 :=
  if 20 ≤ i ∧ i < 24 then (auipcWord hi1).extractLsb' (8 * (i - 20)) 8
  else if 24 ≤ i ∧ i < 28 then (jalrWord lo1).extractLsb' (8 * (i - 24)) 8
  else if 46 ≤ i ∧ i < 50 then (auipcWord hi2).extractLsb' (8 * (i - 46)) 8
  else if 50 ≤ i ∧ i < 54 then (jalrWord lo2).extractLsb' (8 * (i - 50)) 8
  else bytes0[i]!.toBitVec

private abbrev i00 : instruction := .Make_instruction_C (.C_ADDI16SP 60#6)
private abbrev i01 : instruction := .Make_instruction_C (.C_SDSP (6#6, .Regidx 1#5))
private abbrev i02 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5))
private abbrev i03 : instruction := .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5))
private abbrev i04 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 12#5))
private abbrev i05 : instruction := .Make_instruction_C (.C_SDSP (3#6, .Regidx 13#5))
private abbrev i06 : instruction := .Make_instruction_I (.ITYPE (64#12, .Regidx 10#5, .Regidx 10#5, .ADDI))
private abbrev i07 : instruction := .Make_instruction_I (.ITYPE (952#12, .Regidx 12#5, .Regidx 11#5, .ADDI))
private abbrev i08 (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
private abbrev i09 (lo : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
private abbrev i10 : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 10#5, .Regidx 10#5, .XORI))
private abbrev i11 : instruction := .Make_instruction_C (.C_SDSP (4#6, .Regidx 10#5))
private abbrev i12 : instruction := .Make_instruction_C (.C_LDSP (1#6, .Regidx 10#5))
private abbrev i13 : instruction := i06
private abbrev i14 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 11#5))
private abbrev i15 : instruction := .Make_instruction_I (.ITYPE (952#12, .Regidx 11#5, .Regidx 11#5, .ADDI))
private abbrev i16 (hi : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
private abbrev i17 (lo : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
private abbrev i18 : instruction := .Make_instruction_C (.C_LDSP (4#6, .Regidx 5#5))
private abbrev i19 : instruction := .Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 10#5, .Regidx 10#5, .AND))
private abbrev i20 : instruction := .Make_instruction_C (.C_LDSP (3#6, .Regidx 6#5))
private abbrev i21 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 10#5, .Regidx 6#5, 8))
private abbrev i22 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i23 : instruction := .Make_instruction_C (.C_LDSP (6#6, .Regidx 1#5))
private abbrev i24 : instruction := .Make_instruction_C (.C_ADDI16SP 4#6)
private abbrev i25 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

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

def isCall : instruction → Bool
  | .Make_instruction_J (.JALR (_, .Regidx 1#5, .Regidx 1#5)) => true
  | _ => false

def isRet : instruction → Bool := isRetIns

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (6#6, .Regidx 1#5)) => [⟨true, s.reg 2#5 + 48#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5)) => [⟨true, s.reg 2#5, 8⟩]
  | .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5)) => [⟨true, s.reg 2#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 12#5)) => [⟨true, s.reg 2#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (3#6, .Regidx 13#5)) => [⟨true, s.reg 2#5 + 24#64, 8⟩]
  | .Make_instruction_C (.C_SDSP (4#6, .Regidx 10#5)) => [⟨true, s.reg 2#5 + 32#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 10#5)) => [⟨false, s.reg 2#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 11#5)) => [⟨false, s.reg 2#5 + 16#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 5#5)) => [⟨false, s.reg 2#5 + 32#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (3#6, .Regidx 6#5)) => [⟨false, s.reg 2#5 + 24#64, 8⟩]
  | .Make_instruction_C (.C_LDSP (6#6, .Regidx 1#5)) => [⟨false, s.reg 2#5 + 48#64, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 10#5, .Regidx 6#5, 8)) => [⟨true, s.reg 6#5, 8⟩]
  | i => Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt s i

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP imm6) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + ((imm6.signExtend 12 <<< 4).signExtend 64))
  | .Make_instruction_C (.C_SDSP (6#6, .Regidx 1#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 48#64) (s.reg 1#5) }
  | .Make_instruction_C (.C_SDSP (0#6, .Regidx 10#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5) (s.reg 10#5) }
  | .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 8#64) (s.reg 11#5) }
  | .Make_instruction_C (.C_SDSP (2#6, .Regidx 12#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 16#64) (s.reg 12#5) }
  | .Make_instruction_C (.C_SDSP (3#6, .Regidx 13#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 24#64) (s.reg 13#5) }
  | .Make_instruction_C (.C_SDSP (4#6, .Regidx 10#5)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 32#64) (s.reg 10#5) }
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .XORI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 ^^^ imm.signExtend 64)
  | .Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)) =>
      { cpuPut s 1#5 (cpuAdvance s 4).pc with
        pc := Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1 }
  | .Make_instruction_C (.C_LDSP (1#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 (read64Mem s.mem (s.reg 2#5 + 8#64))
  | .Make_instruction_C (.C_LDSP (2#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 2#5 + 16#64))
  | .Make_instruction_C (.C_LDSP (4#6, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 (read64Mem s.mem (s.reg 2#5 + 32#64))
  | .Make_instruction_C (.C_LDSP (3#6, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 6#5 (read64Mem s.mem (s.reg 2#5 + 24#64))
  | .Make_instruction_C (.C_LDSP (6#6, .Regidx 1#5)) =>
      cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 48#64))
  | .Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 10#5, .Regidx 10#5, .AND)) =>
      cpuPut (cpuAdvance s 4) 10#5 (s.reg 10#5 &&& s.reg 5#5)
  | .Make_instruction_S (.STORE (0#12, .Regidx 10#5, .Regidx 6#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 6#5) (s.reg 10#5) }
  | .Make_instruction_C (.C_LI (imm, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 (imm.signExtend 64)
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | i => Lantern.Proofs.RISCV64.lantern_u256_lo.cpuStep s i

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i,
    match i with
    | .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5)) =>
        some (s.reg 1#5 + lo12.signExtend 64)
    | _ => none⟩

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

private theorem isCall_isRet_false {i : instruction} (hc : isCall i = true) (hr : isRet i = true) :
    False := by
  cases i with
  | Make_instruction_J j =>
    cases j with
    | JALR y =>
      rcases y with ⟨_, _, rd⟩
      cases rd with
      | Regidx rv =>
        by_cases h1 : rv = 1#5
        · simp [isRet, isRetIns, h1] at hr
        · simp [isCall, h1] at hc
    | JAL _ => simp [isCall] at hc
  | _ => simp [isCall] at hc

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
      exact False.elim (isCall_isRet_false hCall₂ hRet₁)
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
      exact False.elim (isCall_isRet_false hCall₂ hRet₁)
    | step _ hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      rw [hRet₁] at hRet₂; cases hRet₂
  | call hCall₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | done hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact False.elim (isCall_isRet_false hCall₁ hRet₂)
    | ret hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact False.elim (isCall_isRet_false hCall₁ hRet₂)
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

private theorem saildwalk_compose_call {canRead : Addr → Nat → Bool}
    {m_final : SailMachine} {s_final : CPU} {evs_after : List Event} :
    ∀ {d : Nat} {m₁ m₂ : SailMachine} {s₁ s₂ : CPU} {evs : List Event} {k : Nat},
      1 ≤ k →
      SailDWalk canRead d m₁ s₁ m₂ s₂ evs →
      SailDWalk canRead (k - 1) m₂ s₂ m_final s_final evs_after →
      SailDWalk canRead (d + k) m₁ s₁ m_final s_final (evs ++ evs_after) := by
  intro d m₁ m₂ s₁ s₂ evs k hk hw hafter
  induction hw generalizing k with
  | done hRet hRun hCpu hAg =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show k' + 1 - 1 = k' by omega] at hafter
    rw [show 0 + (k' + 1) = k' + 1 by omega]
    exact .ret hRet hRun hCpu hAg hafter
  | ret hRet hRun hCpu hAg _ ih =>
    have hsub := ih hk hafter
    rw [Nat.add_right_comm]
    exact SailDWalk.ret hRet hRun hCpu hAg hsub
  | call hCall hRun hCpu hAg _ ih =>
    have hsub := ih hk hafter
    rw [Nat.add_right_comm] at hsub
    exact SailDWalk.call hCall hRun hCpu hAg hsub
  | step hCall hRet hRun hCpu hAg _ ih =>
    exact .step hCall hRet hRun hCpu hAg (ih hk hafter)

private abbrev CalleeBytes := Lantern.Models.RISCV64.lantern_u256_lo.bytes0

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  ∃ c1Base : Addr, ∃ hi1 : BitVec 20, ∃ lo1 : BitVec 12, ∃ hi2 : BitVec 20, ∃ lo2 : BitVec 12,
    relocations0 = [
      ⟨0x14, "lantern_u256_lo", "R_RISCV_CALL_PLT"⟩,
      ⟨0x2e, "lantern_u256_lo", "R_RISCV_CALL_PLT"⟩
    ] ∧
    e.calleeName c1Base = "lantern_u256_lo" ∧
    (e.base + 20#64 + (hi1.signExtend 64 <<< 12)) + lo1.signExtend 64 = c1Base ∧
    (e.base + 46#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = c1Base ∧
    e.placed = (RAMWindow e.base 76 ∧ e.base.toNat % 4 = 0 ∧
      e.canRead (e.base + 74#64) 1 = true ∧ e.canRead (e.base + 75#64) 1 = true ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
    RAMWindow c1Base 40 ∧ c1Base.toNat % 4 = 0 ∧
    (∀ p, Within c1Base.toNat 40 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true) ∧
    (∀ i < CalleeBytes.size,
      e.cpu.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte i)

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
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]; simpa using or_add_of_lt (a := hi20.toNat) (b := 0x97) (k := 12) (by omega)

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

private theorem auipc_extract_lt12 (hi20 : BitVec 20) (hi lo : Nat) (hhi : hi < 12) (hle : lo ≤ hi) :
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

private theorem jalr_extract_lt20 (lo12 : BitVec 12) (hi lo : Nat) (hhi : hi < 20) (hle : lo ≤ hi) :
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

private theorem auipc_ne_11_0 (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 11 0 == 0x017#12) = false := by
  rw [auipc_extract_lt12 hi20 11 0 (by omega) (by omega)]; rfl

private theorem auipc_ne_ntl (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 19 0 == 0x00033#20) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, auipcWord_toNat] at h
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
    (ext_decode (auipcWord hi20)).run s = .ok (i08 hi20) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    show ∀ st, (encdec_uop_backwards 23#7).run st = .ok .AUIPC st from fun _ => rfl,
    auipc_ne_24595, auipc_ne_ntl, auipc_ne_32, auipc_ne_11_0,
    auipc_reg1, auipc_op, auipc_extract_31_12, Bool.and_false, ite_false, ite_true]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_jalr (s : SailMachine) (b : ScalarBoard s) (lo12 : BitVec 12) :
    (ext_decode (jalrWord lo12)).run s = .ok (i09 lo12) s := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_ntl, jalr_ne_pause, jalr_ne_lpad,
    jalr_extract_19_15, jalr_extract_14_12, jalr_extract_11_7,
    jalr_extract_6_0, jalr_extract_31_20, Bool.and_false, ite_false, ite_true]

private theorem dec_i00 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7139#16).run s = .ok i00 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i00
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_i01 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xf806#16).run s = .ok i01 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i01
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_i02 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe02a#16).run s = .ok i02 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i02
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_i03 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe42e#16).run s = .ok i03 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i03
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_i04 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe832#16).run s = .ok i04 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i04
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_i05 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xec36#16).run s = .ok i05 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i05
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_i06 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x04050513#32).run s = .ok i06 s := by
  unfold ext_decode encdec_backwards i06
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_i07 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x3b860593#32).run s = .ok i07 s := by
  unfold ext_decode encdec_backwards i07
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_i10 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00154513#32).run s = .ok i10 s := by
  unfold ext_decode encdec_backwards i10
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_i11 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xf02a#16).run s = .ok i11 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i11
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_i12 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6522#16).run s = .ok i12 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i12
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

private theorem dec_i14 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x65c2#16).run s = .ok i14 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_i15 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x3b858593#32).run s = .ok i15 s := by
  unfold ext_decode encdec_backwards i15
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_i18 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7282#16).run s = .ok i18 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i18
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_i19 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00557533#32).run s = .ok i19 s := by
  unfold ext_decode encdec_backwards i19
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_i20 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6362#16).run s = .ok i20 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i20
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_i21 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00a33023#32).run s = .ok i21 s := by
  unfold ext_decode encdec_backwards i21
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off s b.bare, run_dec_reg, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec_i22 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok i22 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i22
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_i23 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x70c2#16).run s = .ok i23 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i23
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

private theorem dec_i24 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6121#16).run s = .ok i24 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i24
  simp (config := {decide := true}) [run_andM,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_jr (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok i25 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i25
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne_regidx, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok s b.bare]

/-! ## Generic Helper Lemmas -/

private theorem getLsbD_bvAppend {n m : Nat} (x : BitVec n) (y : BitVec m) (k : Nat) :
    (x.append y).getLsbD k = if k < m then y.getLsbD k else x.getLsbD (k - m) :=
  BitVec.getLsbD_append

private theorem word32_bytes_roundtrip (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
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
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
  have h : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases h with h | h | h | h | h | h | h | h
  · simp [show k < 8 by omega]
  · simp [show ¬(k < 8) by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show k - 8 - 8 < 8 by omega, show 16 + (k - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 < 8 by omega, show 24 + (k - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 < 8 by omega, show 32 + (k - 8 - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (k - 8 - 8 - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 48 + (k - 8 - 8 - 8 - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 56 + (k - 8 - 8 - 8 - 8 - 8 - 8 - 8) = k by omega]

private theorem read16_linked (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (off : Nat) (hoff : off + 2 ≤ 74)
    (hcode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      (linkedByte hi1 lo1 hi2 lo2 (off + 1)).append (linkedByte hi1 lo1 hi2 lo2 off) := by
  rw [readValue_two, read16Mem]
  have h0 := hcode off (by omega)
  have h1 : s.mem ((base + BitVec.ofNat 64 off) + 1#64) = linkedByte hi1 lo1 hi2 lo2 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcode (off + 1) (by omega)
  rw [h0, h1]

private theorem read32_linked (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12) (off : Nat) (hoff : off + 4 ≤ 74)
    (hcode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      (((linkedByte hi1 lo1 hi2 lo2 (off + 3)).append (linkedByte hi1 lo1 hi2 lo2 (off + 2))).append
        (linkedByte hi1 lo1 hi2 lo2 (off + 1))).append (linkedByte hi1 lo1 hi2 lo2 off) := by
  rw [readValue_four, read32Mem]
  have hb (k : Nat) (hk : k < 4) :
      s.mem ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k) = linkedByte hi1 lo1 hi2 lo2 (off + k) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcode (off + k) (by omega)
  have h0 : s.mem (base + BitVec.ofNat 64 off) = linkedByte hi1 lo1 hi2 lo2 off := by simpa using hb 0 (by omega)
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ n : Nat, (∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) → canReadSpan canRead a n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), canReadSpan_of n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]; exact h (j + 1) (by omega)

private theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
    (hNoWrap : a.toNat + 8 ≤ 2 ^ 64)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hc : ∀ j < 8, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow a 8 := by
  have w0 := hrw (a + 0#64) (hc 0 (by omega))
  have w7 := hrw (a + 7#64) (hc 7 (by omega))
  rw [BitVec.add_zero] at w0
  have h7 : (a + 7#64).toNat = a.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at w0 w7 ⊢; rw [h7] at w7; exact ⟨w0.1, by omega⟩

private theorem mod2_base_add (base : Addr) (off : Nat) (halign : base.toNat % 4 = 0)
    (heven : off % 2 = 0) (hfit : base.toNat + off < 2 ^ 64) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt hfit]; omega

private theorem mod4_of_aligned4 (pc : Addr) (h : is_aligned_vaddr (.Virtaddr pc) 4 = true) :
    pc.toNat % 4 = 0 := by
  have hal : (pc.toNat : Int).tmod 4 = 0 := by
    simpa [is_aligned_vaddr, is_aligned_paddr, Sail.BitVec.toNatInt] using h
  have ht : (Int.ofNat pc.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (pc.toNat % 4) := Int.ofNat_tmod _ 4
  change (Int.ofNat pc.toNat).tmod (↑(4 : Nat) : Int) = 0 at hal
  rw [ht] at hal; exact Int.ofNat.inj hal

private theorem unaligned_mod4_false (base : Addr) (off : Nat) (halign : base.toNat % 4 = 0)
    (hoff2 : off % 4 = 2) (hfit : base.toNat + off < 2 ^ 64) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true → False := by
  intro h; have := mod4_of_aligned4 _ h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt hfit] at this
  omega

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hbit : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; exact decide_eq_false (by omega)
  simp [Sail.BitVec.access, hbit]

private theorem sail_update_even (a : Addr) (h : a.toNat % 2 = 0) :
    Sail.BitVec.update a 0 0#1 = a := by
  have hbit : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; exact decide_eq_false (by omega)
  apply BitVec.eq_of_getElem_eq; intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hbit]
  · have hmask : (18446744073709551614#64)[i] = true := by revert hi hne; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hmask]

private theorem mask1_eq_of_even (a : Addr) (h : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  by_cases h0 : i = 0
  · subst h0
    have ha0 : a[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; exact decide_eq_false (by omega)
    simp [ha0]
  · have hm : (~~~(1 : Addr))[i] = true := by revert hi h0; revert i; decide
    simp [show (18446744073709551614#64 : BitVec 64)[i] = true from hm]

private theorem cpuPut_reg_self (s : CPU) {d : Reg} (hd : d ≠ 0#5) (v : Addr) :
    (cpuPut s d v).reg d = v := by rw [cpuPut_reg]; simp [hd]

private theorem cpuPut_reg_other (s : CPU) {d r : Reg} (hne : r ≠ d) (v : Addr) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · simp [hr0, hne]

private theorem signExtend_6_12_64 (imm : BitVec 6) :
    (imm.signExtend 12 : BitVec 12).signExtend 64 = imm.signExtend 64 := by
  revert imm; decide

private theorem zreg_eq : zreg = .Regidx 0#5 := congrArg regidx.Regidx (by decide)

private theorem addr_add_nat (base off : Nat) (h : base + off < 2 ^ 64) :
    addr base + BitVec.ofNat 64 off = addr (base + off) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem addr_within_sub {base len off j : Nat} (hFits : Fits base len)
    (hOff : off + 8 ≤ len) (hj : j < 8) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hFits
  have h1 : addr (base + off) + BitVec.ofNat 64 j = addr (base + off + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : base + off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base + off + j < 2 ^ 64)]
  rw [h1]; unfold Within addr
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base + off + j < 2 ^ 64)]
  omega

private theorem bv64_add_add (b : BitVec 64) (x y z : Nat) (h : x + y = z) :
    (b + BitVec.ofNat 64 x) + BitVec.ofNat 64 y = b + BitVec.ofNat 64 z := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_sub64_add_off (sp : BitVec 64) (off k : Nat) (h : off + k = 64) :
    (sp - 64#64) + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 k := by
  have h64 : (64#64 : BitVec 64) = BitVec.ofNat 64 off + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : off + k < 2 ^ 64)]
    omega
  rw [← BitVec.add_sub_cancel ((sp - 64#64) + BitVec.ofNat 64 off) (BitVec.ofNat 64 k),
    BitVec.add_assoc, ← h64, BitVec.sub_add_cancel]

private theorem bv64_sub_add_j (sp : BitVec 64) (off k j : Nat) (h : k + off = 64) :
    sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j = sp - 64#64 + BitVec.ofNat 64 (off + j) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, bv64_sub64_add_off sp off k (by omega)]

private theorem bv64_sub64_add64 (sp : BitVec 64) :
    (sp - 64#64) + 64#64 = sp := BitVec.sub_add_cancel sp 64#64

private theorem bv64_sub64_sub_self_toNat (sp : BitVec 64) (_h64 : 64 ≤ sp.toNat) :
    (sp - (sp - 64#64)).toNat = 64 := by
  have h1 : sp - (sp - 64#64) = 64#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := sp.isLt; omega
  rw [h1]; rfl

private theorem read64Mem_store64Mem (m : Lantern.Reference.Memory) (a v : BitVec 64) :
    read64Mem (store64Mem m a v) a = v := by
  unfold read64Mem store64Mem
  have hneq : ∀ {i j : Nat}, i < 8 → j < 8 → i ≠ j → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
    intro i j hi hj hne heq
    have h0 := congrArg BitVec.toNat (congrArg (fun x => x - a) heq)
    simp only [show ∀ x : BitVec 64, a + x - a = x from fun x => by
      rw [BitVec.add_comm a x, BitVec.add_sub_cancel],
      BitVec.toNat_ofNat] at h0
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h0; exact hne h0
  simp [hneq]
  exact word64_bytes_roundtrip v

private theorem store64Mem_outside (m : Lantern.Reference.Memory) (a v p : BitVec 64)
    (h : ∀ j < 8, p ≠ a + BitVec.ofNat 64 j) :
    store64Mem m a v p = m p := by
  unfold store64Mem
  have h0 : p ≠ a := by simpa using h 0 (by omega)
  simp [h 7 (by omega), h 6 (by omega), h 5 (by omega), h 4 (by omega),
    h 3 (by omega), h 2 (by omega), h 1 (by omega), h0]

private theorem store64Mem_read64Mem_disjoint (m : Lantern.Reference.Memory) (a1 a2 v : BitVec 64)
    (h : ∀ j < 8, ∀ k < 8, a2 + BitVec.ofNat 64 j ≠ a1 + BitVec.ofNat 64 k) :
    read64Mem (store64Mem m a1 v) a2 = read64Mem m a2 := by
  unfold read64Mem
  have hr (j : Nat) (hj : j < 8) : store64Mem m a1 v (a2 + BitVec.ofNat 64 j) = m (a2 + BitVec.ofNat 64 j) :=
    store64Mem_outside m a1 v _ (fun k hk => h j hj k hk)
  have h0 : store64Mem m a1 v a2 = m a2 := by simpa using hr 0 (by omega)
  have h1 := hr 1 (by omega); have h2 := hr 2 (by omega); have h3 := hr 3 (by omega)
  have h4 := hr 4 (by omega); have h5 := hr 5 (by omega); have h6 := hr 6 (by omega); have h7 := hr 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem store64Mem_within_outside (m : Lantern.Reference.Memory) (base len : Nat) (hFits : Fits base len)
    (v : BitVec 64) (p : BitVec 64) (hNot : ¬Within base len p) (hle : 8 ≤ len) :
    store64Mem m (addr base) v p = m p := by
  apply store64Mem_outside; intro j hj heq; apply hNot; rw [heq]
  simpa using addr_within_sub (off := 0) hFits (by omega) hj

private theorem u64At_eq_bytes (m : Lantern.Reference.Memory) (a : Nat) :
    u64At m a =
      (byteAt m a).toNat + 256 * ((byteAt m (a + 1)).toNat +
      256 * ((byteAt m (a + 2)).toNat + 256 * ((byteAt m (a + 3)).toNat +
      256 * ((byteAt m (a + 4)).toNat + 256 * ((byteAt m (a + 5)).toNat +
      256 * ((byteAt m (a + 6)).toNat + 256 * ((byteAt m (a + 7)).toNat + 256 * 0))))))) := by
  unfold u64At readLE; rfl

private theorem holdsU64_store64Mem (m : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8) (v : BitVec 64)
    (hv : v.toNat = 0 ∨ v.toNat = 1) :
    HoldsU64 (store64Mem m (addr a) v) a v.toNat := by
  have hmem : ∀ j < 8, store64Mem m (addr a) v (addr (a + j)) = v.extractLsb' (8 * j) 8 := by
    intro j hj
    have heq : addr (a + j) = addr a + BitVec.ofNat 64 j := (addr_add_nat a j (by unfold Fits at hfit; omega)).symm
    rw [heq]
    have hneq : ∀ {i k : Nat}, i < 8 → k < 8 → i ≠ k →
        addr a + BitVec.ofNat 64 i ≠ addr a + BitVec.ofNat 64 k := by
      intro i k hi hk hne he
      have h0 := congrArg BitVec.toNat (congrArg (fun x => x - addr a) he)
      simp only [show ∀ x : BitVec 64, addr a + x - addr a = x from fun x => by
        rw [BitVec.add_comm (addr a) x, BitVec.add_sub_cancel],
        BitVec.toNat_ofNat] at h0
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h0; exact hne h0
    unfold store64Mem
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hneq, show addr a + 0#64 = addr a from BitVec.add_zero _]
  have hbytes : ∀ j < 8, (byteAt (store64Mem m (addr a) v) (a + j)).toNat = if j = 0 then v.toNat else 0 := by
    intro j hj
    change (store64Mem m (addr a) v (addr (a + j))).toNat = _
    rw [hmem j hj]
    rcases hv with h0 | h1
    · have hv0 : v = 0#64 := BitVec.eq_of_toNat_eq h0
      rw [hv0]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have hv1 : v = 1#64 := BitVec.eq_of_toNat_eq h1
      rw [hv1]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨by rcases hv with h0 | h1 <;> omega, ?_⟩
  rw [u64At_eq_bytes]
  have hb0 : (byteAt (store64Mem m (addr a) v) a).toNat = v.toNat := by simpa using hbytes 0 (by omega)
  simp only [hb0, hbytes 1 (by omega), hbytes 2 (by omega), hbytes 3 (by omega),
    hbytes 4 (by omega), hbytes 5 (by omega), hbytes 6 (by omega), hbytes 7 (by omega)]
  simp

private theorem bv_append8_toNat {n : Nat} (x : BitVec n) (y : BitVec 8) :
    (x ++ y).toNat = x.toNat * 256 + y.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  exact or_add_of_lt (a := x.toNat) (b := y.toNat) (k := 8) y.isLt

private theorem read64Mem_toNat_eq_u64At (m : Lantern.Reference.Memory) (base off : Nat) :
    (read64Mem m (addr (base + off))).toNat = u64At m (base + off) := by
  have hb (k : Nat) (_hk : k < 8) :
      (byteAt m (base + off + k)).toNat = (m (addr (base + off) + BitVec.ofNat 64 k)).toNat := by
    have h1 : addr (base + off) + BitVec.ofNat 64 k = addr (base + off + k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    rw [h1]; rfl
  have b0 := hb 0 (by omega); simp only [BitVec.add_zero, Nat.add_zero] at b0
  rw [u64At_eq_bytes, b0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  unfold read64Mem
  simp only [BitVec.append_eq, bv_append8_toNat]; omega

private theorem u64At_congr (base len off : Nat) (hFits : Fits base len) (hOff : off + 8 ≤ len)
    {m₁ m₂ : Lantern.Reference.Memory}
    (h : ∀ p, Within base len p → m₁ p = m₂ p) :
    u64At m₁ (base + off) = u64At m₂ (base + off) := by
  have hbyte (j : Nat) (hj : j < 8) : byteAt m₁ (base + off + j) = byteAt m₂ (base + off + j) := by
    change (⟨m₁ (addr (base + off + j))⟩ : UInt8) = ⟨m₂ (addr (base + off + j))⟩
    have ha := addr_add_nat (base + off) j (by unfold Fits at hFits; omega)
    have hw := addr_within_sub hFits hOff hj
    rw [ha] at hw
    rw [h (addr (base + off + j)) hw]
  rw [u64At_eq_bytes m₁ (base + off), u64At_eq_bytes m₂ (base + off)]
  rw [show byteAt m₁ (base + off) = byteAt m₂ (base + off) from by simpa using hbyte 0 (by omega),
    hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
    hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

private noncomputable def nonStackImageFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem nonStackImageFilter_eq (e₁ e₂ : Env)
    (hbase : e₁.base = e₂.base) (hsz : e₁.textBytes = e₂.textBytes)
    (hbnd : e₁.bound = e₂.bound) (hrsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) :
    nonStackImageFilter e₁ = nonStackImageFilter e₂ := by
  funext p; simp only [nonStackImageFilter]
  have hrsp' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hrsp
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by simp [Contract.stack, hbnd, hrsp']
  have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by simp [Contract.image, hbase, hsz]
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]

private def limbsLoFrom : Nat → Lantern.Reference.Memory → U256Lo.Args → Bool
  | 0, m, x => u64At m x.a < u64At m x.b
  | n + 1, m, x =>
    let ak := u64At m (x.a + 8 * (n + 1))
    let bk := u64At m (x.b + 8 * (n + 1))
    ak < bk || (ak == bk && limbsLoFrom n m x)

private def acc8Addrs (p : Nat) : List Lantern.Reference.Address :=
  DataAccess.addresses ⟨false, addr p, 8⟩

private def limbsReadsFrom : Nat → Lantern.Reference.Memory → U256Lo.Args → List Lantern.Reference.Address
  | 0, _m, x => acc8Addrs x.a ++ acc8Addrs x.b
  | n + 1, m, x =>
    let ak := u64At m (x.a + 8 * (n + 1))
    let bk := u64At m (x.b + 8 * (n + 1))
    acc8Addrs (x.a + 8 * (n + 1)) ++ acc8Addrs (x.b + 8 * (n + 1)) ++
      (if ak = bk then limbsReadsFrom n m x else [])

private def limbsStepsFrom : Nat → Lantern.Reference.Memory → U256Lo.Args → Nat
  | 0, m, x =>
    let a0 := u64At m x.a
    let b0 := u64At m x.b
    if a0 < b0 then 7 else if b0 < a0 then 8 else 10
  | n + 1, m, x =>
    let ak := u64At m (x.a + 8 * (n + 1))
    let bk := u64At m (x.b + 8 * (n + 1))
    if ak < bk then 7 else if bk < ak then 8 else 8 + limbsStepsFrom n m x

private theorem bool_lt_eq_ite (x y : Nat) (r : Bool) :
    (decide (x < y) || (x == y && r)) = (if x < y then true else if y < x then false else r) := by
  by_cases h1 : x < y <;> by_cases h2 : y < x
  · omega
  · simp [h1]
  · have hne : x ≠ y := by omega
    simp [h1, h2, hne]
  · have : x = y := by omega
    subst this; simp

private theorem limbsLoFrom_3_eq (m : Lantern.Reference.Memory) (x : U256Lo.Args) :
    limbsLoFrom 3 m x = U256Lo.u256Lo m x := by
  rw [U256Lo.u256Lo_eq_limbsLo]
  simp only [U256Lo.limbsLo, limbsLoFrom]
  rw [bool_lt_eq_ite (u64At m (x.a + 8)) (u64At m (x.b + 8)),
    bool_lt_eq_ite (u64At m (x.a + 16)) (u64At m (x.b + 16)),
    bool_lt_eq_ite (u64At m (x.a + 24)) (u64At m (x.b + 24))]

private theorem limbsStepsFrom_le : ∀ (n : Nat) (m : Lantern.Reference.Memory) (x : U256Lo.Args),
    limbsStepsFrom n m x ≤ 8 * n + 10
  | 0, m, x => by unfold limbsStepsFrom; dsimp only; split <;> first | omega | (split <;> omega)
  | n + 1, m, x => by
    have ih := limbsStepsFrom_le n m x
    unfold limbsStepsFrom; dsimp only; split <;> first | omega | (split <;> omega)

private theorem mem_acc8Addrs_readable {base len off : Nat} (hFits : Fits base len)
    (hOff : off + 8 ≤ len) {p : Lantern.Reference.Address}
    (hp : p ∈ acc8Addrs (base + off)) : Within base len p := by
  simp only [acc8Addrs, DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩; exact addr_within_sub hFits hOff hj

private theorem limbsReadsFrom_readable : ∀ (n : Nat) (_hn : n ≤ 3) (m : Lantern.Reference.Memory)
    (x : U256Lo.Args) (_hent : U256Lo.spec.entry m x) (p : Lantern.Reference.Address),
    p ∈ limbsReadsFrom n m x → U256Lo.spec.readable m x p
  | 0, _, _m, x, hent, p, hp => by
    rcases hent with ⟨_, ha_fit, _, hb_fit⟩
    simp only [limbsReadsFrom, List.mem_append] at hp
    rcases hp with hp | hp
    · left; simpa [Nat.add_zero] using mem_acc8Addrs_readable ha_fit (off := 0) (by decide) hp
    · right; simpa [Nat.add_zero] using mem_acc8Addrs_readable hb_fit (off := 0) (by decide) hp
  | n + 1, hn, m, x, hent, p, hp => by
    have hent' := hent; rcases hent' with ⟨_, ha_fit, _, hb_fit⟩
    have ih := limbsReadsFrom_readable n (by omega) m x hent p
    simp only [limbsReadsFrom, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · left; exact mem_acc8Addrs_readable ha_fit (by omega) hp
    · right; exact mem_acc8Addrs_readable hb_fit (by omega) hp
    · split at hp
      · exact ih hp
      · cases hp

private theorem limbsFrom_congr : ∀ (n : Nat) (_hn : n ≤ 3) {m₁ m₂ : Lantern.Reference.Memory}
    {x : U256Lo.Args} (_hent : U256Lo.spec.entry m₁ x)
    (_hmem : ∀ p, U256Lo.spec.readable m₁ x p → m₁ p = m₂ p),
    limbsReadsFrom n m₁ x = limbsReadsFrom n m₂ x ∧ limbsStepsFrom n m₁ x = limbsStepsFrom n m₂ x
  | 0, _, m₁, m₂, x, hent, hmem => by
    rcases hent with ⟨_, ha_fit, _, hb_fit⟩
    have ha0 : u64At m₁ x.a = u64At m₂ x.a := by
      simpa using u64At_congr x.a 32 0 ha_fit (by omega) (fun p hp => hmem p (Or.inl hp))
    have hb0 : u64At m₁ x.b = u64At m₂ x.b := by
      simpa using u64At_congr x.b 32 0 hb_fit (by omega) (fun p hp => hmem p (Or.inr hp))
    simp [limbsReadsFrom, limbsStepsFrom, ha0, hb0]
  | n + 1, hn, m₁, m₂, x, hent, hmem => by
    have hent' := hent; rcases hent' with ⟨_, ha_fit, _, hb_fit⟩
    have ih := limbsFrom_congr n (by omega) hent hmem
    have ha := u64At_congr x.a 32 (8 * (n + 1)) ha_fit (by omega) (fun p hp => hmem p (Or.inl hp))
    have hb := u64At_congr x.b 32 (8 * (n + 1)) hb_fit (by omega) (fun p hp => hmem p (Or.inr hp))
    simp [limbsReadsFrom, limbsStepsFrom, ha, hb, ih.1, ih.2]

private theorem u256Lo_congr {m₁ m₂ : Lantern.Reference.Memory} {x : U256Lo.Args}
    (hx : U256Lo.spec.entry m₁ x) (hmem : ∀ p, U256Lo.spec.readable m₁ x p → m₁ p = m₂ p) :
    U256Lo.u256Lo m₁ x = U256Lo.u256Lo m₂ x := by
  rw [← limbsLoFrom_3_eq, ← limbsLoFrom_3_eq]
  rcases hx with ⟨_, ha, _, hb⟩
  have h0a : u64At m₁ x.a = u64At m₂ x.a := by simpa using u64At_congr x.a 32 0 ha (by omega) (fun p hp => hmem p (Or.inl hp))
  have h0b : u64At m₁ x.b = u64At m₂ x.b := by simpa using u64At_congr x.b 32 0 hb (by omega) (fun p hp => hmem p (Or.inr hp))
  have h1a := u64At_congr x.a 32 8 ha (by omega) (fun p hp => hmem p (Or.inl hp))
  have h1b := u64At_congr x.b 32 8 hb (by omega) (fun p hp => hmem p (Or.inr hp))
  have h2a := u64At_congr x.a 32 16 ha (by omega) (fun p hp => hmem p (Or.inl hp))
  have h2b := u64At_congr x.b 32 16 hb (by omega) (fun p hp => hmem p (Or.inr hp))
  have h3a := u64At_congr x.a 32 24 ha (by omega) (fun p hp => hmem p (Or.inl hp))
  have h3b := u64At_congr x.b 32 24 hb (by omega) (fun p hp => hmem p (Or.inr hp))
  simp [limbsLoFrom, h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b]

/-! ## Caller Single-Instruction Step Lemmas -/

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
  have hJump := run_jump_to m target board.bare (access0_of_mod2 hx2)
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

private theorem step_addi16sp {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 74) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (imm6 : BitVec 6) (hne : imm6 ≠ 0#6)
    (hdec : (ext_decode_compressed hw16val).run m = .ok (.Make_instruction_C (.C_ADDI16SP imm6)) m)
    (hread : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 74 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_C (.C_ADDI16SP imm6))) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (.Make_instruction_C (.C_ADDI16SP imm6))) := by
  let ins := instruction.Make_instruction_C (.C_ADDI16SP imm6)
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add base off hBase4 hoff2 (by have := hPlaced.2; omega)
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → off + d ≤ 74 → canReadSpan canRead s.pc d = true := fun d hd hle => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  let exp : instruction := .Make_instruction_I (.ITYPE ((imm6.signExtend 12 <<< 4), .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported ins).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, ins, exp]
    have hb : (imm6 != 0#6) = true := bne_iff_ne.mpr hne
    have hexp_eq : sign_extend (imm6 +++ 0#4) = imm6.signExtend 12 <<< 4 := by
      clear hdec hb; decide +revert
    have hspx : sp = .Regidx 2#5 := rfl
    simp [hspx, hexp_eq]
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) (imm6.signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 ins exp 2#5 (s.reg 2#5 + (imm6.signExtend 12 <<< 4).signExtend 64) hexpand hexec
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h => by
    have hm4 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    have h4 : off % 4 = 0 := by omega
    have hle4 : off + 4 ≤ 74 := by omega
    exact hSpan 4 (by omega) hle4
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan 2 (by omega) (by omega)) hSpan4 hw16val hread hrvc ins hdec hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_sdsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 74) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (src : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (off12, .Regidx src, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + off12.signExtend 64) (s.reg src) })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 74 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add base off hBase4 hoff2 (by have := hPlaced.2; omega)
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 := mod4_of_aligned4 s.pc h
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
    have hm4 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src 2#5 off12 hWin hAlign hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 hw16val hw16 hrvc inst hdec hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_ldsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 74) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (rd : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 74 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + off12.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add base off hBase4 hoff2 (by have := hPlaced.2; omega)
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h => by
    have hm4 := mod4_of_aligned4 s.pc h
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
    have hm4 := mod4_of_aligned4 s.pc h
    have hlt := hPlaced.noWrap
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)] at hm4
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 2).pc) rfl
  have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 2).pc) s
    2#5 rd off12 hboardNext (hAgree.regs.next _) hramNext hWin hAlign hSpanSp
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst _ rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 hw16val hw16 hrvc inst hdec hret
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by rwa [hCpuStep]
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_itype_base {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 74) (hoff2 : off % 2 = 0)
    (w32 : BitVec 32) (imm : BitVec 12) (rs1 rd : Reg) (op : iop)
    (hop : op = .ADDI ∨ op = .XORI)
    (hw32 : readValue s.mem s.pc 4 = w32)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hdec : (ext_decode w32).run m = .ok (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, op))) m)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 74 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    let inst := instruction.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, op))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  intro inst
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add base off hBase4 hoff2 (by have := hPlaced.2; omega)
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) imm rs1 rd op
  rcases hop with rfl | rfl
  · dsimp only at hexec
    obtain ⟨m', hret, hboard', hagree'⟩ :=
      retire_gpr m s hAgree hBoard 4 inst rd (s.reg rs1 + imm.signExtend 64) hexec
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
      w32 hw32 hnrvc inst hdec hret
    exact ⟨m', hstep, hboard', hagree'⟩
  · dsimp only at hexec
    obtain ⟨m', hret, hboard', hagree'⟩ :=
      retire_gpr m s hAgree hBoard 4 inst rd (s.reg rs1 ^^^ imm.signExtend 64) hexec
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
      w32 hw32 hnrvc inst hdec hret
    exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_auipc {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off + 4 ≤ 74) (hoff2 : off % 2 = 0)
    (hi : BitVec 20) (hw32 : readValue s.mem s.pc 4 = auipcWord hi)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 74 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (i08 hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (i08 hi)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add base off hBase4 hoff2 (by have := hPlaced.2; omega)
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
    retire_gpr m s hAgree hBoard 4 (i08 hi) 1#5 (s.pc + (hi ++ 0#12).signExtend 64) hexec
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
    (auipcWord hi) hw32 hnrvc (i08 hi) (dec_auipc m hBoard hi) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off + 4 ≤ 74) (hoff2 : off % 2 = 0)
    (lo : BitVec 12) (hw32 : readValue s.mem s.pc 4 = jalrWord lo)
    (hnrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 74 p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hTargetMod : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (i09 lo)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (i09 lo)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add base off hBase4 hoff2 (by have := hPlaced.2; omega)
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
    (jalrWord lo) hw32 hnrvc (i09 lo) (dec_jalr m hBoard lo) hret
  have hMask : Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 = s.reg 1#5 + lo.signExtend 64 :=
    sail_update_even _ hTargetMod
  have hagree'' : StateAgrees canRead m' (cpuStep s (i09 lo)) := by simpa [cpuStep, hMask] using hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_and {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 74 p → canRead p 1 = true)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 56) :
    ∃ m', stepScalar.run m = .ok (some i19) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i19) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add base 56 hBase4 (by decide) (by have := hPlaced.2; omega)
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := 56) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 56 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (56 + j) < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = 0x00557533#32 := by
    rw [hPc, read32_linked s base hi1 lo1 hi2 lo2 56 (by decide) hCode]; simp [linkedByte]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 56 (by decide) hCode]; simp [linkedByte]; decide
  have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 5#5 10#5 10#5 .AND
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 i19 10#5 (s.reg 10#5 &&& s.reg 5#5) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 58 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (58 + j) < 2 ^ 64)]
      omega)
    0x00557533#32 hw32 hnrvc i19 (dec_i19 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_sd {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 74 p → canRead p 1 = true)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 62)
    (hWin : RAMWindow (s.reg 6#5) 8) (hAlign : (s.reg 6#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i21) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i21) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add base 62 hBase4 (by decide) (by have := hPlaced.2; omega)
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := 62) (size := 4) (by decide)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 62 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (62 + j) < 2 ^ 64)]
    omega
  have hw32 : readValue s.mem s.pc 4 = 0x00a33023#32 := by
    rw [hPc, read32_linked s base hi1 lo1 hi2 lo2 62 (by decide) hCode]; simp [linkedByte]; decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 62 (by decide) hCode]; simp [linkedByte]; decide
  have ha0 : s.reg 6#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 6#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8 m s hAgree hBoard 10#5 6#5 0#12 (by rwa [ha0]) (by rwa [ha0])
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan 4 (by decide)) (fun _ => hSpan 2 (by decide))
    (fun _ => by
      rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canReadSpan_of; intro j hj; apply hImgRead
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 64 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (64 + j) < 2 ^ 64)]
      omega)
    0x00a33023#32 hw32 hnrvc i21 (dec_i21 m hBoard) hret
  have hagree'' : StateAgrees canRead m' (cpuStep s i21) := by
    change StateAgrees canRead m' { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 6#5) (s.reg 10#5) }
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; simp only [ha0]; rfl
  exact ⟨m', hstep, hboard', hagree''⟩

private theorem step_cli_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 74 p → canRead p 1 = true)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 66) :
    ∃ m', stepScalar.run m = .ok (some i22) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i22) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add base 66 hBase4 (by decide) (by have := hPlaced.2; omega)
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 66) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h =>
    False.elim (unaligned_mod4_false base 66 hBase4 (by decide) (by have := hPlaced.2; omega) (hPc ▸ h))
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 66 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (66 + j) < 2 ^ 64)]
    omega
  have hSpan4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h =>
    False.elim (unaligned_mod4_false base 66 hBase4 (by decide) (by have := hPlaced.2; omega) (hPc ▸ h))
  have hw16 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 66 (by decide) hCode]; simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hexp : (executeSupported i22).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, i22, exp]; rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) ((0#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
  have hzero : s.reg 0#5 = 0#64 := rfl
  have hexec' : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 10#5 0#64) := by
    dsimp only [exp]; rw [zreg_eq]; simpa [hzero, signExtend_6_12_64] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 i22 exp 10#5 0#64 hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) hSpan4 0x4501#16 hw16 (by decide) i22 (dec_i22 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_jr_ra {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12)
    (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 74 p → canRead p 1 = true)
    (hPad74 : canRead (base + 74#64) 1 = true) (hPad75 : canRead (base + 75#64) 1 = true)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hPc : s.pc = base + BitVec.ofNat 64 72)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i25) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i25) := by
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add base 72 hBase4 (by decide) (by have := hPlaced.2; omega)
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 72) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 72) (size := 4) (by decide)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    apply canReadSpan_of; intro j hj; apply hImgRead
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    have hlt := hPlaced.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 72 + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + (72 + j) < 2 ^ 64)]
    omega
  have hSpan4 : canReadSpan canRead s.pc 4 = true := by
    apply canReadSpan_of; intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [hPc, BitVec.add_zero]; apply hImgRead; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; apply hImgRead; unfold Within
      have hlt := hPlaced.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPad74
    · rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPad75
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_linked s base hi1 lo1 hi2 lo2 72 (by decide) hCode]; simp [linkedByte]; decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported i25).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := by
    dsimp only [executeSupported, executeScalar, i25]; rfl
  have hexec := run_JALR_zero next s hrn hbn 1#5 0#5 fall (lookup_setNextPC m fall) hRa2
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hRa2
  have hexec' : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 i25
      (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
      (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) (fun _ => hSpan4) 0x8082#16 hw16 (by decide) i25 (dec_jr m hBoard) hret, hbm', hvm'⟩

/-! ## Composed Callee (`lantern_u256_lo`) Trace Bridge -/

section CalleeU256Lo

private abbrev cLinkedByte := Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte

private abbrev ci00 : instruction := .Make_instruction_C (.C_LI (24#6, .Regidx 14#5))
private abbrev ci02 : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 10#5, .Regidx 5#5, .ADD))
private abbrev ci06 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 5#5, .Regidx 5#5, false, 8))
private abbrev ci0a : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 11#5, .Regidx 6#5, .ADD))
private abbrev ci0e : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 6#5, .Regidx 6#5, false, 8))
private abbrev ci12 : instruction := .Make_instruction_B (.BTYPE (18#13, .Regidx 6#5, .Regidx 5#5, .BLTU))
private abbrev ci16 : instruction := .Make_instruction_B (.BTYPE (10#13, .Regidx 5#5, .Regidx 6#5, .BLTU))
private abbrev ci1a : instruction := .Make_instruction_C (.C_ADDI (0x38#6, .Regidx 14#5))
private abbrev ci1c : instruction := .Make_instruction_B (.BTYPE (0x1fe6#13, .Regidx 0#5, .Regidx 14#5, .BGE))
private abbrev ci20 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev ci22 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev ci24 : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 10#5))

private theorem cdec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4761#16).run m = .ok ci00 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ci00
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem cdec_02 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00e502b3#32).run m = .ok ci02 m := by
  unfold ext_decode encdec_backwards ci02
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem cdec_06 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0002b283#32).run m = .ok ci06 m := by
  unfold ext_decode encdec_backwards ci06
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem cdec_0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00e58333#32).run m = .ok ci0a m := by
  unfold ext_decode encdec_backwards ci0a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem cdec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00033303#32).run m = .ok ci0e m := by
  unfold ext_decode encdec_backwards ci0e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem cdec_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0062e963#32).run m = .ok ci12 m := by
  unfold ext_decode encdec_backwards ci12
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem cdec_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00536563#32).run m = .ok ci16 m := by
  unfold ext_decode encdec_backwards ci16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem cdec_1a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x1761#16).run m = .ok ci1a m := by
  unfold ext_decode_compressed encdec_compressed_backwards ci1a
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem cdec_1c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xfe0753e3#32).run m = .ok ci1c m := by
  unfold ext_decode encdec_backwards ci1c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem cdec_20 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok ci20 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ci20
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem cdec_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4505#16).run m = .ok ci24 m := by
  unfold ext_decode_compressed encdec_compressed_backwards ci24
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem cread16_code (mem : Lantern.Reference.Memory) (cBase : Addr) (off : Nat)
    (hoff : off + 2 ≤ 40) (hcode : ∀ i < 40, mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i) :
    readValue mem (cBase + BitVec.ofNat 64 off) 2 =
      (cLinkedByte (off + 1)).append (cLinkedByte off) := by
  rw [readValue_two, read16Mem]
  have h0 := hcode off (by omega)
  have h1 : mem ((cBase + BitVec.ofNat 64 off) + 1#64) = cLinkedByte (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcode (off + 1) (by omega)
  rw [h0, h1]

private theorem cread32_code (mem : Lantern.Reference.Memory) (cBase : Addr) (off : Nat)
    (hoff : off + 4 ≤ 40) (hcode : ∀ i < 40, mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i) :
    readValue mem (cBase + BitVec.ofNat 64 off) 4 =
      (((cLinkedByte (off + 3)).append (cLinkedByte (off + 2))).append
        (cLinkedByte (off + 1))).append (cLinkedByte off) := by
  rw [readValue_four, read32Mem]
  have hb (k : Nat) (hk : k < 4) :
      mem ((cBase + BitVec.ofNat 64 off) + BitVec.ofNat 64 k) = cLinkedByte (off + k) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcode (off + k) (by omega)
  have h0 : mem (cBase + BitVec.ofNat 64 off) = cLinkedByte off := by simpa using hb 0 (by omega)
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]

private theorem cmap_code_span {canRead : Addr → Nat → Bool} (cBase : Addr) (off d : Nat)
    (hle : off + d ≤ 40) (hImg : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (hNoWrap : cBase.toNat + 40 ≤ 2 ^ 64) :
    canReadSpan canRead (cBase + BitVec.ofNat 64 off) d = true := by
  apply canReadSpan_of; intro j hj; apply hImg
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cBase.toNat + (off + j) < 2 ^ 64)]
  omega

private theorem exec_BGE_0 (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (hb : BareMachine m) (imm : BitVec 13) (rs1 : Reg)
    (h0 : s.reg 0#5 = 0#64) (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1)
    (b : Bool) (hz : zopz0zKzJ_s (s.reg rs1) 0#64 = b) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx 0#5, .Regidx rs1, .BGE)))).run m =
      .ok (.Retire_Success ()) (if b then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hz' : zopz0zKzJ_s (s.reg rs1) (s.reg 0#5) = b := by rw [h0]; exact hz
  cases b with
  | true =>
    simp [executeSupported, executeScalar, execute_BTYPE,
      run_readGpr m s hagree, hz', run_readRegister m hagree.pc,
      sign_extend, Sail.BitVec.signExtend, run_jump_to _ _ hb haligned]
  | false =>
    simp [executeSupported, executeScalar, execute_BTYPE,
      run_readGpr m s hagree, hz', RETIRE_SUCCESS]

private theorem cstep_00 {canRead : Addr → Nat → Bool} (cBase : Addr) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (hPc : s.pc = cBase + BitVec.ofNat 64 0)
    (hCode : ∀ i < 40, s.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i) :
    ∃ m', stepScalar.run m = .ok (some ci00) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ci00) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add cBase 0 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWinCode.offset (k := 0) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    rw [hPc]; exact hWinCode.offset (k := 0) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase 0 2 (by omega) hImgRead hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase 0 4 (by omega) hImgRead hWinCode.noWrap
  have hread2 : readValue s.mem s.pc 2 = 0x4761#16 := by
    rw [hPc, cread16_code s.mem cBase 0 (by omega) hCode]; decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported ci00).run next =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE ((24#6 : BitVec 6).signExtend 12, zreg, .Regidx 14#5, .ADDI)))) next := by
    dsimp only [executeSupported, executeScalar, ci00]; rfl
  have hexec := exec_ITYPE next s hrn ((24#6 : BitVec 6).signExtend 12) 0#5 14#5 .ADDI
  have hzero : s.reg 0#5 = 0#64 := rfl
  have hexec' : (executeSupported (.Make_instruction_I (.ITYPE ((24#6 : BitVec 6).signExtend 12, zreg, .Regidx 14#5, .ADDI)))).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 ((24#6 : BitVec 6).signExtend 64)) := by
    rw [zreg_eq]; simpa [hzero, signExtend_6_12_64] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 ci00 _ 14#5 ((24#6 : BitVec 6).signExtend 64) hexp hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4 0x4761#16 hread2 (by decide) ci00 (cdec_00 m hBoard) hret, hbm', hvm'⟩

private theorem cstep_r_add {canRead : Addr → Nat → Bool} (cBase : Addr) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (off : Nat) (hoff : off + 4 ≤ 40) (hoff2 : off % 2 = 0)
    (w32 : BitVec 32) (rs2 rs1 rd : Reg)
    (hread4 : readValue s.mem s.pc 4 = w32) (hrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hdec : (ext_decode w32).run m = .ok (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))) m)
    (hPc : s.pc = cBase + BitVec.ofNat 64 off) :
    let ci := instruction.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))
    ∃ m', stepScalar.run m = .ok (some ci) m' ∧ ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ci) := by
  intro ci
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add cBase off hBaseAlign hoff2 (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWinCode.offset (k := off) (size := 4) hoff
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase off 4 hoff hImgRead hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase off 2 (by omega) hImgRead hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact cmap_code_span cBase (off + 2) 2 hoff hImgRead hWinCode.noWrap
  have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) rs2 rs1 rd .ADD
  obtain ⟨m', hret, hbm', hvm'⟩ := retire_gpr m s hAgree hBoard 4 ci rd (s.reg rs1 + s.reg rs2) hexec
  refine ⟨m', stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b w32 hread4 hrvc ci hdec hret, hbm', ?_⟩
  simpa [cpuStep, Lantern.Proofs.RISCV64.lantern_u256_lo.cpuStep, ci] using hvm'

private theorem cstep_load8 {canRead : Addr → Nat → Bool} (cBase : Addr) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (off : Nat) (hoff : off + 4 ≤ 40) (hoff2 : off % 2 = 0)
    (w32 : BitVec 32) (rs : Reg)
    (hread4 : readValue s.mem s.pc 4 = w32) (hrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hdec : (ext_decode w32).run m = .ok (.Make_instruction_L (.LOAD (0#12, .Regidx rs, .Regidx rs, false, 8))) m)
    (hPc : s.pc = cBase + BitVec.ofNat 64 off)
    (hCan : canReadSpan canRead (s.reg rs) 8 = true) (hAlign : (s.reg rs).toNat % 8 = 0)
    (hWin : RAMWindow (s.reg rs) 8) :
    let ci := instruction.Make_instruction_L (.LOAD (0#12, .Regidx rs, .Regidx rs, false, 8))
    ∃ m', stepScalar.run m = .ok (some ci) m' ∧ ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ci) := by
  intro ci
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add cBase off hBaseAlign hoff2 (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWinCode.offset (k := off) (size := 4) hoff
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase off 4 hoff hImgRead hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase off 2 (by omega) hImgRead hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact cmap_code_span cBase (off + 2) 2 hoff hImgRead hWinCode.noWrap
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hramn := hAgree.ram.of_mem_eq (after := next) rfl
  have hwin' : RAMWindow (s.reg rs + (0#12 : BitVec 12).signExtend 64) 8 := by simpa using hWin
  have halign' : (s.reg rs + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by simpa using hAlign
  have hcan' : canReadSpan canRead (s.reg rs + (0#12 : BitVec 12).signExtend 64) 8 = true := by simpa using hCan
  have hexec := execute_LOAD8_RAM next s rs rs 0#12 hbn hrn hramn hwin' halign' hcan'
  have hval : read64Mem s.mem (s.reg rs + (0#12 : BitVec 12).signExtend 64) = read64Mem s.mem (s.reg rs) := by simp
  rw [hval] at hexec
  obtain ⟨m', hret, hbm', hvm'⟩ := retire_gpr m s hAgree hBoard 4 ci rs (read64Mem s.mem (s.reg rs)) hexec
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b w32 hread4 hrvc ci hdec hret, hbm', hvm'⟩

private theorem cstep_12 {canRead : Addr → Nat → Bool} (cBase : Addr) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (hPc : s.pc = cBase + BitVec.ofNat 64 18)
    (hCode : ∀ i < 40, s.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i) :
    ∃ m', stepScalar.run m = .ok (some ci12) m' ∧ ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ci12) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_base_add cBase 18 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWinCode.offset (k := 18) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase 18 4 (by omega) hImgRead hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase 18 2 (by omega) hImgRead hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact cmap_code_span cBase 20 2 (by omega) hImgRead hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0x0062e963#32 := by rw [hPc, cread32_code s.mem cBase 18 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hPc, cread16_code s.mem cBase 18 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have haligned : Sail.BitVec.access (s.pc + (18#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    have h18 : (18#13 : BitVec 13).signExtend 64 = 18#64 := rfl
    rw [h18, hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact mod2_base_add cBase 36 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hexec := exec_BLTU next s hrn hbn.bare 18#13 6#5 5#5 haligned
  have hexec' : (executeSupported ci12).run (setNextPC m (s.pc + 4#64)) =
      .ok (.Retire_Success ())
        (if decide ((s.reg 5#5).toNat < (s.reg 6#5).toNat) = true then
          setNextPC (setNextPC m (s.pc + 4#64)) (s.pc + (18#13 : BitVec 13).signExtend 64)
        else setNextPC m (s.pc + 4#64)) := by
    dsimp only [ci12]; change (executeSupported _).run next = _; rw [hexec]
    by_cases h : (s.reg 5#5).toNat < (s.reg 6#5).toNat <;> simp [h, next, fall]
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_branch m s hAgree hBoard 4 ci12 (decide ((s.reg 5#5).toNat < (s.reg 6#5).toNat))
      (s.pc + (18#13 : BitVec 13).signExtend 64) hexec'
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0062e963#32 hread4 hrvc ci12 (cdec_12 m hBoard) hret
  refine ⟨m', hstep, hbm', ?_⟩; simpa [cpuStep, Lantern.Proofs.RISCV64.lantern_u256_lo.cpuStep, ci12] using hvm'

private theorem cstep_16 {canRead : Addr → Nat → Bool} (cBase : Addr) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (hPc : s.pc = cBase + BitVec.ofNat 64 22)
    (hCode : ∀ i < 40, s.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i) :
    ∃ m', stepScalar.run m = .ok (some ci16) m' ∧ ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ci16) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_base_add cBase 22 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWinCode.offset (k := 22) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase 22 4 (by omega) hImgRead hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase 22 2 (by omega) hImgRead hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact cmap_code_span cBase 24 2 (by omega) hImgRead hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0x00536563#32 := by rw [hPc, cread32_code s.mem cBase 22 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hPc, cread16_code s.mem cBase 22 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have haligned : Sail.BitVec.access (s.pc + (10#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    have h10 : (10#13 : BitVec 13).signExtend 64 = 10#64 := rfl
    rw [h10, hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact mod2_base_add cBase 32 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hexec := exec_BLTU next s hrn hbn.bare 10#13 5#5 6#5 haligned
  have hexec' : (executeSupported ci16).run (setNextPC m (s.pc + 4#64)) =
      .ok (.Retire_Success ())
        (if decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat) = true then
          setNextPC (setNextPC m (s.pc + 4#64)) (s.pc + (10#13 : BitVec 13).signExtend 64)
        else setNextPC m (s.pc + 4#64)) := by
    dsimp only [ci16]; change (executeSupported _).run next = _; rw [hexec]
    by_cases h : (s.reg 6#5).toNat < (s.reg 5#5).toNat <;> simp [h, next, fall]
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_branch m s hAgree hBoard 4 ci16 (decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat))
      (s.pc + (10#13 : BitVec 13).signExtend 64) hexec'
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00536563#32 hread4 hrvc ci16 (cdec_16 m hBoard) hret
  refine ⟨m', hstep, hbm', ?_⟩; simpa [cpuStep, Lantern.Proofs.RISCV64.lantern_u256_lo.cpuStep, ci16] using hvm'

private theorem cstep_1a {canRead : Addr → Nat → Bool} (cBase : Addr) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (hPc : s.pc = cBase + BitVec.ofNat 64 26)
    (hCode : ∀ i < 40, s.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i) :
    ∃ m', stepScalar.run m = .ok (some ci1a) m' ∧ ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ci1a) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_base_add cBase 26 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWinCode.offset (k := 26) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h =>
    False.elim (unaligned_mod4_false cBase 26 hBaseAlign (by decide) (by have := hWinCode.2; omega) (hPc ▸ h))
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase 26 2 (by omega) hImgRead hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h =>
    False.elim (unaligned_mod4_false cBase 26 hBaseAlign (by decide) (by have := hWinCode.2; omega) (hPc ▸ h))
  have hread2 : readValue s.mem s.pc 2 = 0x1761#16 := by rw [hPc, cread16_code s.mem cBase 26 (by omega) hCode]; decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  let exp := instruction.Make_instruction_I (.ITYPE ((0x38#6 : BitVec 6).signExtend 12, .Regidx 14#5, .Regidx 14#5, .ADDI))
  have hexp : (executeSupported ci1a).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, ci1a, exp]; rfl
  have hexec := exec_ITYPE next s hrn ((0x38#6 : BitVec 6).signExtend 12) 14#5 14#5 .ADDI
  have hexec' : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 + (0x38#6 : BitVec 6).signExtend 64)) := by
    dsimp only [exp]; simpa [signExtend_6_12_64] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 ci1a exp 14#5 (s.reg 14#5 + (0x38#6 : BitVec 6).signExtend 64) hexp hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4 0x1761#16 hread2 (by decide) ci1a (cdec_1a m hBoard) hret, hbm', hvm'⟩

private theorem cstep_1c {canRead : Addr → Nat → Bool} (cBase : Addr) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (hPc : s.pc = cBase + BitVec.ofNat 64 28)
    (hCode : ∀ i < 40, s.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i)
    (b : Bool) (hz : zopz0zKzJ_s (s.reg 14#5) 0#64 = b) :
    ∃ m', stepScalar.run m = .ok (some ci1c) m' ∧ ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ci1c) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_base_add cBase 28 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWinCode.offset (k := 28) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase 28 4 (by omega) hImgRead hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase 28 2 (by omega) hImgRead hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact cmap_code_span cBase 30 2 (by omega) hImgRead hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0xfe0753e3#32 := by rw [hPc, cread32_code s.mem cBase 28 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hPc, cread16_code s.mem cBase 28 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have haligned : Sail.BitVec.access (s.pc + (0x1fe6#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    have hm26 : (0x1fe6#13 : BitVec 13).signExtend 64 = 0xffffffffffffffe6#64 := by decide
    have h2 : (28#64 + 0xffffffffffffffe6#64 : Addr) = 2#64 := by decide
    rw [hm26, hPc, BitVec.add_assoc, h2]
    exact mod2_base_add cBase 2 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hexec := exec_BGE_0 next s hrn hbn.bare 0x1fe6#13 14#5 rfl haligned b hz
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_branch m s hAgree hBoard 4 ci1c b (s.pc + (0x1fe6#13 : BitVec 13).signExtend 64) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0xfe0753e3#32 hread4 hrvc ci1c (cdec_1c m hBoard) hret
  have hs0 : s.reg 0#5 = 0#64 := rfl
  refine ⟨m', hstep, hbm', ?_⟩; simpa [cpuStep, Lantern.Proofs.RISCV64.lantern_u256_lo.cpuStep, ci1c, hs0, hz] using hvm'

private theorem cstep_cli_a0 {canRead : Addr → Nat → Bool} (cBase : Addr) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (hCode : ∀ i < 40, s.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i)
    (imm : BitVec 6) (off : Nat) (hoff : off = 32 ∨ off = 36)
    (hw16 : BitVec 16) (hread_imm : readValue s.mem s.pc 2 = hw16) (hrvc : isRVC hw16 = true)
    (hdec : (ext_decode_compressed hw16).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx 10#5))) m)
    (hPc : s.pc = cBase + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_C (.C_LI (imm, .Regidx 10#5)))) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (.Make_instruction_C (.C_LI (imm, .Regidx 10#5)))) := by
  have _ := hCode
  have hoff_lt : off + 4 ≤ 40 := by rcases hoff with rfl | rfl <;> omega
  have hmod2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_base_add cBase off hBaseAlign (by rcases hoff with rfl | rfl <;> decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWinCode.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    rw [hPc]; exact hWinCode.offset (k := off) (size := 4) hoff_lt
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase off 2 (by omega) hImgRead hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase off 4 hoff_lt hImgRead hWinCode.noWrap
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  let ins := instruction.Make_instruction_C (.C_LI (imm, .Regidx 10#5))
  let exp := instruction.Make_instruction_I (.ITYPE (imm.signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by dsimp only [executeSupported, executeScalar, ins, exp]; rfl
  have hexec := exec_ITYPE next s hrn (imm.signExtend 12) 0#5 10#5 .ADDI
  have hzero : s.reg 0#5 = 0#64 := rfl
  have hexec' : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 (imm.signExtend 64)) := by
    dsimp only [exp]; rw [zreg_eq]; simpa [hzero, signExtend_6_12_64] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ := retire_gpr_expanded m s hAgree hBoard 2 ins exp 10#5 (imm.signExtend 64) hexp hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4 hw16 hread_imm hrvc ins hdec hret, hbm', hvm'⟩

private theorem cstep_ret {canRead : Addr → Nat → Bool} (cBase : Addr) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (hCode : ∀ i < 40, s.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i)
    (off : Nat) (hoff : off = 34 ∨ off = 38) (hPc : s.pc = cBase + BitVec.ofNat 64 off)
    (hRaEven : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some ci22) m' ∧ ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ci22) := by
  have hoff_le : off + 2 ≤ 40 := by rcases hoff with rfl | rfl <;> omega
  have hoff2 : off % 2 = 0 := by rcases hoff with rfl | rfl <;> decide
  have hoff4 : off % 4 = 2 := by rcases hoff with rfl | rfl <;> decide
  have hmod2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact mod2_base_add cBase off hBaseAlign hoff2 (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWinCode.offset (k := off) (size := 2) hoff_le
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h =>
    False.elim (unaligned_mod4_false cBase off hBaseAlign hoff4 (by have := hWinCode.2; omega) (hPc ▸ h))
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hPc]; exact cmap_code_span cBase off 2 hoff_le hImgRead hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun h =>
    False.elim (unaligned_mod4_false cBase off hBaseAlign hoff4 (by have := hWinCode.2; omega) (hPc ▸ h))
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, cread16_code s.mem cBase off hoff_le hCode]; rcases hoff with rfl | rfl <;> decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported ci22).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := by
    dsimp only [executeSupported, executeScalar, ci22]; rfl
  have hexec := run_JALR_zero next s hrn hbn 1#5 0#5 fall (lookup_setNextPC m fall) hRaEven
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hRaEven
  have hexec' : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 ci22
      (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
      (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4 0x8082#16 hread2 (by decide) ci22 (dec_jr m hBoard) hret, hbm', hvm'⟩

private theorem u256_eval_ret0 {canRead : Addr → Nat → Bool}
    (cBase : Addr) (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (m0 : SailMachine) (s0 : CPU) (hb0 : ScalarBoard m0) (hv0 : StateAgrees canRead m0 s0)
    (hpc0 : s0.pc = cBase + BitVec.ofNat 64 32)
    (hcode0 : ∀ i < 40, s0.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i)
    (hra0 : (s0.reg 1#5).toNat % 2 = 0) :
    ∃ mf f evs,
      Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf f evs ∧
      SailDWalk canRead 0 m0 s0 mf f evs ∧
      ScalarBoard mf ∧
      f.mem = s0.mem ∧
      (∀ ev ∈ evs, ev.sp = s0.reg 2#5 ∧ ev.accesses = [] ∧ ev.target = none) ∧
      evs.length = 2 := by
  obtain ⟨m1, hs1, hb1, hv1⟩ := cstep_cli_a0 cBase m0 s0 hb0 hv0 hBaseAlign hWinCode hImgRead hcode0 0#6 32 (Or.inl rfl) 0x4501#16
    (by rw [hpc0, cread16_code s0.mem cBase 32 (by omega) hcode0]; decide) (by decide) (cdec_20 m0 hb0) hpc0
  let s1 := cpuStep s0 ci20
  have hpc1 : s1.pc = cBase + BitVec.ofNat 64 34 := by
    change (cpuPut (cpuAdvance s0 2) 10#5 0#64).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hpc0, bv64_add_add cBase 32 2 34 rfl]
  have hra1 : (s1.reg 1#5).toNat % 2 = 0 := by
    change ((cpuPut (cpuAdvance s0 2) 10#5 0#64).reg 1#5).toNat % 2 = 0
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]; exact hra0
  have hsp1 : s1.reg 2#5 = s0.reg 2#5 := by
    change (cpuPut (cpuAdvance s0 2) 10#5 0#64).reg 2#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]
  obtain ⟨mf, hs2, hbf, hvf⟩ := cstep_ret cBase m1 s1 hb1 hv1 hBaseAlign hWinCode hImgRead hcode0 34 (Or.inl rfl) hpc1 hra1
  let f := cpuStep s1 ci22
  refine ⟨mf, f, [mkEvent s0 ci20, mkEvent s1 ci22],
    .step ci20 rfl hs1 hv1 (.ret ci22 rfl hs2 hvf),
    .step (by decide) (by decide) hs1 rfl hv1 (.done rfl hs2 rfl hvf),
    hbf, rfl, ?_, rfl⟩
  intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl
  · exact ⟨rfl, by simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt], rfl⟩
  · exact ⟨hsp1, by simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt], rfl⟩

private theorem u256_eval_ret1 {canRead : Addr → Nat → Bool}
    (cBase : Addr) (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (m0 : SailMachine) (s0 : CPU) (hb0 : ScalarBoard m0) (hv0 : StateAgrees canRead m0 s0)
    (hpc0 : s0.pc = cBase + BitVec.ofNat 64 36)
    (hcode0 : ∀ i < 40, s0.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i)
    (hra0 : (s0.reg 1#5).toNat % 2 = 0) :
    ∃ mf f evs,
      Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf f evs ∧
      SailDWalk canRead 0 m0 s0 mf f evs ∧
      ScalarBoard mf ∧
      f.mem = s0.mem ∧
      (∀ ev ∈ evs, ev.sp = s0.reg 2#5 ∧ ev.accesses = [] ∧ ev.target = none) ∧
      evs.length = 2 := by
  obtain ⟨m1, hs1, hb1, hv1⟩ := cstep_cli_a0 cBase m0 s0 hb0 hv0 hBaseAlign hWinCode hImgRead hcode0 1#6 36 (Or.inr rfl) 0x4505#16
    (by rw [hpc0, cread16_code s0.mem cBase 36 (by omega) hcode0]; decide) (by decide) (cdec_24 m0 hb0) hpc0
  let s1 := cpuStep s0 ci24
  have hpc1 : s1.pc = cBase + BitVec.ofNat 64 38 := by
    change (cpuPut (cpuAdvance s0 2) 10#5 1#64).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hpc0, bv64_add_add cBase 36 2 38 rfl]
  have hra1 : (s1.reg 1#5).toNat % 2 = 0 := by
    change ((cpuPut (cpuAdvance s0 2) 10#5 1#64).reg 1#5).toNat % 2 = 0
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]; exact hra0
  have hsp1 : s1.reg 2#5 = s0.reg 2#5 := by
    change (cpuPut (cpuAdvance s0 2) 10#5 1#64).reg 2#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]
  obtain ⟨mf, hs2, hbf, hvf⟩ := cstep_ret cBase m1 s1 hb1 hv1 hBaseAlign hWinCode hImgRead hcode0 38 (Or.inr rfl) hpc1 hra1
  let f := cpuStep s1 ci22
  refine ⟨mf, f, [mkEvent s0 ci24, mkEvent s1 ci22],
    .step ci24 rfl hs1 hv1 (.ret ci22 rfl hs2 hvf),
    .step (by decide) (by decide) hs1 rfl hv1 (.done rfl hs2 rfl hvf),
    hbf, rfl, ?_, rfl⟩
  intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl
  · exact ⟨rfl, by simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt], rfl⟩
  · exact ⟨hsp1, by simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt], rfl⟩

private theorem u256_eval_cmp_prefix {canRead : Addr → Nat → Bool}
    (cBase : Addr) (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (hCanReadWin : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (x : U256Lo.Args) (hAlignA : x.a % 8 = 0) (hFitA : Fits x.a 32) (hAlignB : x.b % 8 = 0) (hFitB : Fits x.b 32)
    (hCanA : ∀ off, off + 8 ≤ 32 → ∀ j < 8, canRead (addr (x.a + off) + BitVec.ofNat 64 j) 1 = true)
    (hCanB : ∀ off, off + 8 ≤ 32 → ∀ j < 8, canRead (addr (x.b + off) + BitVec.ofNat 64 j) 1 = true)
    (mRef : Lantern.Reference.Memory)
    (k : Nat) (hk_le : k + 8 ≤ 32) (hk_align : k % 8 = 0)
    (m0 : SailMachine) (s0 : CPU) (hb0 : ScalarBoard m0) (hv0 : StateAgrees canRead m0 s0)
    (hpc0 : s0.pc = cBase + BitVec.ofNat 64 2)
    (hcode0 : ∀ i < 40, s0.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i)
    (hmem0 : s0.mem = mRef)
    (ha0 : s0.reg 10#5 = addr x.a) (ha1 : s0.reg 11#5 = addr x.b) (ha4 : s0.reg 14#5 = BitVec.ofNat 64 k)
    (hra0 : (s0.reg 1#5).toNat % 2 = 0) :
    ∃ m4 s4 ev0 ev1 ev2 ev3,
      (∀ mf sf evs,
        Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m4 s4 mf sf evs →
        Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf sf (ev0 :: ev1 :: ev2 :: ev3 :: evs)) ∧
      (∀ mf sf evs, SailDWalk canRead 0 m4 s4 mf sf evs →
        SailDWalk canRead 0 m0 s0 mf sf (ev0 :: ev1 :: ev2 :: ev3 :: evs)) ∧
      ScalarBoard m4 ∧ StateAgrees canRead m4 s4 ∧
      s4.pc = cBase + BitVec.ofNat 64 18 ∧
      (∀ i < 40, s4.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i) ∧
      s4.mem = mRef ∧
      (s4.reg 5#5).toNat = u64At mRef (x.a + k) ∧ (s4.reg 6#5).toNat = u64At mRef (x.b + k) ∧
      s4.reg 10#5 = addr x.a ∧ s4.reg 11#5 = addr x.b ∧ s4.reg 14#5 = BitVec.ofNat 64 k ∧
      (s4.reg 1#5).toNat % 2 = 0 ∧ s4.reg 2#5 = s0.reg 2#5 ∧
      ev0.sp = s0.reg 2#5 ∧ ev1.sp = s0.reg 2#5 ∧ ev2.sp = s0.reg 2#5 ∧ ev3.sp = s0.reg 2#5 ∧
      ev0.target = none ∧ ev1.target = none ∧ ev2.target = none ∧ ev3.target = none ∧
      ev0.accesses = [] ∧ ev1.accesses = [⟨false, addr (x.a + k), 8⟩] ∧
      ev2.accesses = [] ∧ ev3.accesses = [⟨false, addr (x.b + k), 8⟩] := by
  have hread2_code : readValue s0.mem s0.pc 4 = 0x00e502b3#32 := by rw [hpc0, cread32_code s0.mem cBase 2 (by omega) hcode0]; decide
  have hnrvc2 : isRVC (readValue s0.mem s0.pc 2) = false := by rw [hpc0, cread16_code s0.mem cBase 2 (by omega) hcode0]; decide
  obtain ⟨m1, hs1, hb1, hv1⟩ := cstep_r_add cBase m0 s0 hb0 hv0 hBaseAlign hWinCode hImgRead 2 (by omega) (by decide)
    0x00e502b3#32 14#5 10#5 5#5 hread2_code hnrvc2 (cdec_02 m0 hb0) hpc0
  let s1 := cpuStep s0 ci02
  have hpc1 : s1.pc = cBase + BitVec.ofNat 64 6 := by
    change (cpuPut (cpuAdvance s0 4) 5#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc0, bv64_add_add cBase 2 4 6 rfl]
  have ht0_1 : s1.reg 5#5 = addr (x.a + k) := by
    change (cpuPut (cpuAdvance s0 4) 5#5 (s0.reg 10#5 + s0.reg 14#5)).reg 5#5 = _
    rw [cpuPut_reg_self _ (by decide), ha0, ha4, addr_add_nat x.a k (by unfold Fits at hFitA; omega)]
  have ha0_1 : s1.reg 10#5 = addr x.a := by change (cpuPut (cpuAdvance s0 4) 5#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0]
  have ha1_1 : s1.reg 11#5 = addr x.b := by change (cpuPut (cpuAdvance s0 4) 5#5 _).reg 11#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha1]
  have ha4_1 : s1.reg 14#5 = BitVec.ofNat 64 k := by change (cpuPut (cpuAdvance s0 4) 5#5 _).reg 14#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha4]
  have hra1 : (s1.reg 1#5).toNat % 2 = 0 := by change ((cpuPut (cpuAdvance s0 4) 5#5 _).reg 1#5).toNat % 2 = 0; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]; exact hra0
  have hsp1 : s1.reg 2#5 = s0.reg 2#5 := by change (cpuPut (cpuAdvance s0 4) 5#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]
  have ha_can : canReadSpan canRead (s1.reg 5#5) 8 = true := by rw [ht0_1]; exact canReadSpan_of 8 (hCanA k hk_le)
  have ha_align : (s1.reg 5#5).toNat % 8 = 0 := by
    rw [ht0_1]; unfold Fits at hFitA; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.a + k < 2 ^ 64)]; omega
  have ha_win : RAMWindow (s1.reg 5#5) 8 := by
    rw [ht0_1]; apply ramWindow8_of
    · unfold Fits at hFitA; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.a + k < 2 ^ 64)]; omega
    · exact hCanReadWin
    · exact hCanA k hk_le
  have hread6_code : readValue s1.mem s1.pc 4 = 0x0002b283#32 := by rw [hpc1, cread32_code s1.mem cBase 6 (by omega) hcode0]; decide
  have hnrvc6 : isRVC (readValue s1.mem s1.pc 2) = false := by rw [hpc1, cread16_code s1.mem cBase 6 (by omega) hcode0]; decide
  obtain ⟨m2, hs2, hb2, hv2⟩ := cstep_load8 cBase m1 s1 hb1 hv1 hBaseAlign hWinCode hImgRead 6 (by omega) (by decide)
    0x0002b283#32 5#5 hread6_code hnrvc6 (cdec_06 m1 hb1) hpc1 ha_can ha_align ha_win
  let s2 := cpuStep s1 ci06
  have hpc2 : s2.pc = cBase + BitVec.ofNat 64 10 := by
    change (cpuPut (cpuAdvance s1 4) 5#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc1, bv64_add_add cBase 6 4 10 rfl]
  have ht0_2 : (s2.reg 5#5).toNat = u64At mRef (x.a + k) := by
    change ((cpuPut (cpuAdvance s1 4) 5#5 (read64Mem s1.mem (s1.reg 5#5))).reg 5#5).toNat = _
    rw [cpuPut_reg_self _ (by decide), ht0_1, show s1.mem = mRef from hmem0]; exact read64Mem_toNat_eq_u64At mRef x.a k
  have ha0_2 : s2.reg 10#5 = addr x.a := by change (cpuPut (cpuAdvance s1 4) 5#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_1]
  have ha1_2 : s2.reg 11#5 = addr x.b := by change (cpuPut (cpuAdvance s1 4) 5#5 _).reg 11#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha1_1]
  have ha4_2 : s2.reg 14#5 = BitVec.ofNat 64 k := by change (cpuPut (cpuAdvance s1 4) 5#5 _).reg 14#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha4_1]
  have hra2 : (s2.reg 1#5).toNat % 2 = 0 := by change ((cpuPut (cpuAdvance s1 4) 5#5 _).reg 1#5).toNat % 2 = 0; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]; exact hra1
  have hsp2 : s2.reg 2#5 = s0.reg 2#5 := by change (cpuPut (cpuAdvance s1 4) 5#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp1]
  have hread10_code : readValue s2.mem s2.pc 4 = 0x00e58333#32 := by rw [hpc2, cread32_code s2.mem cBase 10 (by omega) hcode0]; decide
  have hnrvc10 : isRVC (readValue s2.mem s2.pc 2) = false := by rw [hpc2, cread16_code s2.mem cBase 10 (by omega) hcode0]; decide
  obtain ⟨m3, hs3, hb3, hv3⟩ := cstep_r_add cBase m2 s2 hb2 hv2 hBaseAlign hWinCode hImgRead 10 (by omega) (by decide)
    0x00e58333#32 14#5 11#5 6#5 hread10_code hnrvc10 (cdec_0a m2 hb2) hpc2
  let s3 := cpuStep s2 ci0a
  have hpc3 : s3.pc = cBase + BitVec.ofNat 64 14 := by
    change (cpuPut (cpuAdvance s2 4) 6#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc2, bv64_add_add cBase 10 4 14 rfl]
  have ht0_3 : (s3.reg 5#5).toNat = u64At mRef (x.a + k) := by
    change ((cpuPut (cpuAdvance s2 4) 6#5 _).reg 5#5).toNat = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ht0_2]
  have ht1_3 : s3.reg 6#5 = addr (x.b + k) := by
    change (cpuPut (cpuAdvance s2 4) 6#5 (s2.reg 11#5 + s2.reg 14#5)).reg 6#5 = _
    rw [cpuPut_reg_self _ (by decide), ha1_2, ha4_2, addr_add_nat x.b k (by unfold Fits at hFitB; omega)]
  have ha0_3 : s3.reg 10#5 = addr x.a := by change (cpuPut (cpuAdvance s2 4) 6#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_2]
  have ha1_3 : s3.reg 11#5 = addr x.b := by change (cpuPut (cpuAdvance s2 4) 6#5 _).reg 11#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha1_2]
  have ha4_3 : s3.reg 14#5 = BitVec.ofNat 64 k := by change (cpuPut (cpuAdvance s2 4) 6#5 _).reg 14#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha4_2]
  have hra3 : (s3.reg 1#5).toNat % 2 = 0 := by change ((cpuPut (cpuAdvance s2 4) 6#5 _).reg 1#5).toNat % 2 = 0; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]; exact hra2
  have hsp3 : s3.reg 2#5 = s0.reg 2#5 := by change (cpuPut (cpuAdvance s2 4) 6#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp2]
  have hb_can : canReadSpan canRead (s3.reg 6#5) 8 = true := by rw [ht1_3]; exact canReadSpan_of 8 (hCanB k hk_le)
  have hb_align : (s3.reg 6#5).toNat % 8 = 0 := by
    rw [ht1_3]; unfold Fits at hFitB; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.b + k < 2 ^ 64)]; omega
  have hb_win : RAMWindow (s3.reg 6#5) 8 := by
    rw [ht1_3]; apply ramWindow8_of
    · unfold Fits at hFitB; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.b + k < 2 ^ 64)]; omega
    · exact hCanReadWin
    · exact hCanB k hk_le
  have hread14_code : readValue s3.mem s3.pc 4 = 0x00033303#32 := by rw [hpc3, cread32_code s3.mem cBase 14 (by omega) hcode0]; decide
  have hnrvc14 : isRVC (readValue s3.mem s3.pc 2) = false := by rw [hpc3, cread16_code s3.mem cBase 14 (by omega) hcode0]; decide
  obtain ⟨m4, hs4, hb4, hv4⟩ := cstep_load8 cBase m3 s3 hb3 hv3 hBaseAlign hWinCode hImgRead 14 (by omega) (by decide)
    0x00033303#32 6#5 hread14_code hnrvc14 (cdec_0e m3 hb3) hpc3 hb_can hb_align hb_win
  let s4 := cpuStep s3 ci0e
  refine ⟨m4, s4, mkEvent s0 ci02, mkEvent s1 ci06, mkEvent s2 ci0a, mkEvent s3 ci0e,
    fun mf sf evs hw => .step ci02 rfl hs1 hv1 (.step ci06 rfl hs2 hv2 (.step ci0a rfl hs3 hv3 (.step ci0e rfl hs4 hv4 hw))),
    fun mf sf evs hw => .step (by decide) (by decide) hs1 rfl hv1 (.step (by decide) (by decide) hs2 rfl hv2
      (.step (by decide) (by decide) hs3 rfl hv3 (.step (by decide) (by decide) hs4 rfl hv4 hw))),
    hb4, hv4, ?_, hcode0, hmem0, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rfl, hsp1, hsp2, hsp3, rfl, rfl, rfl, rfl,
    rfl, by simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, ht0_1],
    rfl, by simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, ht1_3]⟩
  · change (cpuPut (cpuAdvance s3 4) 6#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc3, bv64_add_add cBase 14 4 18 rfl]
  · change ((cpuPut (cpuAdvance s3 4) 6#5 _).reg 5#5).toNat = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ht0_3]
  · change ((cpuPut (cpuAdvance s3 4) 6#5 (read64Mem s3.mem (s3.reg 6#5))).reg 6#5).toNat = _
    rw [cpuPut_reg_self _ (by decide), ht1_3, show s3.mem = mRef from hmem0]; exact read64Mem_toNat_eq_u64At mRef x.b k
  · change (cpuPut (cpuAdvance s3 4) 6#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_3]
  · change (cpuPut (cpuAdvance s3 4) 6#5 _).reg 11#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha1_3]
  · change (cpuPut (cpuAdvance s3 4) 6#5 _).reg 14#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha4_3]
  · change ((cpuPut (cpuAdvance s3 4) 6#5 _).reg 1#5).toNat % 2 = 0; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]; exact hra3
  · change (cpuPut (cpuAdvance s3 4) 6#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp3]

private theorem u256_eval_branch_tail {canRead : Addr → Nat → Bool}
    (cBase : Addr) (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (mRef : Lantern.Reference.Memory) (x : U256Lo.Args)
    (m4 : SailMachine) (s4 : CPU) (hb4 : ScalarBoard m4) (hv4 : StateAgrees canRead m4 s4)
    (hpc4 : s4.pc = cBase + BitVec.ofNat 64 18)
    (hcode4 : ∀ i < 40, s4.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i)
    (hmem4 : s4.mem = mRef)
    (ht0_4 : (s4.reg 5#5).toNat = u64At mRef (x.a + k)) (ht1_4 : (s4.reg 6#5).toNat = u64At mRef (x.b + k))
    (ha0_4 : s4.reg 10#5 = addr x.a) (ha1_4 : s4.reg 11#5 = addr x.b) (ha4_4 : s4.reg 14#5 = BitVec.ofNat 64 k)
    (hra4 : (s4.reg 1#5).toNat % 2 = 0) (hsp4 : s4.reg 2#5 = s0sp)
    (hk : k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24)
    (hlt : ¬u64At mRef (x.a + k) < u64At mRef (x.b + k))
    (hgt : ¬u64At mRef (x.b + k) < u64At mRef (x.a + k)) :
    ∃ m8 s8 ev4 ev5 ev6 ev7,
      (∀ mf sf evs,
        Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m8 s8 mf sf evs →
        Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m4 s4 mf sf (ev4 :: ev5 :: ev6 :: ev7 :: evs)) ∧
      (∀ mf sf evs, SailDWalk canRead 0 m8 s8 mf sf evs →
        SailDWalk canRead 0 m4 s4 mf sf (ev4 :: ev5 :: ev6 :: ev7 :: evs)) ∧
      ScalarBoard m8 ∧ StateAgrees canRead m8 s8 ∧
      s8.pc = (if k = 0 then cBase + BitVec.ofNat 64 32 else cBase + BitVec.ofNat 64 2) ∧
      (∀ i < 40, s8.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i) ∧
      s8.mem = mRef ∧
      s8.reg 10#5 = addr x.a ∧ s8.reg 11#5 = addr x.b ∧
      s8.reg 14#5 = BitVec.ofNat 64 k + 0xfffffffffffffff8#64 ∧
      (s8.reg 1#5).toNat % 2 = 0 ∧ s8.reg 2#5 = s0sp ∧
      ev4.sp = s0sp ∧ ev5.sp = s0sp ∧ ev6.sp = s0sp ∧ ev7.sp = s0sp ∧
      ev4.target = none ∧ ev5.target = none ∧ ev6.target = none ∧ ev7.target = none ∧
      ev4.accesses = [] ∧ ev5.accesses = [] ∧ ev6.accesses = [] ∧ ev7.accesses = [] := by
  obtain ⟨m5, hs5, hb5, hv5⟩ := cstep_12 cBase m4 s4 hb4 hv4 hBaseAlign hWinCode hImgRead hpc4 hcode4
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 ci12 := ⟨_, rfl⟩
  have hv5' : StateAgrees canRead m5 s5 := hs5_eq ▸ hv5
  have hpc5 : s5.pc = cBase + BitVec.ofNat 64 22 := by
    have hn : ¬(s4.reg 5#5).toNat < (s4.reg 6#5).toNat := by rw [ht0_4, ht1_4]; exact hlt
    rw [hs5_eq]; change (if (s4.reg 5#5).toNat < (s4.reg 6#5).toNat then _ else (cpuAdvance s4 4).pc) = _
    rw [ite_eq_right (fun h => False.elim (hn h)), cpuAdvance_pc, hpc4, bv64_add_add cBase 18 4 22 rfl]
  have hmem5 : s5.mem = mRef := by rw [hs5_eq]; exact hmem4
  have hcode5 : ∀ i < 40, s5.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i := by rw [hs5_eq]; exact hcode4
  have ha0_5 : s5.reg 10#5 = addr x.a := by rw [hs5_eq]; exact ha0_4
  have ha1_5 : s5.reg 11#5 = addr x.b := by rw [hs5_eq]; exact ha1_4
  have ha4_5 : s5.reg 14#5 = BitVec.ofNat 64 k := by rw [hs5_eq]; exact ha4_4
  have hra5 : (s5.reg 1#5).toNat % 2 = 0 := by rw [hs5_eq]; exact hra4
  have hsp5 : s5.reg 2#5 = s0sp := by rw [hs5_eq]; exact hsp4
  have ht0_5 : (s5.reg 5#5).toNat = u64At mRef (x.a + k) := by rw [hs5_eq]; exact ht0_4
  have ht1_5 : (s5.reg 6#5).toNat = u64At mRef (x.b + k) := by rw [hs5_eq]; exact ht1_4
  obtain ⟨m6, hs6, hb6, hv6⟩ := cstep_16 cBase m5 s5 hb5 hv5' hBaseAlign hWinCode hImgRead hpc5 hcode5
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 ci16 := ⟨_, rfl⟩
  have hv6' : StateAgrees canRead m6 s6 := hs6_eq ▸ hv6
  have hpc6 : s6.pc = cBase + BitVec.ofNat 64 26 := by
    have hn : ¬(s5.reg 6#5).toNat < (s5.reg 5#5).toNat := by rw [ht0_5, ht1_5]; exact hgt
    rw [hs6_eq]; change (if (s5.reg 6#5).toNat < (s5.reg 5#5).toNat then _ else (cpuAdvance s5 4).pc) = _
    rw [ite_eq_right (fun h => False.elim (hn h)), cpuAdvance_pc, hpc5, bv64_add_add cBase 22 4 26 rfl]
  have hmem6 : s6.mem = mRef := by rw [hs6_eq]; exact hmem5
  have hcode6 : ∀ i < 40, s6.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i := by rw [hs6_eq]; exact hcode5
  have ha0_6 : s6.reg 10#5 = addr x.a := by rw [hs6_eq]; exact ha0_5
  have ha1_6 : s6.reg 11#5 = addr x.b := by rw [hs6_eq]; exact ha1_5
  have ha4_6 : s6.reg 14#5 = BitVec.ofNat 64 k := by rw [hs6_eq]; exact ha4_5
  have hra6 : (s6.reg 1#5).toNat % 2 = 0 := by rw [hs6_eq]; exact hra5
  have hsp6 : s6.reg 2#5 = s0sp := by rw [hs6_eq]; exact hsp5
  obtain ⟨m7, hs7, hb7, hv7⟩ := cstep_1a cBase m6 s6 hb6 hv6' hBaseAlign hWinCode hImgRead hpc6 hcode6
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 ci1a := ⟨_, rfl⟩
  have hv7' : StateAgrees canRead m7 s7 := hs7_eq ▸ hv7
  have hpc7 : s7.pc = cBase + BitVec.ofNat 64 28 := by
    rw [hs7_eq]; change (cpuPut (cpuAdvance s6 2) 14#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hpc6, bv64_add_add cBase 26 2 28 rfl]
  have hmem7 : s7.mem = mRef := by rw [hs7_eq]; exact hmem6
  have hcode7 : ∀ i < 40, s7.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i := by rw [hs7_eq]; exact hcode6
  have ha0_7 : s7.reg 10#5 = addr x.a := by
    rw [hs7_eq]; change (cpuPut (cpuAdvance s6 2) 14#5 _).reg 10#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]; exact ha0_6
  have ha1_7 : s7.reg 11#5 = addr x.b := by
    rw [hs7_eq]; change (cpuPut (cpuAdvance s6 2) 14#5 _).reg 11#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]; exact ha1_6
  have ha4_7 : s7.reg 14#5 = BitVec.ofNat 64 k + 0xfffffffffffffff8#64 := by
    rw [hs7_eq]; change (cpuPut (cpuAdvance s6 2) 14#5 (s6.reg 14#5 + (0x38#6 : BitVec 6).signExtend 64)).reg 14#5 = _
    rw [cpuPut_reg_self _ (by decide), ha4_6]; rfl
  have hra7 : (s7.reg 1#5).toNat % 2 = 0 := by
    rw [hs7_eq]; change ((cpuPut (cpuAdvance s6 2) 14#5 _).reg 1#5).toNat % 2 = 0
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]; exact hra6
  have hsp7 : s7.reg 2#5 = s0sp := by
    rw [hs7_eq]; change (cpuPut (cpuAdvance s6 2) 14#5 _).reg 2#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]; exact hsp6
  have hbz : zopz0zKzJ_s (s7.reg 14#5) 0#64 = !decide (k = 0) := by
    rw [ha4_7]; rcases hk with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨m8, hs8, hb8, hv8⟩ := cstep_1c cBase m7 s7 hb7 hv7' hBaseAlign hWinCode hImgRead hpc7 hcode7 (!decide (k = 0)) hbz
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 ci1c := ⟨_, rfl⟩
  have hv8' : StateAgrees canRead m8 s8 := hs8_eq ▸ hv8
  have hpc8 : s8.pc = if k = 0 then cBase + BitVec.ofNat 64 32 else cBase + BitVec.ofNat 64 2 := by
    have hstep_pc : s8.pc = if zopz0zKzJ_s (s7.reg 14#5) (s7.reg 0#5) then s7.pc + (0x1fe6#13 : BitVec 13).signExtend 64 else (cpuAdvance s7 4).pc := by
      rw [hs8_eq]; simp [cpuStep, Lantern.Proofs.RISCV64.lantern_u256_lo.cpuStep]
    have hs0 : s7.reg 0#5 = 0#64 := rfl
    rw [hstep_pc, hs0, hbz, cpuAdvance_pc, hpc7]
    rcases hk with rfl | rfl | rfl | rfl
    · simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bv64_add_add cBase 28 4 32 rfl]
    · simp only [show (8 = 0) ↔ False by decide, decide_false, Bool.not_false, ↓reduceIte, BitVec.add_assoc]
      exact congrArg (cBase + ·) (by decide)
    · simp only [show (16 = 0) ↔ False by decide, decide_false, Bool.not_false, ↓reduceIte, BitVec.add_assoc]
      exact congrArg (cBase + ·) (by decide)
    · simp only [show (24 = 0) ↔ False by decide, decide_false, Bool.not_false, ↓reduceIte, BitVec.add_assoc]
      exact congrArg (cBase + ·) (by decide)
  have hmem8 : s8.mem = mRef := by rw [hs8_eq]; exact hmem7
  have hcode8 : ∀ i < 40, s8.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i := by rw [hs8_eq]; exact hcode7
  have ha0_8 : s8.reg 10#5 = addr x.a := by rw [hs8_eq]; exact ha0_7
  have ha1_8 : s8.reg 11#5 = addr x.b := by rw [hs8_eq]; exact ha1_7
  have ha4_8 : s8.reg 14#5 = BitVec.ofNat 64 k + 0xfffffffffffffff8#64 := by rw [hs8_eq]; exact ha4_7
  have hra8 : (s8.reg 1#5).toNat % 2 = 0 := by rw [hs8_eq]; exact hra7
  have hsp8 : s8.reg 2#5 = s0sp := by rw [hs8_eq]; exact hsp7
  exact ⟨m8, s8, mkEvent s4 ci12, mkEvent s5 ci16, mkEvent s6 ci1a, mkEvent s7 ci1c,
    fun mf sf evs hw => by
      subst hs5_eq; subst hs6_eq; subst hs7_eq; subst hs8_eq
      exact .step ci12 rfl hs5 hv5 (.step ci16 rfl hs6 hv6 (.step ci1a rfl hs7 hv7 (.step ci1c rfl hs8 hv8 hw))),
    fun mf sf evs hw => .step (by decide) (by decide) hs5 hs5_eq hv5' (.step (by decide) (by decide) hs6 hs6_eq hv6'
      (.step (by decide) (by decide) hs7 hs7_eq hv7' (.step (by decide) (by decide) hs8 hs8_eq hv8' hw))),
    hb8, hv8', hpc8, hcode8, hmem8, ha0_8, ha1_8, ha4_8, hra8, hsp8,
    hsp4, hsp5, hsp6, hsp7, rfl, rfl, rfl, rfl,
    by simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt],
    by simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt],
    by simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt],
    by simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt]⟩

private theorem u256_eval_iter_lt {canRead : Addr → Nat → Bool}
    (cBase : Addr) (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (x : U256Lo.Args) (mRef : Lantern.Reference.Memory)
    (n : Nat) (m0 s0 m4 s4 : _) (hb4 : ScalarBoard m4) (hv4 : StateAgrees canRead m4 s4)
    (hpc4 : s4.pc = cBase + BitVec.ofNat 64 18)
    (hcode4 : ∀ i < 40, s4.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i)
    (hmem4 : s4.mem = mRef)
    (ht0_4 : (s4.reg 5#5).toNat = u64At mRef (x.a + 8 * n))
    (ht1_4 : (s4.reg 6#5).toNat = u64At mRef (x.b + 8 * n))
    (hra4 : (s4.reg 1#5).toNat % 2 = 0) (hsp4 : s4.reg 2#5 = s0.reg 2#5)
    (ev0 ev1 ev2 ev3 : Event)
    (hl0 : ev0.sp = s0.reg 2#5) (hl1 : ev1.sp = s0.reg 2#5)
    (hl2 : ev2.sp = s0.reg 2#5) (hl3 : ev3.sp = s0.reg 2#5)
    (ht0 : ev0.target = none) (ht1 : ev1.target = none)
    (ht2 : ev2.target = none) (ht3 : ev3.target = none)
    (ha_0 : ev0.accesses = []) (ha_1 : ev1.accesses = [⟨false, addr (x.a + 8 * n), 8⟩])
    (ha_2 : ev2.accesses = []) (ha_3 : ev3.accesses = [⟨false, addr (x.b + 8 * n), 8⟩])
    (hpreW : ∀ mf sf evs, Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m4 s4 mf sf evs →
      Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf sf (ev0 :: ev1 :: ev2 :: ev3 :: evs))
    (hpreD : ∀ mf sf evs, SailDWalk canRead 0 m4 s4 mf sf evs →
      SailDWalk canRead 0 m0 s0 mf sf (ev0 :: ev1 :: ev2 :: ev3 :: evs))
    (hlt : u64At mRef (x.a + 8 * n) < u64At mRef (x.b + 8 * n)) :
    ∃ mf f evs,
      Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf f evs ∧
      SailDWalk canRead 0 m0 s0 mf f evs ∧
      ScalarBoard mf ∧
      f.mem = mRef ∧
      (∀ ev ∈ evs, ev.sp = s0.reg 2#5 ∧ ev.target = none) ∧
      ((evs.flatMap Event.accesses).filter (fun da => da.write == true)) = [] ∧
      ((evs.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses =
        limbsReadsFrom n mRef x ∧
      evs.length = limbsStepsFrom n mRef x := by
  obtain ⟨m5, hs5, hb5, hv5⟩ := cstep_12 cBase m4 s4 hb4 hv4 hBaseAlign hWinCode hImgRead hpc4 hcode4
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 ci12 := ⟨_, rfl⟩
  have hv5' : StateAgrees canRead m5 s5 := hs5_eq ▸ hv5
  have hpc5 : s5.pc = cBase + BitVec.ofNat 64 36 := by
    have hlt' : (s4.reg 5#5).toNat < (s4.reg 6#5).toNat := by rw [ht0_4, ht1_4]; exact hlt
    rw [hs5_eq]; change (if (s4.reg 5#5).toNat < (s4.reg 6#5).toNat then s4.pc + (18#13 : BitVec 13).signExtend 64 else _) = _
    simp only [hlt', ↓reduceIte, hpc4]
    rw [show (18#13 : BitVec 13).signExtend 64 = 18#64 from rfl, bv64_add_add cBase 18 18 36 rfl]
  have hra5 : (s5.reg 1#5).toNat % 2 = 0 := by rw [hs5_eq]; exact hra4
  have hsp5 : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5_eq]; exact hsp4
  have hcode5 : ∀ i < 40, s5.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i := by rw [hs5_eq]; exact hcode4
  have hmem5 : s5.mem = mRef := by rw [hs5_eq]; exact hmem4
  obtain ⟨mf, f, evs, hW_tail, hD_tail, hbf, hfmem, hev_tail, hlen_tail⟩ :=
    u256_eval_ret1 cBase hBaseAlign hWinCode hImgRead m5 s5 hb5 hv5' hpc5 hcode5 hra5
  let ev4 := mkEvent s4 ci12
  refine ⟨mf, f, ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: evs,
    hpreW _ _ _ (by subst hs5_eq; exact .step ci12 rfl hs5 hv5 hW_tail),
    hpreD _ _ _ (.step (by decide) (by decide) hs5 hs5_eq hv5' hD_tail),
    hbf, hfmem.trans hmem5, ?_, ?_, ?_, ?_⟩
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | hev
    · exact ⟨hl0, ht0⟩
    · exact ⟨hl1, ht1⟩
    · exact ⟨hl2, ht2⟩
    · exact ⟨hl3, ht3⟩
    · exact ⟨hsp4, rfl⟩
    · have h := hev_tail ev hev; exact ⟨h.1.trans hsp5, h.2.2⟩
  · have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have hacc4 : ev4.accesses = [] := rfl
    simp [List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, hacc4, hacc_tail]
  · have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have hacc4 : ev4.accesses = [] := rfl
    have hread_eq : limbsReadsFrom n mRef x = acc8Addrs (x.a + 8 * n) ++ acc8Addrs (x.b + 8 * n) := by
      cases n with
      | zero => simp [limbsReadsFrom]
      | succ k' => simp [limbsReadsFrom, Nat.ne_of_lt hlt]
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      ha_0, ha_1, ha_2, ha_3, hacc4, hacc_tail, hread_eq]
    simp [acc8Addrs]
  · have hst_eq : limbsStepsFrom n mRef x = 7 := by
      cases n with
      | zero =>
        have hlt0 : u64At mRef x.a < u64At mRef x.b := by simpa using hlt
        simp [limbsStepsFrom, hlt0]
      | succ k' => simp [limbsStepsFrom, hlt]
    simp [hlen_tail, hst_eq]

private theorem u256_eval_iter_gt {canRead : Addr → Nat → Bool}
    (cBase : Addr) (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (x : U256Lo.Args) (mRef : Lantern.Reference.Memory)
    (n : Nat) (m0 s0 m4 s4 : _) (hb4 : ScalarBoard m4) (hv4 : StateAgrees canRead m4 s4)
    (hpc4 : s4.pc = cBase + BitVec.ofNat 64 18)
    (hcode4 : ∀ i < 40, s4.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i)
    (hmem4 : s4.mem = mRef)
    (ht0_4 : (s4.reg 5#5).toNat = u64At mRef (x.a + 8 * n))
    (ht1_4 : (s4.reg 6#5).toNat = u64At mRef (x.b + 8 * n))
    (hra4 : (s4.reg 1#5).toNat % 2 = 0) (hsp4 : s4.reg 2#5 = s0.reg 2#5)
    (ev0 ev1 ev2 ev3 : Event)
    (hl0 : ev0.sp = s0.reg 2#5) (hl1 : ev1.sp = s0.reg 2#5)
    (hl2 : ev2.sp = s0.reg 2#5) (hl3 : ev3.sp = s0.reg 2#5)
    (ht0 : ev0.target = none) (ht1 : ev1.target = none)
    (ht2 : ev2.target = none) (ht3 : ev3.target = none)
    (ha_0 : ev0.accesses = []) (ha_1 : ev1.accesses = [⟨false, addr (x.a + 8 * n), 8⟩])
    (ha_2 : ev2.accesses = []) (ha_3 : ev3.accesses = [⟨false, addr (x.b + 8 * n), 8⟩])
    (hpreW : ∀ mf sf evs, Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m4 s4 mf sf evs →
      Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf sf (ev0 :: ev1 :: ev2 :: ev3 :: evs))
    (hpreD : ∀ mf sf evs, SailDWalk canRead 0 m4 s4 mf sf evs →
      SailDWalk canRead 0 m0 s0 mf sf (ev0 :: ev1 :: ev2 :: ev3 :: evs))
    (hlt : ¬u64At mRef (x.a + 8 * n) < u64At mRef (x.b + 8 * n))
    (hgt : u64At mRef (x.b + 8 * n) < u64At mRef (x.a + 8 * n)) :
    ∃ mf f evs,
      Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf f evs ∧
      SailDWalk canRead 0 m0 s0 mf f evs ∧
      ScalarBoard mf ∧
      f.mem = mRef ∧
      (∀ ev ∈ evs, ev.sp = s0.reg 2#5 ∧ ev.target = none) ∧
      ((evs.flatMap Event.accesses).filter (fun da => da.write == true)) = [] ∧
      ((evs.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses =
        limbsReadsFrom n mRef x ∧
      evs.length = limbsStepsFrom n mRef x := by
  obtain ⟨m5, hs5, hb5, hv5⟩ := cstep_12 cBase m4 s4 hb4 hv4 hBaseAlign hWinCode hImgRead hpc4 hcode4
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 ci12 := ⟨_, rfl⟩
  have hv5' : StateAgrees canRead m5 s5 := hs5_eq ▸ hv5
  have hpc5 : s5.pc = cBase + BitVec.ofNat 64 22 := by
    have hlt' : ¬(s4.reg 5#5).toNat < (s4.reg 6#5).toNat := by rw [ht0_4, ht1_4]; exact hlt
    rw [hs5_eq]; change (if (s4.reg 5#5).toNat < (s4.reg 6#5).toNat then _ else (cpuAdvance s4 4).pc) = _
    simp only [hlt', ↓reduceIte, cpuAdvance_pc, hpc4]
    rw [bv64_add_add cBase 18 4 22 rfl]
  have hcode5 : ∀ i < 40, s5.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i := by rw [hs5_eq]; exact hcode4
  have hmem5 : s5.mem = mRef := by rw [hs5_eq]; exact hmem4
  have ht0_5 : (s5.reg 5#5).toNat = u64At mRef (x.a + 8 * n) := by rw [hs5_eq]; exact ht0_4
  have ht1_5 : (s5.reg 6#5).toNat = u64At mRef (x.b + 8 * n) := by rw [hs5_eq]; exact ht1_4
  have hra5 : (s5.reg 1#5).toNat % 2 = 0 := by rw [hs5_eq]; exact hra4
  have hsp5 : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5_eq]; exact hsp4
  obtain ⟨m6, hs6, hb6, hv6⟩ := cstep_16 cBase m5 s5 hb5 hv5' hBaseAlign hWinCode hImgRead hpc5 hcode5
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 ci16 := ⟨_, rfl⟩
  have hv6' : StateAgrees canRead m6 s6 := hs6_eq ▸ hv6
  have hpc6 : s6.pc = cBase + BitVec.ofNat 64 32 := by
    have hgt' : (s5.reg 6#5).toNat < (s5.reg 5#5).toNat := by rw [ht0_5, ht1_5]; exact hgt
    rw [hs6_eq]; change (if (s5.reg 6#5).toNat < (s5.reg 5#5).toNat then s5.pc + (10#13 : BitVec 13).signExtend 64 else _) = _
    simp only [hgt', ↓reduceIte, hpc5]
    rw [show (10#13 : BitVec 13).signExtend 64 = 10#64 from rfl, bv64_add_add cBase 22 10 32 rfl]
  have hra6 : (s6.reg 1#5).toNat % 2 = 0 := by rw [hs6_eq]; exact hra5
  have hsp6 : s6.reg 2#5 = s0.reg 2#5 := by rw [hs6_eq]; exact hsp5
  have hcode6 : ∀ i < 40, s6.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i := by rw [hs6_eq]; exact hcode5
  have hmem6 : s6.mem = mRef := by rw [hs6_eq]; exact hmem5
  obtain ⟨mf, f, evs, hW_tail, hD_tail, hbf, hfmem, hev_tail, hlen_tail⟩ :=
    u256_eval_ret0 cBase hBaseAlign hWinCode hImgRead m6 s6 hb6 hv6' hpc6 hcode6 hra6
  let ev4 := mkEvent s4 ci12; let ev5 := mkEvent s5 ci16
  refine ⟨mf, f, ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: evs,
    hpreW _ _ _ (by subst hs5_eq; subst hs6_eq; exact .step ci12 rfl hs5 hv5 (.step ci16 rfl hs6 hv6 hW_tail)),
    hpreD _ _ _ (.step (by decide) (by decide) hs5 hs5_eq hv5' (.step (by decide) (by decide) hs6 hs6_eq hv6' hD_tail)),
    hbf, hfmem.trans hmem6, ?_, ?_, ?_, ?_⟩
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact ⟨hl0, ht0⟩
    · exact ⟨hl1, ht1⟩
    · exact ⟨hl2, ht2⟩
    · exact ⟨hl3, ht3⟩
    · exact ⟨hsp4, rfl⟩
    · exact ⟨hsp5, rfl⟩
    · have h := hev_tail ev hev; exact ⟨h.1.trans hsp6, h.2.2⟩
  · have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have hacc4 : ev4.accesses = [] := rfl
    have hacc5 : ev5.accesses = [] := rfl
    simp [List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, hacc4, hacc5, hacc_tail]
  · have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have hacc4 : ev4.accesses = [] := rfl
    have hacc5 : ev5.accesses = [] := rfl
    have hread_eq : limbsReadsFrom n mRef x = acc8Addrs (x.a + 8 * n) ++ acc8Addrs (x.b + 8 * n) := by
      cases n with
      | zero => simp [limbsReadsFrom]
      | succ k' => simp [limbsReadsFrom, Nat.ne_of_gt hgt]
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_cons, List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, hacc4, hacc5, hacc_tail, hread_eq]
    simp [acc8Addrs]
  · have hst_eq : limbsStepsFrom n mRef x = 8 := by
      cases n with
      | zero =>
        have hlt0 : ¬u64At mRef x.a < u64At mRef x.b := by simpa using hlt
        have hgt0 : u64At mRef x.b < u64At mRef x.a := by simpa using hgt
        simp [limbsStepsFrom, hlt0, hgt0]
      | succ k' => simp [limbsStepsFrom, hlt, hgt]
    simp [hlen_tail, hst_eq]

private theorem u256_eval_iter_eq_zero {canRead : Addr → Nat → Bool}
    (cBase : Addr) (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (x : U256Lo.Args) (mRef : Lantern.Reference.Memory)
    (m0 s0 m4 s4 m8 s8 : _) (hb8 : ScalarBoard m8) (hv8 : StateAgrees canRead m8 s8)
    (hpc8 : s8.pc = if (0 : Nat) = 0 then cBase + BitVec.ofNat 64 32 else cBase + BitVec.ofNat 64 2)
    (hcode8 : ∀ i < 40, s8.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i)
    (hmem8 : s8.mem = mRef)
    (hra8 : (s8.reg 1#5).toNat % 2 = 0) (hsp8 : s8.reg 2#5 = s0.reg 2#5)
    (ev0 ev1 ev2 ev3 ev4 ev5 ev6 ev7 : Event)
    (hl0 : ev0.sp = s0.reg 2#5) (hl1 : ev1.sp = s0.reg 2#5)
    (hl2 : ev2.sp = s0.reg 2#5) (hl3 : ev3.sp = s0.reg 2#5)
    (hl4 : ev4.sp = s0.reg 2#5) (hl5 : ev5.sp = s0.reg 2#5)
    (hl6 : ev6.sp = s0.reg 2#5) (hl7 : ev7.sp = s0.reg 2#5)
    (ht0 : ev0.target = none) (ht1 : ev1.target = none)
    (ht2 : ev2.target = none) (ht3 : ev3.target = none)
    (ht4 : ev4.target = none) (ht5 : ev5.target = none)
    (ht6 : ev6.target = none) (ht7 : ev7.target = none)
    (ha_0 : ev0.accesses = []) (ha_1 : ev1.accesses = [⟨false, addr (x.a + 8 * 0), 8⟩])
    (ha_2 : ev2.accesses = []) (ha_3 : ev3.accesses = [⟨false, addr (x.b + 8 * 0), 8⟩])
    (ha_4 : ev4.accesses = []) (ha_5 : ev5.accesses = []) (ha_6 : ev6.accesses = []) (ha_7 : ev7.accesses = [])
    (hpreW : ∀ mf sf evs, Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m4 s4 mf sf evs →
      Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf sf (ev0 :: ev1 :: ev2 :: ev3 :: evs))
    (hpreD : ∀ mf sf evs, SailDWalk canRead 0 m4 s4 mf sf evs →
      SailDWalk canRead 0 m0 s0 mf sf (ev0 :: ev1 :: ev2 :: ev3 :: evs))
    (hmidW : ∀ mf sf evs, Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m8 s8 mf sf evs →
      Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m4 s4 mf sf (ev4 :: ev5 :: ev6 :: ev7 :: evs))
    (hmidD : ∀ mf sf evs, SailDWalk canRead 0 m8 s8 mf sf evs →
      SailDWalk canRead 0 m4 s4 mf sf (ev4 :: ev5 :: ev6 :: ev7 :: evs))
    (hlt : ¬u64At mRef (x.a + 8 * 0) < u64At mRef (x.b + 8 * 0))
    (hgt : ¬u64At mRef (x.b + 8 * 0) < u64At mRef (x.a + 8 * 0)) :
    ∃ mf f evs,
      Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf f evs ∧
      SailDWalk canRead 0 m0 s0 mf f evs ∧
      ScalarBoard mf ∧
      f.mem = mRef ∧
      (∀ ev ∈ evs, ev.sp = s0.reg 2#5 ∧ ev.target = none) ∧
      ((evs.flatMap Event.accesses).filter (fun da => da.write == true)) = [] ∧
      ((evs.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses =
        limbsReadsFrom 0 mRef x ∧
      evs.length = limbsStepsFrom 0 mRef x := by
  have hpc8' : s8.pc = cBase + BitVec.ofNat 64 32 := by simpa using hpc8
  obtain ⟨mf, f, evs, hW_tail, hD_tail, hbf, hfmem, hev_tail, hlen_tail⟩ :=
    u256_eval_ret0 cBase hBaseAlign hWinCode hImgRead m8 s8 hb8 hv8 hpc8' hcode8 hra8
  refine ⟨mf, f, ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs,
    hpreW _ _ _ (hmidW _ _ _ hW_tail), hpreD _ _ _ (hmidD _ _ _ hD_tail),
    hbf, hfmem.trans hmem8, ?_, ?_, ?_, ?_⟩
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact ⟨hl0, ht0⟩
    · exact ⟨hl1, ht1⟩
    · exact ⟨hl2, ht2⟩
    · exact ⟨hl3, ht3⟩
    · exact ⟨hl4, ht4⟩
    · exact ⟨hl5, ht5⟩
    · exact ⟨hl6, ht6⟩
    · exact ⟨hl7, ht7⟩
    · have h := hev_tail ev hev; exact ⟨h.1.trans hsp8, h.2.2⟩
  · have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    simp [List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, ha_4, ha_5, ha_6, ha_7, hacc_tail]
  · have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      ha_0, ha_1, ha_2, ha_3, ha_4, ha_5, ha_6, ha_7, hacc_tail]
    simp [limbsReadsFrom, acc8Addrs]
  · have hst_eq : limbsStepsFrom 0 mRef x = 10 := by
      simp [limbsStepsFrom, show ¬u64At mRef x.a < u64At mRef x.b by simpa using hlt,
        show ¬u64At mRef x.b < u64At mRef x.a by simpa using hgt]
    simp [hlen_tail, hst_eq]

private theorem u256_eval_iter_eq_succ {canRead : Addr → Nat → Bool}
    (x : U256Lo.Args) (mRef : Lantern.Reference.Memory)
    (m' : Nat) (m0 s0 m4 s4 m8 s8 : _)
    (hsp8 : s8.reg 2#5 = s0.reg 2#5)
    (ev0 ev1 ev2 ev3 ev4 ev5 ev6 ev7 : Event)
    (hl0 : ev0.sp = s0.reg 2#5) (hl1 : ev1.sp = s0.reg 2#5)
    (hl2 : ev2.sp = s0.reg 2#5) (hl3 : ev3.sp = s0.reg 2#5)
    (hl4 : ev4.sp = s0.reg 2#5) (hl5 : ev5.sp = s0.reg 2#5)
    (hl6 : ev6.sp = s0.reg 2#5) (hl7 : ev7.sp = s0.reg 2#5)
    (ht0 : ev0.target = none) (ht1 : ev1.target = none)
    (ht2 : ev2.target = none) (ht3 : ev3.target = none)
    (ht4 : ev4.target = none) (ht5 : ev5.target = none)
    (ht6 : ev6.target = none) (ht7 : ev7.target = none)
    (ha_0 : ev0.accesses = []) (ha_1 : ev1.accesses = [⟨false, addr (x.a + 8 * (m' + 1)), 8⟩])
    (ha_2 : ev2.accesses = []) (ha_3 : ev3.accesses = [⟨false, addr (x.b + 8 * (m' + 1)), 8⟩])
    (ha_4 : ev4.accesses = []) (ha_5 : ev5.accesses = []) (ha_6 : ev6.accesses = []) (ha_7 : ev7.accesses = [])
    (hpreW : ∀ mf sf evs, Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m4 s4 mf sf evs →
      Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf sf (ev0 :: ev1 :: ev2 :: ev3 :: evs))
    (hpreD : ∀ mf sf evs, SailDWalk canRead 0 m4 s4 mf sf evs →
      SailDWalk canRead 0 m0 s0 mf sf (ev0 :: ev1 :: ev2 :: ev3 :: evs))
    (hmidW : ∀ mf sf evs, Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m8 s8 mf sf evs →
      Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m4 s4 mf sf (ev4 :: ev5 :: ev6 :: ev7 :: evs))
    (hmidD : ∀ mf sf evs, SailDWalk canRead 0 m8 s8 mf sf evs →
      SailDWalk canRead 0 m4 s4 mf sf (ev4 :: ev5 :: ev6 :: ev7 :: evs))
    (heq : u64At mRef (x.a + 8 * (m' + 1)) = u64At mRef (x.b + 8 * (m' + 1)))
    (mf : SailMachine) (f : CPU) (evs : List Event)
    (hW_tail : Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m8 s8 mf f evs)
    (hD_tail : SailDWalk canRead 0 m8 s8 mf f evs)
    (hbf : ScalarBoard mf) (hfmem : f.mem = mRef)
    (hev_tail : ∀ ev ∈ evs, ev.sp = s8.reg 2#5 ∧ ev.target = none)
    (hwr_tail : (evs.flatMap Event.accesses).filter (fun da => da.write == true) = [])
    (hrd_tail : ((evs.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses =
      limbsReadsFrom m' mRef x)
    (hlen_tail : evs.length = limbsStepsFrom m' mRef x) :
    ∃ mf' f' evs',
      Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf' f' evs' ∧
      SailDWalk canRead 0 m0 s0 mf' f' evs' ∧
      ScalarBoard mf' ∧
      f'.mem = mRef ∧
      (∀ ev ∈ evs', ev.sp = s0.reg 2#5 ∧ ev.target = none) ∧
      ((evs'.flatMap Event.accesses).filter (fun da => da.write == true)) = [] ∧
      ((evs'.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses =
        limbsReadsFrom (m' + 1) mRef x ∧
      evs'.length = limbsStepsFrom (m' + 1) mRef x := by
  refine ⟨mf, f, ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs,
    hpreW _ _ _ (hmidW _ _ _ hW_tail), hpreD _ _ _ (hmidD _ _ _ hD_tail),
    hbf, hfmem, ?_, ?_, ?_, ?_⟩
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact ⟨hl0, ht0⟩
    · exact ⟨hl1, ht1⟩
    · exact ⟨hl2, ht2⟩
    · exact ⟨hl3, ht3⟩
    · exact ⟨hl4, ht4⟩
    · exact ⟨hl5, ht5⟩
    · exact ⟨hl6, ht6⟩
    · exact ⟨hl7, ht7⟩
    · have h := hev_tail ev hev; exact ⟨h.1.trans hsp8, h.2⟩
  · simp only [List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, ha_4, ha_5, ha_6, ha_7,
      List.nil_append, List.cons_append, List.filter_cons]
    exact hwr_tail
  · have hfilt : (fun da : DataAccess => da.write == false) = (fun da : DataAccess => !da.write) := by
      funext da; cases da.write <;> rfl
    have hrd_tail' : (evs.flatMap Event.accesses |>.filter (fun da => !da.write)).flatMap DataAccess.addresses =
        limbsReadsFrom m' mRef x := hfilt ▸ hrd_tail
    simp only [List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, ha_4, ha_5, ha_6, ha_7,
      List.nil_append, List.cons_append, List.filter_cons]
    simp [limbsReadsFrom, heq, acc8Addrs, hrd_tail']
  · simp [hlen_tail, limbsStepsFrom, heq]; omega

private theorem u256_eval_iter {canRead : Addr → Nat → Bool}
    (cBase : Addr) (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (hCanReadWin : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (x : U256Lo.Args) (hAlignA : x.a % 8 = 0) (hFitA : Fits x.a 32) (hAlignB : x.b % 8 = 0) (hFitB : Fits x.b 32)
    (hCanA : ∀ off, off + 8 ≤ 32 → ∀ j < 8, canRead (addr (x.a + off) + BitVec.ofNat 64 j) 1 = true)
    (hCanB : ∀ off, off + 8 ≤ 32 → ∀ j < 8, canRead (addr (x.b + off) + BitVec.ofNat 64 j) 1 = true)
    (mRef : Lantern.Reference.Memory) :
    ∀ (n : Nat) (_hn : n ≤ 3) (m0 : SailMachine) (s0 : CPU),
      ScalarBoard m0 → StateAgrees canRead m0 s0 →
      s0.pc = cBase + BitVec.ofNat 64 2 →
      (∀ i < 40, s0.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i) →
      s0.mem = mRef → s0.reg 10#5 = addr x.a → s0.reg 11#5 = addr x.b →
      s0.reg 14#5 = BitVec.ofNat 64 (8 * n) → (s0.reg 1#5).toNat % 2 = 0 →
      ∃ mf f evs,
        Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf f evs ∧
        SailDWalk canRead 0 m0 s0 mf f evs ∧
        ScalarBoard mf ∧
        f.mem = mRef ∧
        (∀ ev ∈ evs, ev.sp = s0.reg 2#5 ∧ ev.target = none) ∧
        ((evs.flatMap Event.accesses).filter (fun da => da.write == true)) = [] ∧
        ((evs.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses =
          limbsReadsFrom n mRef x ∧
        evs.length = limbsStepsFrom n mRef x
  := by
  intro n
  induction n with
  | zero =>
    intro _hn m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0
    have hk_le : 8 * 0 + 8 ≤ 32 := by omega
    have hk_align : (8 * 0) % 8 = 0 := by omega
    obtain ⟨m4, s4, ev0, ev1, ev2, ev3, hpreW, hpreD, hb4, hv4, hpc4, hcode4, hmem4,
      ht0_4, ht1_4, ha0_4, ha1_4, ha4_4, hra4, hsp4,
      hl0, hl1, hl2, hl3, ht0, ht1, ht2, ht3, ha_0, ha_1, ha_2, ha_3⟩ :=
      u256_eval_cmp_prefix cBase hBaseAlign hWinCode hImgRead hCanReadWin x hAlignA hFitA hAlignB hFitB hCanA hCanB mRef
        (8 * 0) hk_le hk_align m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0
    by_cases hlt : u64At mRef (x.a + 8 * 0) < u64At mRef (x.b + 8 * 0)
    · exact u256_eval_iter_lt cBase hBaseAlign hWinCode hImgRead x mRef 0 m0 s0 m4 s4 hb4 hv4 hpc4 hcode4 hmem4
        ht0_4 ht1_4 hra4 hsp4 ev0 ev1 ev2 ev3 hl0 hl1 hl2 hl3 ht0 ht1 ht2 ht3 ha_0 ha_1 ha_2 ha_3
        hpreW hpreD hlt
    · by_cases hgt : u64At mRef (x.b + 8 * 0) < u64At mRef (x.a + 8 * 0)
      · exact u256_eval_iter_gt cBase hBaseAlign hWinCode hImgRead x mRef 0 m0 s0 m4 s4 hb4 hv4 hpc4 hcode4 hmem4
          ht0_4 ht1_4 hra4 hsp4 ev0 ev1 ev2 ev3 hl0 hl1 hl2 hl3 ht0 ht1 ht2 ht3 ha_0 ha_1 ha_2 ha_3
          hpreW hpreD hlt hgt
      · have hk_disj : 8 * 0 = 0 ∨ 8 * 0 = 8 ∨ 8 * 0 = 16 ∨ 8 * 0 = 24 := by omega
        obtain ⟨m8, s8, ev4, ev5, ev6, ev7, hmidW, hmidD, hb8, hv8, hpc8, hcode8, hmem8,
          _, _, _, hra8, hsp8, hl4, hl5, hl6, hl7, ht4, ht5, ht6, ht7, ha_4, ha_5, ha_6, ha_7⟩ :=
          u256_eval_branch_tail cBase hBaseAlign hWinCode hImgRead mRef x m4 s4 hb4 hv4 hpc4 hcode4 hmem4
            ht0_4 ht1_4 ha0_4 ha1_4 ha4_4 hra4 hsp4 hk_disj hlt hgt
        exact u256_eval_iter_eq_zero cBase hBaseAlign hWinCode hImgRead x mRef m0 s0 m4 s4 m8 s8 hb8 hv8
          hpc8 hcode8 hmem8 hra8 hsp8 ev0 ev1 ev2 ev3 ev4 ev5 ev6 ev7 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7
          ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ha_0 ha_1 ha_2 ha_3 ha_4 ha_5 ha_6 ha_7
          hpreW hpreD hmidW hmidD hlt hgt
  | succ m' ih =>
    intro hn m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0
    have hk_le : 8 * (m' + 1) + 8 ≤ 32 := by omega
    have hk_align : (8 * (m' + 1)) % 8 = 0 := by omega
    obtain ⟨m4, s4, ev0, ev1, ev2, ev3, hpreW, hpreD, hb4, hv4, hpc4, hcode4, hmem4,
      ht0_4, ht1_4, ha0_4, ha1_4, ha4_4, hra4, hsp4,
      hl0, hl1, hl2, hl3, ht0, ht1, ht2, ht3, ha_0, ha_1, ha_2, ha_3⟩ :=
      u256_eval_cmp_prefix cBase hBaseAlign hWinCode hImgRead hCanReadWin x hAlignA hFitA hAlignB hFitB hCanA hCanB mRef
        (8 * (m' + 1)) hk_le hk_align m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0
    by_cases hlt : u64At mRef (x.a + 8 * (m' + 1)) < u64At mRef (x.b + 8 * (m' + 1))
    · exact u256_eval_iter_lt cBase hBaseAlign hWinCode hImgRead x mRef (m' + 1) m0 s0 m4 s4 hb4 hv4 hpc4 hcode4 hmem4
        ht0_4 ht1_4 hra4 hsp4 ev0 ev1 ev2 ev3 hl0 hl1 hl2 hl3 ht0 ht1 ht2 ht3 ha_0 ha_1 ha_2 ha_3
        hpreW hpreD hlt
    · by_cases hgt : u64At mRef (x.b + 8 * (m' + 1)) < u64At mRef (x.a + 8 * (m' + 1))
      · exact u256_eval_iter_gt cBase hBaseAlign hWinCode hImgRead x mRef (m' + 1) m0 s0 m4 s4 hb4 hv4 hpc4 hcode4 hmem4
          ht0_4 ht1_4 hra4 hsp4 ev0 ev1 ev2 ev3 hl0 hl1 hl2 hl3 ht0 ht1 ht2 ht3 ha_0 ha_1 ha_2 ha_3
          hpreW hpreD hlt hgt
      · have heq : u64At mRef (x.a + 8 * (m' + 1)) = u64At mRef (x.b + 8 * (m' + 1)) := by omega
        have hk_disj : 8 * (m' + 1) = 0 ∨ 8 * (m' + 1) = 8 ∨ 8 * (m' + 1) = 16 ∨ 8 * (m' + 1) = 24 := by omega
        obtain ⟨m8, s8, ev4, ev5, ev6, ev7, hmidW, hmidD, hb8, hv8, hpc8, hcode8, hmem8,
          ha0_8, ha1_8, ha4_8, hra8, hsp8, hl4, hl5, hl6, hl7, ht4, ht5, ht6, ht7, ha_4, ha_5, ha_6, ha_7⟩ :=
          u256_eval_branch_tail cBase hBaseAlign hWinCode hImgRead mRef x m4 s4 hb4 hv4 hpc4 hcode4 hmem4
            ht0_4 ht1_4 ha0_4 ha1_4 ha4_4 hra4 hsp4 hk_disj hlt hgt
        have hne0 : 8 * (m' + 1) ≠ 0 := by omega
        have hpc8' : s8.pc = cBase + BitVec.ofNat 64 2 := by simpa [hne0] using hpc8
        have ha4_8' : s8.reg 14#5 = BitVec.ofNat 64 (8 * m') := by
          rw [ha4_8]; rcases (by omega : m' = 0 ∨ m' = 1 ∨ m' = 2) with rfl | rfl | rfl <;> decide
        obtain ⟨mf, f, evs, hW_tail, hD_tail, hbf, hfmem, hev_tail, hwr_tail, hrd_tail, hlen_tail⟩ :=
          ih (by omega) m8 s8 hb8 hv8 hpc8' hcode8 hmem8 ha0_8 ha1_8 ha4_8' hra8
        exact u256_eval_iter_eq_succ x mRef m' m0 s0 m4 s4 m8 s8 hsp8
          ev0 ev1 ev2 ev3 ev4 ev5 ev6 ev7 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7
          ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ha_0 ha_1 ha_2 ha_3 ha_4 ha_5 ha_6 ha_7
          hpreW hpreD hmidW hmidD heq mf f evs hW_tail hD_tail hbf hfmem hev_tail hwr_tail hrd_tail hlen_tail

private theorem u256_trace_info {canRead : Addr → Nat → Bool}
    (cBase : Addr) (hBaseAlign : cBase.toNat % 4 = 0) (hWinCode : RAMWindow cBase 40)
    (hImgRead : ∀ p, Within cBase.toNat 40 p → canRead p 1 = true)
    (hCanReadWin : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (x : U256Lo.Args) (hAlignA : x.a % 8 = 0) (hFitA : Fits x.a 32) (hAlignB : x.b % 8 = 0) (hFitB : Fits x.b 32)
    (hCanA : ∀ off, off + 8 ≤ 32 → ∀ j < 8, canRead (addr (x.a + off) + BitVec.ofNat 64 j) 1 = true)
    (hCanB : ∀ off, off + 8 ≤ 32 → ∀ j < 8, canRead (addr (x.b + off) + BitVec.ofNat 64 j) 1 = true)
    (m0 : SailMachine) (s0 : CPU) (mf : SailMachine) (fc : CPU) (evs : List Event)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees canRead m0 s0)
    (hpc0 : s0.pc = cBase)
    (hcode0 : ∀ i < 40, s0.mem (cBase + BitVec.ofNat 64 i) = cLinkedByte i)
    (ha0 : s0.reg 10#5 = addr x.a) (ha1 : s0.reg 11#5 = addr x.b)
    (hra0 : (s0.reg 1#5).toNat % 2 = 0)
    (hWalk : Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf fc evs) :
    SailDWalk canRead 0 m0 s0 mf fc evs ∧
    ScalarBoard mf ∧
    fc.mem = s0.mem ∧
    (∀ ev ∈ evs, ev.sp = s0.reg 2#5 ∧ ev.target = none) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) = [] ∧
    ((evs.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses =
      limbsReadsFrom 3 s0.mem x ∧
    evs.length = 1 + limbsStepsFrom 3 s0.mem x := by
  have hpc0' : s0.pc = cBase + BitVec.ofNat 64 0 := by simpa using hpc0
  obtain ⟨m1, hs1, hb1, hv1⟩ := cstep_00 cBase m0 s0 hb0 hv0 hBaseAlign hWinCode hImgRead hpc0' hcode0
  let s1 := cpuStep s0 ci00
  have hpc1 : s1.pc = cBase + BitVec.ofNat 64 2 := by
    change (cpuPut (cpuAdvance s0 2) 14#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc0', bv64_add_add cBase 0 2 2 rfl]
  have ha0_1 : s1.reg 10#5 = addr x.a := by change (cpuPut (cpuAdvance s0 2) 14#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0]
  have ha1_1 : s1.reg 11#5 = addr x.b := by change (cpuPut (cpuAdvance s0 2) 14#5 _).reg 11#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha1]
  have ha4_1 : s1.reg 14#5 = BitVec.ofNat 64 (8 * 3) := by
    change (cpuPut (cpuAdvance s0 2) 14#5 ((24#6 : BitVec 6).signExtend 64)).reg 14#5 = _
    rw [cpuPut_reg_self _ (by decide)]; decide
  have hra1 : (s1.reg 1#5).toNat % 2 = 0 := by change ((cpuPut (cpuAdvance s0 2) 14#5 _).reg 1#5).toNat % 2 = 0; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]; exact hra0
  have hsp1 : s1.reg 2#5 = s0.reg 2#5 := by change (cpuPut (cpuAdvance s0 2) 14#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]
  obtain ⟨mf', fc', evs_tail, hW_tail, hD_tail, hbf, hfmem, hev_tail, hwr_tail, hrd_tail, hlen_tail⟩ :=
    u256_eval_iter cBase hBaseAlign hWinCode hImgRead hCanReadWin x hAlignA hFitA hAlignB hFitB hCanA hCanB s0.mem
      3 (by decide) m1 s1 hb1 hv1 hpc1 hcode0 rfl ha0_1 ha1_1 ha4_1 hra1
  have hW_full : Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk canRead m0 s0 mf' fc' (mkEvent s0 ci00 :: evs_tail) :=
    .step ci00 rfl hs1 hv1 hW_tail
  obtain ⟨rfl, rfl, rfl⟩ := Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk.unique hWalk hW_full
  refine ⟨.step (by decide) (by decide) hs1 rfl hv1 hD_tail, hbf, hfmem, ?_, ?_, ?_, ?_⟩
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | hev
    · exact ⟨rfl, rfl⟩
    · have h := hev_tail ev hev; exact ⟨h.1.trans hsp1, h.2⟩
  · simpa [List.flatMap_cons, mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt] using hwr_tail
  · simpa [List.flatMap_cons, mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt] using hrd_tail
  · simp [hlen_tail, Nat.add_comm]

end CalleeU256Lo

/-! ## Main Equivalence Proof -/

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

private theorem auipc_append_signExtend (hi : BitVec 20) :
    (hi ++ 0#12).signExtend 64 = hi.signExtend 64 <<< 12 := by
  have hmsb : (hi ++ 0#12 : BitVec 32).msb = hi.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    change (hi.append 0#12).getLsbD 31 = hi.getLsbD 19
    rw [getLsbD_bvAppend]; simp
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  change (BitVec.signExtend 64 (hi.append 0#12)).getLsbD k = (BitVec.signExtend 64 hi <<< 12).getLsbD k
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
      simp [hk, h12, h32, hge20, hk64, hmsb]

private theorem sailDWalk_final_agrees {canRead : Addr → Nat → Bool} {d : Nat}
    {m0 : SailMachine} {s0 : CPU} {mf : SailMachine} {f : CPU} {evs : List Event}
    (hw : SailDWalk canRead d m0 s0 mf f evs) : StateAgrees canRead mf f := by
  induction hw with
  | done _ _ _ hag => exact hag
  | ret _ _ _ _ _ ih => exact ih
  | call _ _ _ _ _ ih => exact ih
  | step _ _ _ _ _ _ ih => exact ih

set_option maxHeartbeats 2000000 in
private theorem eval_prolog_saves (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hText : e.textBytes = bytes0.size) (hEntry : e.entryOffset = 0)
    (hBoard : ScalarBoard e.sail) (hView : StateAgrees e.canRead e.sail e.cpu)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (c1Base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hWinCode : RAMWindow e.base 76) (hBaseAlign : e.base.toNat % 4 = 0)
    (hCode0 : ∀ i < 74, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hC1Win : RAMWindow c1Base 40)
    (hC1Props : ∀ p, Within c1Base.toNat 40 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hC1Mem : ∀ i < 40, e.cpu.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte i) :
    ∃ (m6 : SailMachine) (s6 : CPU) (evsSaves : List Event),
      (∀ mf sf evsTail, SailDWalk e.canRead 0 m6 s6 mf sf evsTail →
        SailDWalk e.canRead 0 e.sail e.cpu mf sf (evsSaves ++ evsTail)) ∧
      ScalarBoard m6 ∧ StateAgrees e.canRead m6 s6 ∧
      s6.pc = e.base + BitVec.ofNat 64 12 ∧
      s6.reg 10#5 = addr a.block ∧ s6.reg 12#5 = addr a.config ∧
      s6.reg 2#5 = e.cpu.reg 2#5 - 64#64 ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ p, ¬stack e p → s6.mem p = e.cpu.mem p) ∧
      (∀ i < 74, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
      read64Mem s6.mem (e.cpu.reg 2#5 - 16#64) = e.cpu.reg 1#5 ∧
      read64Mem s6.mem (e.cpu.reg 2#5 - 56#64) = addr a.parent ∧
      read64Mem s6.mem (e.cpu.reg 2#5 - 48#64) = addr a.config ∧
      read64Mem s6.mem (e.cpu.reg 2#5 - 40#64) = addr a.out ∧
      (∀ i < 40, s6.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte i) ∧
      evsSaves.length = 6 ∧
      ((evsSaves.flatMap Event.accesses).filter (fun da => da.write == false)) = [] ∧
      (((evsSaves.flatMap Event.accesses).filter (fun da => da.write == true)).flatMap
        DataAccess.addresses).filter (nonStackImageFilter e) = [] ∧
      evsSaves.filterMap (fun ev => ev.target.map e.calleeName) = [] ∧
      (∀ ev ∈ evsSaves, (e.cpu.reg 2 - ev.sp).toNat ≤ 64) := by
  have hBound64 : e.bound = 64 := hadm.stackBound
  have hsb : spec.stackBound Isa.riscv64 m a = 64 := rfl
  have hsp2eq : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hsp64 : 64 ≤ (e.cpu.reg 2#5).toNat := by
    have := hadm.stackRAM; rw [hsb, hsp2eq] at this; omega
  have hsp_lt : (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have := hadm.stackRAM.2; rwa [hsp2eq] at this
  have hstackIn : ∀ j < 64, stack e (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hBound64, hsp2eq]
    have htoNat : (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 64 + j := by
      have hsub : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
        rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hsp64)]; rfl
      rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [htoNat]; omega
  have hStackFilter : ∀ off n : Nat, off + n ≤ 64 →
      ((List.range n).map (fun j => (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j)).filter
        (nonStackImageFilter e) = [] := by
    intro off n hle; rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩
    have hst : stack e ((e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstackIn (off + j) (by omega)
    simp [nonStackImageFilter, hst]
  have hStackSlot (off : Nat) (hoff : off + 8 ≤ 64) (halign : off % 8 = 0) :
      RAMWindow (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off) 8 ∧
      (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    have hsub : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
      rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hsp64)]; rfl
    have htoNat : (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off).toNat = (e.cpu.reg 2#5).toNat - 64 + off := by
      rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hram := hadm.stackRAM; rw [hsb, hsp2eq] at hram
    have hwin : RAMWindow (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off) 8 := by
      unfold RAMWindow; rw [htoNat]; omega
    have hal : (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
      rw [htoNat]; have hsp16 := hadm.spAligned; rw [hsp2eq] at hsp16; omega
    exact ⟨hwin, hal⟩
  have hImgWithin : ∀ p, Within e.base.toNat 74 p → e.canRead p 1 = true := fun p hp =>
    hImgRead p (by unfold image; rw [hText, bytes0_size]; exact hp)
  let m0 := e.sail; let s0 := e.cpu
  have hb0 : ScalarBoard m0 := hBoard
  have hv0 : StateAgrees e.canRead m0 s0 := hView
  have hpc0 : s0.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hEntry, BitVec.add_zero]
  have ha0 : s0.reg 10#5 = addr a.block := by simpa [argsList] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : s0.reg 11#5 = addr a.parent := by simpa [argsList] using hadm.argRegs 1 (by simp [argsList])
  have ha2 : s0.reg 12#5 = addr a.config := by simpa [argsList] using hadm.argRegs 2 (by simp [argsList])
  have ha3 : s0.reg 13#5 = addr a.out := by simpa [argsList] using hadm.argRegs 3 (by simp [argsList])
  have hCode0' : ∀ i < 74, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := hCode0
  -- Step 0: i00 (c.addi16sp -64) at +0
  obtain ⟨m1, hs1, hb1, hv1⟩ := step_addi16sp m0 s0 e.base 0 (by decide) (by decide) 0x7139#16 60#6 (by decide)
    (dec_i00 m0 hb0) (by rw [hpc0, read16_linked s0 e.base hi1 lo1 hi2 lo2 0 (by decide) hCode0']; simp [linkedByte]; decide)
    (by decide) hb0 hv0 hWinCode hBaseAlign hImgWithin hpc0
  let s1 := cpuStep s0 i00
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by
    change (cpuPut (cpuAdvance s0 2) 2#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc0, bv64_add_add e.base 0 2 2 rfl]
  have hsp1 : s1.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s0 2) 2#5 (s0.reg 2#5 + (((60#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))).reg 2#5 = _
    rw [cpuPut_reg_self _ (by decide)]
    rw [show (((60#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64) = -64#64 by decide, BitVec.sub_eq_add_neg]
  have hra1 : s1.reg 1#5 = s0.reg 1#5 := by change (cpuPut (cpuAdvance s0 2) 2#5 _).reg 1#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]
  have ha0_1 : s1.reg 10#5 = addr a.block := by change (cpuPut (cpuAdvance s0 2) 2#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0]
  have ha1_1 : s1.reg 11#5 = addr a.parent := by change (cpuPut (cpuAdvance s0 2) 2#5 _).reg 11#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha1]
  have ha2_1 : s1.reg 12#5 = addr a.config := by change (cpuPut (cpuAdvance s0 2) 2#5 _).reg 12#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha2]
  have ha3_1 : s1.reg 13#5 = addr a.out := by change (cpuPut (cpuAdvance s0 2) 2#5 _).reg 13#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha3]
  have hpres1 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s1.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r _ hr2; change (cpuPut (cpuAdvance s0 2) 2#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 2#5 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at ‹r ∈ lp64dPreservedRegs›; omega
      rw [Nat.mod_eq_of_lt hrl] at this; exact hr2 (by omega)
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]
  -- Step 1: i01 (c.sdsp ra, 48(sp)) at +2
  obtain ⟨hwin48, hal48⟩ := hStackSlot 48 (by omega) (by decide)
  have h48se : (48#12 : BitVec 12).signExtend 64 = 48#64 := rfl
  obtain ⟨m2, hs2, hb2, hv2⟩ := step_sdsp_gen m1 s1 e.base 2 (by decide) (by decide) 0xf806#16 i01 1#5 48#12
    (dec_i01 m1 hb1) (by rw [hpc1, read16_linked s1 e.base hi1 lo1 hi2 lo2 2 (by decide) hCode0']; simp [linkedByte]; decide)
    (by decide) rfl (by simp [cpuStep, i01, h48se]) hb1 hv1 hWinCode hBaseAlign hImgWithin hpc1
    (by rw [hsp1, h48se]; exact hwin48) (by rw [hsp1, h48se]; exact hal48)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i01 := ⟨_, rfl⟩
  have hv2' : StateAgrees e.canRead m2 s2 := hs2_eq ▸ hv2
  have hpc2 : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_eq]; change (cpuAdvance s1 2).pc = _; rw [cpuAdvance_pc, hpc1, bv64_add_add e.base 2 2 4 rfl]
  have hmem1 : s1.mem = s0.mem := rfl
  have hmem2 : s2.mem = store64Mem s0.mem (s0.reg 2#5 - 16#64) (s0.reg 1#5) := by
    rw [hs2_eq]; change store64Mem s1.mem (s1.reg 2#5 + 48#64) (s1.reg 1#5) = _
    rw [hmem1, hsp1, hra1, bv64_sub64_add_off (s0.reg 2#5) 48 16 rfl]
  have hmem2_out : ∀ p, ¬stack e p → s2.mem p = s0.mem p := by
    intro p hp; rw [hmem2]; apply store64Mem_outside; intro j hj heq; apply hp
    rw [heq, bv64_sub_add_j (s0.reg 2#5) 48 16 j rfl]; exact hstackIn (48 + j) (by omega)
  have hcode2 : ∀ i < 74, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi; rw [hmem2_out _ (fun hst => (hadm.stackApart _ hst).1 (by unfold image; rw [hText, bytes0_size]; unfold Within; have hpl := hWinCode.2; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
    exact hCode0' i hi
  -- Step 2: i02 (c.sdsp a0, 0(sp)) at +4
  obtain ⟨hwin0, hal0⟩ := hStackSlot 0 (by omega) (by decide)
  have h0se : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  obtain ⟨m3, hs3, hb3, hv3⟩ := step_sdsp_gen m2 s2 e.base 4 (by decide) (by decide) 0xe02a#16 i02 10#5 0#12
    (dec_i02 m2 hb2) (by rw [hpc2, read16_linked s2 e.base hi1 lo1 hi2 lo2 4 (by decide) hcode2]; simp [linkedByte]; decide)
    (by decide) rfl (by simp [cpuStep, i02, h0se]) hb2 hv2' hWinCode hBaseAlign hImgWithin hpc2
    (by change RAMWindow (s2.reg 2#5 + 0#64) 8; have hsp2 : s2.reg 2#5 = s1.reg 2#5 := by rw [hs2_eq]; rfl
        rw [hsp2, hsp1, BitVec.add_zero]; simpa using hwin0)
    (by change (s2.reg 2#5 + 0#64).toNat % 8 = 0; have hsp2 : s2.reg 2#5 = s1.reg 2#5 := by rw [hs2_eq]; rfl
        rw [hsp2, hsp1, BitVec.add_zero]; simpa using hal0)
  let s3 := cpuStep s2 i02
  have hpc3 : s3.pc = e.base + BitVec.ofNat 64 6 := by
    change (cpuAdvance s2 2).pc = _; rw [cpuAdvance_pc, hpc2, bv64_add_add e.base 4 2 6 rfl]
  have hmem3 : s3.mem = store64Mem s2.mem (s0.reg 2#5 - 64#64) (addr a.block) := by
    change store64Mem s2.mem (s2.reg 2#5) (s2.reg 10#5) = _
    have hsp2 : s2.reg 2#5 = s1.reg 2#5 := by rw [hs2_eq]; rfl
    have ha0_2 : s2.reg 10#5 = s1.reg 10#5 := by rw [hs2_eq]; rfl
    rw [hsp2, ha0_2, hsp1, ha0_1]
  have hmem3_out : ∀ p, ¬stack e p → s3.mem p = s0.mem p := by
    intro p hp; rw [hmem3]; rw [store64Mem_outside]; exact hmem2_out p hp
    intro j hj heq; apply hp; rw [heq]; exact hstackIn j (by omega)
  have hcode3 : ∀ i < 74, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi; rw [hmem3_out _ (fun hst => (hadm.stackApart _ hst).1 (by unfold image; rw [hText, bytes0_size]; unfold Within; have hpl := hWinCode.2; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
    exact hCode0' i hi
  -- Step 3: i03 (c.sdsp a1, 8(sp)) at +6
  obtain ⟨hwin8, hal8⟩ := hStackSlot 8 (by omega) (by decide)
  have h8se : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  obtain ⟨m4, hs4, hb4, hv4⟩ := step_sdsp_gen m3 s3 e.base 6 (by decide) (by decide) 0xe42e#16 i03 11#5 8#12
    (dec_i03 m3 hb3) (by rw [hpc3, read16_linked s3 e.base hi1 lo1 hi2 lo2 6 (by decide) hcode3]; simp [linkedByte]; decide)
    (by decide) rfl (by simp [cpuStep, i03, h8se]) hb3 hv3 hWinCode hBaseAlign hImgWithin hpc3
    (by change RAMWindow (s3.reg 2#5 + 8#64) 8; have hsp3 : s3.reg 2#5 = s1.reg 2#5 := by dsimp only [s3]; rw [hs2_eq]; rfl
        rw [hsp3, hsp1]; exact hwin8)
    (by change (s3.reg 2#5 + 8#64).toNat % 8 = 0; have hsp3 : s3.reg 2#5 = s1.reg 2#5 := by dsimp only [s3]; rw [hs2_eq]; rfl
        rw [hsp3, hsp1]; exact hal8)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 i03 := ⟨_, rfl⟩
  have hv4' : StateAgrees e.canRead m4 s4 := hs4_eq ▸ hv4
  have hpc4 : s4.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs4_eq]; change (cpuAdvance s3 2).pc = _; rw [cpuAdvance_pc, hpc3, bv64_add_add e.base 6 2 8 rfl]
  have hmem4 : s4.mem = store64Mem s3.mem (s0.reg 2#5 - 56#64) (addr a.parent) := by
    rw [hs4_eq]; change store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 11#5) = _
    have hsp3 : s3.reg 2#5 = s1.reg 2#5 := by dsimp only [s3]; rw [hs2_eq]; rfl
    have ha1_3 : s3.reg 11#5 = s1.reg 11#5 := by dsimp only [s3]; rw [hs2_eq]; rfl
    rw [hsp3, ha1_3, hsp1, ha1_1, bv64_sub64_add_off (s0.reg 2#5) 8 56 rfl]
  have hmem4_out : ∀ p, ¬stack e p → s4.mem p = s0.mem p := by
    intro p hp; rw [hmem4]; rw [store64Mem_outside]; exact hmem3_out p hp
    intro j hj heq; apply hp; rw [heq, bv64_sub_add_j (s0.reg 2#5) 8 56 j rfl]; exact hstackIn (8 + j) (by omega)
  have hcode4 : ∀ i < 74, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi; rw [hmem4_out _ (fun hst => (hadm.stackApart _ hst).1 (by unfold image; rw [hText, bytes0_size]; unfold Within; have hpl := hWinCode.2; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
    exact hCode0' i hi
  -- Step 4: i04 (c.sdsp a2, 16(sp)) at +8
  obtain ⟨hwin16, hal16⟩ := hStackSlot 16 (by omega) (by decide)
  have h16se : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  obtain ⟨m5, hs5, hb5, hv5⟩ := step_sdsp_gen m4 s4 e.base 8 (by decide) (by decide) 0xe832#16 i04 12#5 16#12
    (dec_i04 m4 hb4) (by rw [hpc4, read16_linked s4 e.base hi1 lo1 hi2 lo2 8 (by decide) hcode4]; simp [linkedByte]; decide)
    (by decide) rfl (by simp [cpuStep, i04, h16se]) hb4 hv4' hWinCode hBaseAlign hImgWithin hpc4
    (by change RAMWindow (s4.reg 2#5 + 16#64) 8; have hsp4 : s4.reg 2#5 = s1.reg 2#5 := by rw [hs4_eq]; change s3.reg 2#5 = _; dsimp only [s3]; rw [hs2_eq]; rfl
        rw [hsp4, hsp1]; exact hwin16)
    (by change (s4.reg 2#5 + 16#64).toNat % 8 = 0; have hsp4 : s4.reg 2#5 = s1.reg 2#5 := by rw [hs4_eq]; change s3.reg 2#5 = _; dsimp only [s3]; rw [hs2_eq]; rfl
        rw [hsp4, hsp1]; exact hal16)
  let s5 := cpuStep s4 i04
  have hpc5 : s5.pc = e.base + BitVec.ofNat 64 10 := by
    change (cpuAdvance s4 2).pc = _; rw [cpuAdvance_pc, hpc4, bv64_add_add e.base 8 2 10 rfl]
  have hmem5 : s5.mem = store64Mem s4.mem (s0.reg 2#5 - 48#64) (addr a.config) := by
    change store64Mem s4.mem (s4.reg 2#5 + 16#64) (s4.reg 12#5) = _
    have hsp4 : s4.reg 2#5 = s1.reg 2#5 := by rw [hs4_eq]; change s3.reg 2#5 = _; dsimp only [s3]; rw [hs2_eq]; rfl
    have ha2_4 : s4.reg 12#5 = s1.reg 12#5 := by rw [hs4_eq]; change s3.reg 12#5 = _; dsimp only [s3]; rw [hs2_eq]; rfl
    rw [hsp4, ha2_4, hsp1, ha2_1, bv64_sub64_add_off (s0.reg 2#5) 16 48 rfl]
  have hmem5_out : ∀ p, ¬stack e p → s5.mem p = s0.mem p := by
    intro p hp; rw [hmem5]; rw [store64Mem_outside]; exact hmem4_out p hp
    intro j hj heq; apply hp; rw [heq, bv64_sub_add_j (s0.reg 2#5) 16 48 j rfl]; exact hstackIn (16 + j) (by omega)
  have hcode5 : ∀ i < 74, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi; rw [hmem5_out _ (fun hst => (hadm.stackApart _ hst).1 (by unfold image; rw [hText, bytes0_size]; unfold Within; have hpl := hWinCode.2; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
    exact hCode0' i hi
  -- Step 5: i05 (c.sdsp a3, 24(sp)) at +10
  obtain ⟨hwin24, hal24⟩ := hStackSlot 24 (by omega) (by decide)
  have h24se : (24#12 : BitVec 12).signExtend 64 = 24#64 := rfl
  obtain ⟨m6, hs6, hb6, hv6⟩ := step_sdsp_gen m5 s5 e.base 10 (by decide) (by decide) 0xec36#16 i05 13#5 24#12
    (dec_i05 m5 hb5) (by rw [hpc5, read16_linked s5 e.base hi1 lo1 hi2 lo2 10 (by decide) hcode5]; simp [linkedByte]; decide)
    (by decide) rfl (by simp [cpuStep, i05, h24se]) hb5 hv5 hWinCode hBaseAlign hImgWithin hpc5
    (by change RAMWindow (s5.reg 2#5 + 24#64) 8; have hsp5 : s5.reg 2#5 = s1.reg 2#5 := by dsimp only [s5]; rw [hs4_eq]; change s3.reg 2#5 = _; dsimp only [s3]; rw [hs2_eq]; rfl
        rw [hsp5, hsp1]; exact hwin24)
    (by change (s5.reg 2#5 + 24#64).toNat % 8 = 0; have hsp5 : s5.reg 2#5 = s1.reg 2#5 := by dsimp only [s5]; rw [hs4_eq]; change s3.reg 2#5 = _; dsimp only [s3]; rw [hs2_eq]; rfl
        rw [hsp5, hsp1]; exact hal24)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 i05 := ⟨_, rfl⟩
  have hv6' : StateAgrees e.canRead m6 s6 := hs6_eq ▸ hv6
  have hpc6 : s6.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs6_eq]; change (cpuAdvance s5 2).pc = _; rw [cpuAdvance_pc, hpc5, bv64_add_add e.base 10 2 12 rfl]
  have hmem6 : s6.mem = store64Mem s5.mem (s0.reg 2#5 - 40#64) (addr a.out) := by
    rw [hs6_eq]; change store64Mem s5.mem (s5.reg 2#5 + 24#64) (s5.reg 13#5) = _
    have hsp5 : s5.reg 2#5 = s1.reg 2#5 := by dsimp only [s5]; rw [hs4_eq]; change s3.reg 2#5 = _; dsimp only [s3]; rw [hs2_eq]; rfl
    have ha3_5 : s5.reg 13#5 = s1.reg 13#5 := by dsimp only [s5]; rw [hs4_eq]; change s3.reg 13#5 = _; dsimp only [s3]; rw [hs2_eq]; rfl
    rw [hsp5, ha3_5, hsp1, ha3_1, bv64_sub64_add_off (s0.reg 2#5) 24 40 rfl]
  have hmem6_out : ∀ p, ¬stack e p → s6.mem p = s0.mem p := by
    intro p hp; rw [hmem6]; rw [store64Mem_outside]; exact hmem5_out p hp
    intro j hj heq; apply hp; rw [heq, bv64_sub_add_j (s0.reg 2#5) 24 40 j rfl]; exact hstackIn (24 + j) (by omega)
  have hcode6 : ∀ i < 74, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi; rw [hmem6_out _ (fun hst => (hadm.stackApart _ hst).1 (by unfold image; rw [hText, bytes0_size]; unfold Within; have hpl := hWinCode.2; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
    exact hCode0' i hi
  have hdisj_slot : ∀ (k1 k2 : Nat), k1 ≠ k2 → k1 + 8 ≤ 64 → k2 + 8 ≤ 64 → k1 % 8 = 0 → k2 % 8 = 0 →
      ∀ j < 8, ∀ k < 8, (s0.reg 2#5 - 64#64 + BitVec.ofNat 64 k1) + BitVec.ofNat 64 j ≠
        (s0.reg 2#5 - 64#64 + BitVec.ofNat 64 k2) + BitVec.ofNat 64 k := by
    intro k1 k2 hne hk1 hk2 ha_1 ha_2 j hj k hk heq
    have h0 := congrArg BitVec.toNat (congrArg (fun x => x - (s0.reg 2#5 - 64#64)) heq)
    simp only [show ∀ (b x y : BitVec 64), (b + x) + y - b = x + y from fun b x y => by
      rw [BitVec.add_assoc, BitVec.add_comm b (x + y), BitVec.add_sub_cancel]] at h0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h0
    omega
  have hs6_read_ra : read64Mem s6.mem (s0.reg 2#5 - 16#64) = s0.reg 1#5 := by
    rw [hmem6, bv64_sub64_add_off (s0.reg 2#5) 48 16 rfl |>.symm,
      show s0.reg 2#5 - 40#64 = s0.reg 2#5 - 64#64 + 24#64 from (bv64_sub64_add_off _ 24 40 rfl).symm,
      store64Mem_read64Mem_disjoint _ _ _ _ (hdisj_slot 48 24 (by omega) (by omega) (by omega) (by decide) (by decide)),
      hmem5, show s0.reg 2#5 - 48#64 = s0.reg 2#5 - 64#64 + 16#64 from (bv64_sub64_add_off _ 16 48 rfl).symm,
      store64Mem_read64Mem_disjoint _ _ _ _ (hdisj_slot 48 16 (by omega) (by omega) (by omega) (by decide) (by decide)),
      hmem4, show s0.reg 2#5 - 56#64 = s0.reg 2#5 - 64#64 + 8#64 from (bv64_sub64_add_off _ 8 56 rfl).symm,
      store64Mem_read64Mem_disjoint _ _ _ _ (hdisj_slot 48 8 (by omega) (by omega) (by omega) (by decide) (by decide)),
      hmem3,
      show read64Mem (store64Mem s2.mem (s0.reg 2#5 - 64#64) (addr a.block)) (s0.reg 2#5 - 64#64 + 48#64) =
          read64Mem (store64Mem s2.mem (s0.reg 2#5 - 64#64 + 0#64) (addr a.block)) (s0.reg 2#5 - 64#64 + 48#64) by
        rw [BitVec.add_zero],
      store64Mem_read64Mem_disjoint _ _ _ _ (hdisj_slot 48 0 (by omega) (by omega) (by omega) (by decide) (by decide)),
      hmem2, bv64_sub64_add_off (s0.reg 2#5) 48 16 rfl, read64Mem_store64Mem]
  have hs6_read_parent : read64Mem s6.mem (s0.reg 2#5 - 56#64) = addr a.parent := by
    rw [hmem6, bv64_sub64_add_off (s0.reg 2#5) 8 56 rfl |>.symm,
      show s0.reg 2#5 - 40#64 = s0.reg 2#5 - 64#64 + 24#64 from (bv64_sub64_add_off _ 24 40 rfl).symm,
      store64Mem_read64Mem_disjoint _ _ _ _ (hdisj_slot 8 24 (by omega) (by omega) (by omega) (by decide) (by decide)),
      hmem5, show s0.reg 2#5 - 48#64 = s0.reg 2#5 - 64#64 + 16#64 from (bv64_sub64_add_off _ 16 48 rfl).symm,
      store64Mem_read64Mem_disjoint _ _ _ _ (hdisj_slot 8 16 (by omega) (by omega) (by omega) (by decide) (by decide)),
      hmem4, bv64_sub64_add_off (s0.reg 2#5) 8 56 rfl, read64Mem_store64Mem]
  have hs6_read_config : read64Mem s6.mem (s0.reg 2#5 - 48#64) = addr a.config := by
    rw [hmem6, bv64_sub64_add_off (s0.reg 2#5) 16 48 rfl |>.symm,
      show s0.reg 2#5 - 40#64 = s0.reg 2#5 - 64#64 + 24#64 from (bv64_sub64_add_off _ 24 40 rfl).symm,
      store64Mem_read64Mem_disjoint _ _ _ _ (hdisj_slot 16 24 (by omega) (by omega) (by omega) (by decide) (by decide)),
      hmem5, bv64_sub64_add_off (s0.reg 2#5) 16 48 rfl, read64Mem_store64Mem]
  have hs6_read_out : read64Mem s6.mem (s0.reg 2#5 - 40#64) = addr a.out := by
    rw [hmem6, read64Mem_store64Mem]
  have hs6_c1Code : ∀ i < 40, s6.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte i := by
    intro i hi
    have hwin : Within c1Base.toNat 40 (c1Base + BitVec.ofNat 64 i) := by
      unfold Within; have hpl := hC1Win.2
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmem6_out _ (hC1Props _ hwin).2.1]; exact hC1Mem i hi
  have hregs2 : s2.regs = s1.regs := by rw [hs2_eq]; rfl
  have hregs3 : s3.regs = s2.regs := rfl
  have hregs4 : s4.regs = s3.regs := by rw [hs4_eq]; rfl
  have hregs5 : s5.regs = s4.regs := rfl
  have hregs6 : s6.regs = s5.regs := by rw [hs6_eq]; rfl
  have hs6_reg : ∀ r, s6.reg r = s1.reg r := fun r => by
    simp only [CPU.reg, hregs6, hregs5, hregs4, hregs3, hregs2]
  have ha0_6 : s6.reg 10#5 = addr a.block := by rw [hs6_reg]; exact ha0_1
  have ha2_6 : s6.reg 12#5 = addr a.config := by rw [hs6_reg]; exact ha2_1
  have hsp6 : s6.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs6_reg]; exact hsp1
  have hpres6 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; rw [hs6_reg]; exact hpres1 r hr hr2
  let evsSaves : List Event :=
    [mkEvent s0 i00, mkEvent s1 i01, mkEvent s2 i02, mkEvent s3 i03, mkEvent s4 i04, mkEvent s5 i05]
  have ha_0 : mkEvent s0 i00 = ⟨s0.pc, e.cpu.reg 2#5, [], none⟩ := rfl
  have ha_1 : mkEvent s1 i01 = ⟨s1.pc, e.cpu.reg 2#5 - 64#64, [⟨true, e.cpu.reg 2#5 - 16#64, 8⟩], none⟩ := by
    simp [mkEvent, dataAccessesAt, hsp1, bv64_sub64_add_off (e.cpu.reg 2#5) 48 16 rfl]
  have ha_2 : mkEvent s2 i02 = ⟨s2.pc, e.cpu.reg 2#5 - 64#64, [⟨true, e.cpu.reg 2#5 - 64#64, 8⟩], none⟩ := by
    have hsp2 : s2.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs2_eq]; exact hsp1
    simp [mkEvent, dataAccessesAt, hsp2]
  have ha_3 : mkEvent s3 i03 = ⟨s3.pc, e.cpu.reg 2#5 - 64#64, [⟨true, e.cpu.reg 2#5 - 56#64, 8⟩], none⟩ := by
    have hsp3 : s3.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by dsimp only [s3]; rw [hs2_eq]; exact hsp1
    simp [mkEvent, dataAccessesAt, hsp3, bv64_sub64_add_off (e.cpu.reg 2#5) 8 56 rfl]
  have ha_4 : mkEvent s4 i04 = ⟨s4.pc, e.cpu.reg 2#5 - 64#64, [⟨true, e.cpu.reg 2#5 - 48#64, 8⟩], none⟩ := by
    have hsp4 : s4.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs4_eq]; change s2.reg 2#5 = _; rw [hs2_eq]; exact hsp1
    simp [mkEvent, dataAccessesAt, hsp4, bv64_sub64_add_off (e.cpu.reg 2#5) 16 48 rfl]
  have ha_5 : mkEvent s5 i05 = ⟨s5.pc, e.cpu.reg 2#5 - 64#64, [⟨true, e.cpu.reg 2#5 - 40#64, 8⟩], none⟩ := by
    have hsp5 : s5.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by dsimp only [s5]; rw [hs4_eq]; change s3.reg 2#5 = _; dsimp only [s3]; rw [hs2_eq]; exact hsp1
    simp [mkEvent, dataAccessesAt, hsp5, bv64_sub64_add_off (e.cpu.reg 2#5) 24 40 rfl]
  refine ⟨m6, s6, evsSaves, ?_, hb6, hv6', hpc6, ha0_6, ha2_6, hsp6, hpres6,
    hmem6_out, hcode6, hs6_read_ra, hs6_read_parent, hs6_read_config, hs6_read_out, hs6_c1Code, rfl, ?_, ?_, ?_, ?_⟩
  · intro mf sf evsTail htail
    exact .step (by decide) (by decide) hs1 rfl hv1
      (.step (by decide) (by decide) hs2 hs2_eq hv2'
        (.step (by decide) (by decide) hs3 rfl hv3
          (.step (by decide) (by decide) hs4 hs4_eq hv4'
            (.step (by decide) (by decide) hs5 rfl hv5
              (.step (by decide) (by decide) hs6 hs6_eq hv6' htail)))))
  · simp [evsSaves, ha_0, ha_1, ha_2, ha_3, ha_4, ha_5]
  · have hf_stk : ∀ off, off + 8 ≤ 64 →
        (DataAccess.addresses ⟨true, e.cpu.reg 2#5 - BitVec.ofNat 64 (64 - off), 8⟩).filter
          (nonStackImageFilter e) = [] := by
      intro off hoff; rw [← bv64_sub64_add_off (e.cpu.reg 2#5) off (64 - off) (by omega)]; exact hStackFilter off 8 hoff
    have hf16 := hf_stk 48 (by omega)
    have hf64 := hf_stk 0 (by omega)
    have hf56 := hf_stk 8 (by omega)
    have hf48 := hf_stk 16 (by omega)
    have hf40 := hf_stk 24 (by omega)
    change (DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 16#64, 8⟩).filter (nonStackImageFilter e) = [] at hf16
    change (DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 64#64, 8⟩).filter (nonStackImageFilter e) = [] at hf64
    change (DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 56#64, 8⟩).filter (nonStackImageFilter e) = [] at hf56
    change (DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 48#64, 8⟩).filter (nonStackImageFilter e) = [] at hf48
    change (DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 40#64, 8⟩).filter (nonStackImageFilter e) = [] at hf40
    simp only [evsSaves, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      ha_0, ha_1, ha_2, ha_3, ha_4, ha_5, List.filter_cons, List.filter_nil,
      beq_self_eq_true, ↓reduceIte, List.flatMap_append, List.filter_append]
    rw [hf16, hf64, hf56, hf48, hf40]; rfl
  · simp [evsSaves, ha_0, ha_1, ha_2, ha_3, ha_4, ha_5]
  · intro ev hev; rw [hsp2eq]; simp only [evsSaves, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ha_0]; simp
    · rw [ha_1, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_2, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_3, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_4, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_5, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _

set_option maxHeartbeats 1000000 in
private theorem eval_prolog (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hText : e.textBytes = bytes0.size) (hEntry : e.entryOffset = 0)
    (hBoard : ScalarBoard e.sail) (hView : StateAgrees e.canRead e.sail e.cpu)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (c1Base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hC1Name : e.calleeName c1Base = "lantern_u256_lo")
    (hReach1 : (e.base + 20#64 + (hi1.signExtend 64 <<< 12)) + lo1.signExtend 64 = c1Base)
    (hWinCode : RAMWindow e.base 76) (hBaseAlign : e.base.toNat % 4 = 0)
    (hCode0 : ∀ i < 74, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hC1Win : RAMWindow c1Base 40) (hC1Align : c1Base.toNat % 4 = 0)
    (hC1Props : ∀ p, Within c1Base.toNat 40 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hC1Mem : ∀ i < 40, e.cpu.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte i) :
    ∃ (m10 : SailMachine) (s10 : CPU) (evsPre : List Event),
      (∀ mf sf evsTail, SailDWalk e.canRead 1 m10 s10 mf sf evsTail →
        SailDWalk e.canRead 0 e.sail e.cpu mf sf (evsPre ++ evsTail)) ∧
      ScalarBoard m10 ∧ StateAgrees e.canRead m10 s10 ∧
      s10.pc = c1Base ∧ s10.reg 1#5 = e.base + 28#64 ∧ (s10.reg 1#5).toNat % 2 = 0 ∧
      s10.reg 10#5 = addr (a.block + powBlockTotalDifficultyOffset) ∧
      s10.reg 11#5 = addr (a.config + terminalTotalDifficultyOffset) ∧
      s10.reg 2#5 = e.cpu.reg 2#5 - 64#64 ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ p, ¬stack e p → s10.mem p = e.cpu.mem p) ∧
      (∀ i < 74, s10.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
      read64Mem s10.mem (e.cpu.reg 2#5 - 16#64) = e.cpu.reg 1#5 ∧
      read64Mem s10.mem (e.cpu.reg 2#5 - 56#64) = addr a.parent ∧
      read64Mem s10.mem (e.cpu.reg 2#5 - 48#64) = addr a.config ∧
      read64Mem s10.mem (e.cpu.reg 2#5 - 40#64) = addr a.out ∧
      (∀ i < 40, s10.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte i) ∧
      evsPre.length = 10 ∧
      ((evsPre.flatMap Event.accesses).filter (fun da => da.write == false)) = [] ∧
      (((evsPre.flatMap Event.accesses).filter (fun da => da.write == true)).flatMap
        DataAccess.addresses).filter (nonStackImageFilter e) = [] ∧
      evsPre.filterMap (fun ev => ev.target.map e.calleeName) = ["lantern_u256_lo"] ∧
      (∀ ev ∈ evsPre, (e.cpu.reg 2 - ev.sp).toNat ≤ 64) := by
  have hsb : spec.stackBound Isa.riscv64 m a = 64 := rfl
  have hsp2eq : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hsp64 : 64 ≤ (e.cpu.reg 2#5).toNat := by
    have := hadm.stackRAM; rw [hsb, hsp2eq] at this; omega
  have hImgWithin : ∀ p, Within e.base.toNat 74 p → e.canRead p 1 = true := fun p hp =>
    hImgRead p (by unfold image; rw [hText, bytes0_size]; exact hp)
  obtain ⟨m6, s6, evsSaves, hSavesD, hb6, hv6', hpc6, ha0_6, ha2_6, hsp6, hpres6,
    hmem6_out, hcode6, hs6_read_ra, hs6_read_parent, hs6_read_config, hs6_read_out, hs6_c1Code,
    hSav_len, hSav_rd, hSav_wr, hSav_calls, hSav_sp⟩ :=
    eval_prolog_saves e m a hadm hText hEntry hBoard hView hImgRead c1Base hi1 lo1 hi2 lo2
      hWinCode hBaseAlign hCode0 hC1Win hC1Props hC1Mem
  -- Step 6: i06 (addi a0, a0, 64) at +12
  obtain ⟨m7, hs7, hb7, hv7⟩ := step_itype_base m6 s6 e.base 12 (by decide) (by decide)
    0x04050513#32 64#12 10#5 10#5 .ADDI (Or.inl rfl)
    (by rw [hpc6, read32_linked s6 e.base hi1 lo1 hi2 lo2 12 (by decide) hcode6]; simp [linkedByte]; decide)
    (by rw [hpc6, read16_linked s6 e.base hi1 lo1 hi2 lo2 12 (by decide) hcode6]; simp [linkedByte]; decide)
    (dec_i06 m6 hb6) hb6 hv6' hWinCode hBaseAlign hImgWithin hpc6
  let s7 := cpuStep s6 i06
  have hpc7 : s7.pc = e.base + BitVec.ofNat 64 16 := by
    change (cpuPut (cpuAdvance s6 4) 10#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc6, bv64_add_add e.base 12 4 16 rfl]
  have ha0_7 : s7.reg 10#5 = addr (a.block + powBlockTotalDifficultyOffset) := by
    change (cpuPut (cpuAdvance s6 4) 10#5 (s6.reg 10#5 + (64#12 : BitVec 12).signExtend 64)).reg 10#5 = _
    rw [cpuPut_reg_self _ (by decide), ha0_6, show (64#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 64 from rfl]
    exact addr_add_nat a.block 64 (by have := hent.2.1; unfold Fits powBlockBytes at this; omega)
  have ha2_7 : s7.reg 12#5 = addr a.config := by
    change (cpuPut (cpuAdvance s6 4) 10#5 _).reg 12#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha2_6]
  have hsp7 : s7.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s6 4) 10#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp6]
  have hpres7 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut (cpuAdvance s6 4) 10#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 10#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hpres6 r hr hr2
  -- Step 7: i07 (addi a1, a2, 952) at +16
  obtain ⟨m8, hs8, hb8, hv8⟩ := step_itype_base m7 s7 e.base 16 (by decide) (by decide)
    0x3b860593#32 952#12 12#5 11#5 .ADDI (Or.inl rfl)
    (by rw [hpc7, read32_linked s7 e.base hi1 lo1 hi2 lo2 16 (by decide) hcode6]; simp [linkedByte]; decide)
    (by rw [hpc7, read16_linked s7 e.base hi1 lo1 hi2 lo2 16 (by decide) hcode6]; simp [linkedByte]; decide)
    (dec_i07 m7 hb7) hb7 hv7 hWinCode hBaseAlign hImgWithin hpc7
  let s8 := cpuStep s7 i07
  have hpc8 : s8.pc = e.base + BitVec.ofNat 64 20 := by
    change (cpuPut (cpuAdvance s7 4) 11#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc7, bv64_add_add e.base 16 4 20 rfl]
  have ha0_8 : s8.reg 10#5 = addr (a.block + powBlockTotalDifficultyOffset) := by
    change (cpuPut (cpuAdvance s7 4) 11#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_7]
  have ha1_8 : s8.reg 11#5 = addr (a.config + terminalTotalDifficultyOffset) := by
    change (cpuPut (cpuAdvance s7 4) 11#5 (s7.reg 12#5 + (952#12 : BitVec 12).signExtend 64)).reg 11#5 = _
    rw [cpuPut_reg_self _ (by decide), ha2_7, show (952#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 952 from rfl]
    exact addr_add_nat a.config 952 (by have := hent.2.2.2.2.2.1; unfold Fits configSize at this; omega)
  have hsp8 : s8.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by change (cpuPut (cpuAdvance s7 4) 11#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp7]
  have hpres8 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut (cpuAdvance s7 4) 11#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 11#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hpres7 r hr hr2
  -- Step 8: i08 (auipc ra, hi1) at +20
  have hw8_32 : readValue s8.mem s8.pc 4 = auipcWord hi1 := by
    rw [hpc8, read32_linked s8 e.base hi1 lo1 hi2 lo2 20 (by decide) hcode6]
    simp only [linkedByte, show 20 ≤ 20 ∧ 20 < 24 by omega, show 20 ≤ 21 ∧ 21 < 24 by omega,
      show 20 ≤ 22 ∧ 22 < 24 by omega, show 20 ≤ 23 ∧ 23 < 24 by omega]
    exact word32_bytes_roundtrip (auipcWord hi1)
  have hnrvc8 : isRVC (readValue s8.mem s8.pc 2) = false := by
    rw [hpc8, read16_linked s8 e.base hi1 lo1 hi2 lo2 20 (by decide) hcode6]
    simp only [linkedByte, show 20 ≤ 20 ∧ 20 < 24 by omega, show 20 ≤ 21 ∧ 21 < 24 by omega]
    exact isRVC_of_low3 _ _ (auipc_low_mod4 hi1)
  obtain ⟨m9, hs9, hb9, hv9⟩ := step_auipc m8 s8 e.base 20 (by decide) (by decide) hi1 hw8_32 hnrvc8
    hb8 hv8 hWinCode hBaseAlign hImgWithin hpc8
  let s9 := cpuStep s8 (i08 hi1)
  have hpc9 : s9.pc = e.base + BitVec.ofNat 64 24 := by
    change (cpuPut (cpuAdvance s8 4) 1#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc8, bv64_add_add e.base 20 4 24 rfl]
  have hra9 : s9.reg 1#5 = e.base + 20#64 + (hi1.signExtend 64 <<< 12) := by
    change (cpuPut (cpuAdvance s8 4) 1#5 (s8.pc + (hi1 ++ 0#12).signExtend 64)).reg 1#5 = _
    rw [cpuPut_reg_self _ (by decide), hpc8, auipc_append_signExtend]
  have ha0_9 : s9.reg 10#5 = addr (a.block + powBlockTotalDifficultyOffset) := by
    change (cpuPut (cpuAdvance s8 4) 1#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_8]
  have ha1_9 : s9.reg 11#5 = addr (a.config + terminalTotalDifficultyOffset) := by
    change (cpuPut (cpuAdvance s8 4) 1#5 _).reg 11#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha1_8]
  have hsp9 : s9.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s8 4) 1#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp8]
  have hpres9 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut (cpuAdvance s8 4) 1#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 1#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hpres8 r hr hr2
  -- Step 9: i09 (jalr ra, lo1(ra)) at +24 -> calls c1Base
  have htarget9 : s9.reg 1#5 + lo1.signExtend 64 = c1Base := by rw [hra9, hReach1]
  have htarget9_even : (s9.reg 1#5 + lo1.signExtend 64).toNat % 2 = 0 := by rw [htarget9]; omega
  have hw9_32 : readValue s9.mem s9.pc 4 = jalrWord lo1 := by
    rw [hpc9, read32_linked s9 e.base hi1 lo1 hi2 lo2 24 (by decide) hcode6]
    simp only [linkedByte, show ¬(20 ≤ 24 ∧ 24 < 24) by omega, show ¬(20 ≤ 25 ∧ 25 < 24) by omega,
      show ¬(20 ≤ 26 ∧ 26 < 24) by omega, show ¬(20 ≤ 27 ∧ 27 < 24) by omega,
      show 24 ≤ 24 ∧ 24 < 28 by omega, show 24 ≤ 25 ∧ 25 < 28 by omega,
      show 24 ≤ 26 ∧ 26 < 28 by omega, show 24 ≤ 27 ∧ 27 < 28 by omega, ↓reduceIte]
    exact word32_bytes_roundtrip (jalrWord lo1)
  have hnrvc9 : isRVC (readValue s9.mem s9.pc 2) = false := by
    rw [hpc9, read16_linked s9 e.base hi1 lo1 hi2 lo2 24 (by decide) hcode6]
    simp only [linkedByte, show ¬(20 ≤ 24 ∧ 24 < 24) by omega, show ¬(20 ≤ 25 ∧ 25 < 24) by omega,
      show 24 ≤ 24 ∧ 24 < 28 by omega, show 24 ≤ 25 ∧ 25 < 28 by omega, ↓reduceIte]
    exact isRVC_of_low3 _ _ (jalr_low_mod4 lo1)
  obtain ⟨m10, hs10, hb10, hv10⟩ := step_jalr m9 s9 e.base 24 (by decide) (by decide) lo1 hw9_32 hnrvc9
    hb9 hv9 hWinCode hBaseAlign hImgWithin hpc9 htarget9_even
  let s10 := cpuStep s9 (i09 lo1)
  have hpc10 : s10.pc = c1Base := by
    change Sail.BitVec.update (s9.reg 1#5 + lo1.signExtend 64) 0 0#1 = _
    rw [sail_update_even _ htarget9_even, htarget9]
  have hra10 : s10.reg 1#5 = e.base + 28#64 := by
    change (cpuPut s9 1#5 (cpuAdvance s9 4).pc).reg 1#5 = _
    rw [cpuPut_reg_self _ (by decide), cpuAdvance_pc, hpc9, bv64_add_add e.base 24 4 28 rfl]
  have hra10_even : (s10.reg 1#5).toNat % 2 = 0 := by
    rw [hra10]; exact mod2_base_add e.base 28 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have ha0_10 : s10.reg 10#5 = addr (a.block + powBlockTotalDifficultyOffset) := by
    change (cpuPut s9 1#5 (cpuAdvance s9 4).pc).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), ha0_9]
  have ha1_10 : s10.reg 11#5 = addr (a.config + terminalTotalDifficultyOffset) := by
    change (cpuPut s9 1#5 (cpuAdvance s9 4).pc).reg 11#5 = _; rw [cpuPut_reg_other _ (by decide), ha1_9]
  have hsp10 : s10.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut s9 1#5 (cpuAdvance s9 4).pc).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), hsp9]
  have hpres10 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut s9 1#5 (cpuAdvance s9 4).pc).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 1#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne]; exact hpres9 r hr hr2
  let evsCall : List Event :=
    [mkEvent s6 i06, mkEvent s7 i07, mkEvent s8 (i08 hi1), mkEvent s9 (i09 lo1)]
  have ha_6 : mkEvent s6 i06 = ⟨s6.pc, e.cpu.reg 2#5 - 64#64, [], none⟩ := by
    simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, hsp6]
  have ha_7 : mkEvent s7 i07 = ⟨s7.pc, e.cpu.reg 2#5 - 64#64, [], none⟩ := by
    simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, hsp7]
  have ha_8 : mkEvent s8 (i08 hi1) = ⟨s8.pc, e.cpu.reg 2#5 - 64#64, [], none⟩ := by
    simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, hsp8]
  have ha_9 : mkEvent s9 (i09 lo1) = ⟨s9.pc, e.cpu.reg 2#5 - 64#64, [], some c1Base⟩ := by
    simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, hsp9, htarget9]
  refine ⟨m10, s10, evsSaves ++ evsCall, ?_, hb10, hv10, hpc10, hra10, hra10_even, ha0_10, ha1_10, hsp10, hpres10,
    hmem6_out, hcode6, hs6_read_ra, hs6_read_parent, hs6_read_config, hs6_read_out, hs6_c1Code, ?_, ?_, ?_, ?_, ?_⟩
  · intro mf sf evsTail htail
    rw [List.append_assoc]
    exact hSavesD mf sf (evsCall ++ evsTail)
      (.step (by decide) (by decide) hs7 rfl hv7
        (.step rfl rfl hs8 rfl hv8
          (.step rfl rfl hs9 rfl hv9
            (.call rfl hs10 rfl hv10 htail))))
  · simp [List.length_append, hSav_len, evsCall]
  · simp only [List.flatMap_append, List.filter_append, hSav_rd]
    simp [evsCall, ha_6, ha_7, ha_8, ha_9]
  · simp only [List.flatMap_append, List.filter_append, hSav_wr]
    simp [evsCall, ha_6, ha_7, ha_8, ha_9]
  · simp only [List.filterMap_append, hSav_calls]
    simp [evsCall, ha_6, ha_7, ha_8, ha_9, hC1Name]
  · intro ev hev; simp only [List.mem_append] at hev
    rcases hev with hev | hev
    · exact hSav_sp ev hev
    · rw [hsp2eq]; simp only [evsCall, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl
      · rw [ha_6, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
      · rw [ha_7, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
      · rw [ha_8, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
      · rw [ha_9, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _

set_option maxHeartbeats 1000000 in
private theorem eval_mid (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hText : e.textBytes = bytes0.size)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (c1Base : Addr) (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hC1Name : e.calleeName c1Base = "lantern_u256_lo")
    (hReach2 : (e.base + 46#64 + (hi2.signExtend 64 <<< 12)) + lo2.signExtend 64 = c1Base)
    (hWinCode : RAMWindow e.base 76) (hBaseAlign : e.base.toNat % 4 = 0)
    (hC1Win : RAMWindow c1Base 40) (hC1Align : c1Base.toNat % 4 = 0)
    (hC1Props : ∀ p, Within c1Base.toNat 40 p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)
    (hC1Mem : ∀ i < 40, e.cpu.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte i)
    (hCode0 : ∀ i < 74, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (mf1 : SailMachine) (fc1 : CPU) (hfc1_board : ScalarBoard mf1) (hfc1_ag : StateAgrees e.canRead mf1 fc1)
    (hfc1_pc : fc1.pc = e.base + 28#64)
    (hfc1_sp : fc1.reg 2#5 = e.cpu.reg 2#5 - 64#64)
    (hfc1_a0_val : fc1.reg 10#5 = if U256Lo.u256Lo m (blockU256Args a) then 1#64 else 0#64)
    (hfc1_pres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fc1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hfc1_mem_out : ∀ p, ¬stack e p → fc1.mem p = e.cpu.mem p)
    (hcode_fc1 : ∀ i < 74, fc1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hfc1_read_ra : read64Mem fc1.mem (e.cpu.reg 2#5 - 16#64) = e.cpu.reg 1#5)
    (hfc1_read_parent : read64Mem fc1.mem (e.cpu.reg 2#5 - 56#64) = addr a.parent)
    (hfc1_read_config : read64Mem fc1.mem (e.cpu.reg 2#5 - 48#64) = addr a.config)
    (hfc1_read_out : read64Mem fc1.mem (e.cpu.reg 2#5 - 40#64) = addr a.out) :
    ∃ (m18 : SailMachine) (s18 : CPU) (evsMid : List Event),
      (∀ mf sf evsTail, SailDWalk e.canRead 1 m18 s18 mf sf evsTail →
        SailDWalk e.canRead 0 mf1 fc1 mf sf (evsMid ++ evsTail)) ∧
      ScalarBoard m18 ∧ StateAgrees e.canRead m18 s18 ∧
      s18.pc = c1Base ∧ s18.reg 1#5 = e.base + 54#64 ∧ (s18.reg 1#5).toNat % 2 = 0 ∧
      s18.reg 10#5 = addr (a.parent + powBlockTotalDifficultyOffset) ∧
      s18.reg 11#5 = addr (a.config + terminalTotalDifficultyOffset) ∧
      s18.reg 2#5 = e.cpu.reg 2#5 - 64#64 ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s18.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ p, ¬stack e p → s18.mem p = e.cpu.mem p) ∧
      (∀ i < 74, s18.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i) ∧
      read64Mem s18.mem (e.cpu.reg 2#5 - 16#64) = e.cpu.reg 1#5 ∧
      read64Mem s18.mem (e.cpu.reg 2#5 - 32#64) = (if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64) ∧
      read64Mem s18.mem (e.cpu.reg 2#5 - 40#64) = addr a.out ∧
      (∀ i < 40, s18.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte i) ∧
      evsMid.length = 8 ∧
      (((evsMid.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap
        DataAccess.addresses).filter (nonStackImageFilter e) = [] ∧
      (((evsMid.flatMap Event.accesses).filter (fun da => da.write == true)).flatMap
        DataAccess.addresses).filter (nonStackImageFilter e) = [] ∧
      evsMid.filterMap (fun ev => ev.target.map e.calleeName) = ["lantern_u256_lo"] ∧
      (∀ ev ∈ evsMid, (e.cpu.reg 2 - ev.sp).toNat ≤ 64) := by
  have hBound64 : e.bound = 64 := hadm.stackBound
  have hsb : spec.stackBound Isa.riscv64 m a = 64 := rfl
  have hsp2eq : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hsp64 : 64 ≤ (e.cpu.reg 2#5).toNat := by
    have := hadm.stackRAM; rw [hsb, hsp2eq] at this; omega
  have hsp_lt : (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have := hadm.stackRAM.2; rwa [hsp2eq] at this
  have hstackIn : ∀ j < 64, stack e (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hBound64, hsp2eq]
    have htoNat : (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 64 + j := by
      have hsub : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
        rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hsp64)]; rfl
      rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [htoNat]; omega
  have hStackFilter : ∀ off n : Nat, off + n ≤ 64 →
      ((List.range n).map (fun j => (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j)).filter
        (nonStackImageFilter e) = [] := by
    intro off n hle; rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩
    have hst : stack e ((e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstackIn (off + j) (by omega)
    simp [nonStackImageFilter, hst]
  have hStackSlot (off : Nat) (hoff : off + 8 ≤ 64) (halign : off % 8 = 0) :
      RAMWindow (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off) 8 ∧
      (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
      (∀ j < 8, e.canRead (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) 1 = true) := by
    have hsub : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
      rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hsp64)]; rfl
    have htoNat : (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off).toNat = (e.cpu.reg 2#5).toNat - 64 + off := by
      rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hram := hadm.stackRAM; rw [hsb, hsp2eq] at hram
    have hwin : RAMWindow (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off) 8 := by
      unfold RAMWindow; rw [htoNat]; omega
    have hal : (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
      rw [htoNat]; have hsp16 := hadm.spAligned; rw [hsp2eq] at hsp16; omega
    refine ⟨hwin, hal, fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hadm.stackPerm _ (hstackIn (off + j) (by omega))).1
  have hImgWithin : ∀ p, Within e.base.toNat 74 p → e.canRead p 1 = true := fun p hp =>
    hImgRead p (by unfold image; rw [hText, bytes0_size]; exact hp)
  have hdisj_slot : ∀ (k1 k2 : Nat), k1 ≠ k2 → k1 + 8 ≤ 64 → k2 + 8 ≤ 64 → k1 % 8 = 0 → k2 % 8 = 0 →
      ∀ j < 8, ∀ k < 8, (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k1) + BitVec.ofNat 64 j ≠
        (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 k2) + BitVec.ofNat 64 k := by
    intro k1 k2 hne hk1 hk2 ha_1 ha_2 j hj k hk heq
    have h0 := congrArg BitVec.toNat (congrArg (fun x => x - (e.cpu.reg 2#5 - 64#64)) heq)
    simp only [show ∀ (b x y : BitVec 64), (b + x) + y - b = x + y from fun b x y => by
      rw [BitVec.add_assoc, BitVec.add_comm b (x + y), BitVec.add_sub_cancel]] at h0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h0
    omega
  -- Step 10: i10 (xori a0, a0, 1) at +28
  obtain ⟨m11, hs11, hb11, hv11⟩ := step_itype_base mf1 fc1 e.base 28 (by decide) (by decide)
    0x00154513#32 1#12 10#5 10#5 .XORI (Or.inr rfl)
    (by rw [hfc1_pc, read32_linked fc1 e.base hi1 lo1 hi2 lo2 28 (by decide) hcode_fc1]; simp [linkedByte]; decide)
    (by rw [hfc1_pc, read16_linked fc1 e.base hi1 lo1 hi2 lo2 28 (by decide) hcode_fc1]; simp [linkedByte]; decide)
    (dec_i10 mf1 hfc1_board) hfc1_board hfc1_ag hWinCode hBaseAlign hImgWithin hfc1_pc
  let s11 := cpuStep fc1 i10
  have hpc11 : s11.pc = e.base + BitVec.ofNat 64 32 := by
    change (cpuPut (cpuAdvance fc1 4) 10#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hfc1_pc, bv64_add_add e.base 28 4 32 rfl]
  have ha0_11 : s11.reg 10#5 = if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64 := by
    change (cpuPut (cpuAdvance fc1 4) 10#5 (fc1.reg 10#5 ^^^ (1#12 : BitVec 12).signExtend 64)).reg 10#5 = _
    rw [cpuPut_reg_self _ (by decide), hfc1_a0_val]
    cases U256Lo.u256Lo m (blockU256Args a) <;> decide
  have hsp11 : s11.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance fc1 4) 10#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hfc1_sp]
  have hpres11 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut (cpuAdvance fc1 4) 10#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 10#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hfc1_pres r hr hr2
  -- Step 11: i11 (c.sdsp a0, 32(sp)) at +32
  obtain ⟨hwin32, hal32, _⟩ := hStackSlot 32 (by omega) (by decide)
  have h32se : (32#12 : BitVec 12).signExtend 64 = 32#64 := rfl
  obtain ⟨m12, hs12, hb12, hv12⟩ := step_sdsp_gen m11 s11 e.base 32 (by decide) (by decide) 0xf02a#16 i11 10#5 32#12
    (dec_i11 m11 hb11) (by rw [hpc11, read16_linked s11 e.base hi1 lo1 hi2 lo2 32 (by decide) hcode_fc1]; simp [linkedByte]; decide)
    (by decide) rfl (by simp [cpuStep, i11, h32se]) hb11 hv11 hWinCode hBaseAlign hImgWithin hpc11
    (by rw [hsp11, h32se]; exact hwin32) (by rw [hsp11, h32se]; exact hal32)
  obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = cpuStep s11 i11 := ⟨_, rfl⟩
  have hv12' : StateAgrees e.canRead m12 s12 := hs12_eq ▸ hv12
  have hpc12 : s12.pc = e.base + BitVec.ofNat 64 34 := by
    rw [hs12_eq]; change (cpuAdvance s11 2).pc = _; rw [cpuAdvance_pc, hpc11, bv64_add_add e.base 32 2 34 rfl]
  have hmem12 : s12.mem = store64Mem fc1.mem (e.cpu.reg 2#5 - 32#64)
      (if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64) := by
    rw [hs12_eq]; change store64Mem s11.mem (s11.reg 2#5 + 32#64) (s11.reg 10#5) = _
    change store64Mem fc1.mem _ _ = _
    rw [hsp11, ha0_11, bv64_sub64_add_off (e.cpu.reg 2#5) 32 32 rfl]
  have hmem12_out : ∀ p, ¬stack e p → s12.mem p = e.cpu.mem p := by
    intro p hp; rw [hmem12, store64Mem_outside]; exact hfc1_mem_out p hp
    intro j hj heq; apply hp; rw [heq, bv64_sub_add_j (e.cpu.reg 2#5) 32 32 j rfl]; exact hstackIn (32 + j) (by omega)
  have hcode12 : ∀ i < 74, s12.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi; rw [hmem12_out _ (fun hst => (hadm.stackApart _ hst).1 (by unfold image; rw [hText, bytes0_size]; unfold Within; have hpl := hWinCode.2; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
    exact hCode0 i hi
  have hs12_read_b1 : read64Mem s12.mem (e.cpu.reg 2#5 - 32#64) =
      if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64 := by
    rw [hmem12, read64Mem_store64Mem]
  have hs12_read_ra : read64Mem s12.mem (e.cpu.reg 2#5 - 16#64) = e.cpu.reg 1#5 := by
    rw [hmem12, show e.cpu.reg 2#5 - 16#64 = e.cpu.reg 2#5 - 64#64 + 48#64 from (bv64_sub64_add_off _ 48 16 rfl).symm,
      show e.cpu.reg 2#5 - 32#64 = e.cpu.reg 2#5 - 64#64 + 32#64 from (bv64_sub64_add_off _ 32 32 rfl).symm,
      store64Mem_read64Mem_disjoint _ _ _ _ (hdisj_slot 48 32 (by omega) (by omega) (by omega) (by decide) (by decide)),
      bv64_sub64_add_off (e.cpu.reg 2#5) 48 16 rfl, hfc1_read_ra]
  have hs12_read_parent : read64Mem s12.mem (e.cpu.reg 2#5 - 56#64) = addr a.parent := by
    rw [hmem12, show e.cpu.reg 2#5 - 56#64 = e.cpu.reg 2#5 - 64#64 + 8#64 from (bv64_sub64_add_off _ 8 56 rfl).symm,
      show e.cpu.reg 2#5 - 32#64 = e.cpu.reg 2#5 - 64#64 + 32#64 from (bv64_sub64_add_off _ 32 32 rfl).symm,
      store64Mem_read64Mem_disjoint _ _ _ _ (hdisj_slot 8 32 (by omega) (by omega) (by omega) (by decide) (by decide)),
      bv64_sub64_add_off (e.cpu.reg 2#5) 8 56 rfl, hfc1_read_parent]
  have hs12_read_config : read64Mem s12.mem (e.cpu.reg 2#5 - 48#64) = addr a.config := by
    rw [hmem12, show e.cpu.reg 2#5 - 48#64 = e.cpu.reg 2#5 - 64#64 + 16#64 from (bv64_sub64_add_off _ 16 48 rfl).symm,
      show e.cpu.reg 2#5 - 32#64 = e.cpu.reg 2#5 - 64#64 + 32#64 from (bv64_sub64_add_off _ 32 32 rfl).symm,
      store64Mem_read64Mem_disjoint _ _ _ _ (hdisj_slot 16 32 (by omega) (by omega) (by omega) (by decide) (by decide)),
      bv64_sub64_add_off (e.cpu.reg 2#5) 16 48 rfl, hfc1_read_config]
  have hs12_read_out : read64Mem s12.mem (e.cpu.reg 2#5 - 40#64) = addr a.out := by
    rw [hmem12, show e.cpu.reg 2#5 - 40#64 = e.cpu.reg 2#5 - 64#64 + 24#64 from (bv64_sub64_add_off _ 24 40 rfl).symm,
      show e.cpu.reg 2#5 - 32#64 = e.cpu.reg 2#5 - 64#64 + 32#64 from (bv64_sub64_add_off _ 32 32 rfl).symm,
      store64Mem_read64Mem_disjoint _ _ _ _ (hdisj_slot 24 32 (by omega) (by omega) (by omega) (by decide) (by decide)),
      bv64_sub64_add_off (e.cpu.reg 2#5) 24 40 rfl, hfc1_read_out]
  have hs12_c1Code : ∀ i < 40, s12.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte i := by
    intro i hi
    have hwin : Within c1Base.toNat 40 (c1Base + BitVec.ofNat 64 i) := by
      unfold Within; have hpl := hC1Win.2
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmem12_out _ (hC1Props _ hwin).2.1]; exact hC1Mem i hi
  have hs12_regs : s12.regs = s11.regs := by rw [hs12_eq]; rfl
  have hsp12 : s12.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change s12.regs 2#5 = _; rw [hs12_regs]; exact hsp11
  have hpres12 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s12.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2
    change (if BitVec.ofNat 5 r = 0 then 0 else s12.regs (BitVec.ofNat 5 r)) = _
    rw [hs12_regs]; exact hpres11 r hr hr2
  -- Step 12: i12 (c.ldsp a0, 8(sp)) at +34 -> reads [sp - 56]
  have h8se : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  obtain ⟨hwin8, hal8, hcr8⟩ := hStackSlot 8 (by omega) (by decide)
  obtain ⟨m13, hs13, hb13, hv13⟩ := step_ldsp_gen m12 s12 e.base 34 (by decide) (by decide) 0x6522#16 i12 10#5 8#12
    (dec_i12 m12 hb12) (by rw [hpc12, read16_linked s12 e.base hi1 lo1 hi2 lo2 34 (by decide) hcode12]; simp [linkedByte]; decide)
    (by decide) rfl (by simp [cpuStep, i12, h8se]) hb12 hv12' hWinCode hBaseAlign hImgWithin hpc12
    (by rw [hsp12, h8se]; exact hwin8) (by rw [hsp12, h8se]; exact hal8)
    (by rw [hsp12, h8se]; exact canReadSpan_of 8 hcr8)
  let s13 := cpuStep s12 i12
  have hpc13 : s13.pc = e.base + BitVec.ofNat 64 36 := by
    change (cpuPut (cpuAdvance s12 2) 10#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc12, bv64_add_add e.base 34 2 36 rfl]
  have ha0_13 : s13.reg 10#5 = addr a.parent := by
    change (cpuPut (cpuAdvance s12 2) 10#5 (read64Mem s12.mem (s12.reg 2#5 + (8#12 : BitVec 12).signExtend 64))).reg 10#5 = _
    rw [cpuPut_reg_self _ (by decide), hsp12, h8se, bv64_sub64_add_off (e.cpu.reg 2#5) 8 56 rfl, hs12_read_parent]
  have hsp13 : s13.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s12 2) 10#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp12]
  have hpres13 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut (cpuAdvance s12 2) 10#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 10#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hpres12 r hr hr2
  -- Step 13: i13 (addi a0, a0, 64) at +36
  obtain ⟨m14, hs14, hb14, hv14⟩ := step_itype_base m13 s13 e.base 36 (by decide) (by decide)
    0x04050513#32 64#12 10#5 10#5 .ADDI (Or.inl rfl)
    (by rw [hpc13, read32_linked s13 e.base hi1 lo1 hi2 lo2 36 (by decide) hcode12]; simp [linkedByte]; decide)
    (by rw [hpc13, read16_linked s13 e.base hi1 lo1 hi2 lo2 36 (by decide) hcode12]; simp [linkedByte]; decide)
    (dec_i06 m13 hb13) hb13 hv13 hWinCode hBaseAlign hImgWithin hpc13
  let s14 := cpuStep s13 i13
  have hpc14 : s14.pc = e.base + BitVec.ofNat 64 40 := by
    change (cpuPut (cpuAdvance s13 4) 10#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc13, bv64_add_add e.base 36 4 40 rfl]
  have ha0_14 : s14.reg 10#5 = addr (a.parent + powBlockTotalDifficultyOffset) := by
    change (cpuPut (cpuAdvance s13 4) 10#5 (s13.reg 10#5 + (64#12 : BitVec 12).signExtend 64)).reg 10#5 = _
    rw [cpuPut_reg_self _ (by decide), ha0_13, show (64#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 64 from rfl]
    exact addr_add_nat a.parent 64 (by have := hent.2.2.2.1; unfold Fits powBlockBytes at this; omega)
  have hsp14 : s14.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s13 4) 10#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp13]
  have hpres14 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s14.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut (cpuAdvance s13 4) 10#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 10#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hpres13 r hr hr2
  -- Step 14: i14 (c.ldsp a1, 16(sp)) at +40 -> reads [sp - 48]
  have h16se : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  obtain ⟨hwin16, hal16, hcr16⟩ := hStackSlot 16 (by omega) (by decide)
  obtain ⟨m15, hs15, hb15, hv15⟩ := step_ldsp_gen m14 s14 e.base 40 (by decide) (by decide) 0x65c2#16 i14 11#5 16#12
    (dec_i14 m14 hb14) (by rw [hpc14, read16_linked s14 e.base hi1 lo1 hi2 lo2 40 (by decide) hcode12]; simp [linkedByte]; decide)
    (by decide) rfl (by simp [cpuStep, i14, h16se]) hb14 hv14 hWinCode hBaseAlign hImgWithin hpc14
    (by rw [hsp14, h16se]; exact hwin16) (by rw [hsp14, h16se]; exact hal16)
    (by rw [hsp14, h16se]; exact canReadSpan_of 8 hcr16)
  let s15 := cpuStep s14 i14
  have hpc15 : s15.pc = e.base + BitVec.ofNat 64 42 := by
    change (cpuPut (cpuAdvance s14 2) 11#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc14, bv64_add_add e.base 40 2 42 rfl]
  have ha0_15 : s15.reg 10#5 = addr (a.parent + powBlockTotalDifficultyOffset) := by
    change (cpuPut (cpuAdvance s14 2) 11#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_14]
  have ha1_15 : s15.reg 11#5 = addr a.config := by
    change (cpuPut (cpuAdvance s14 2) 11#5 (read64Mem s14.mem (s14.reg 2#5 + (16#12 : BitVec 12).signExtend 64))).reg 11#5 = _
    rw [cpuPut_reg_self _ (by decide), hsp14, h16se, bv64_sub64_add_off (e.cpu.reg 2#5) 16 48 rfl, show s14.mem = s12.mem from rfl, hs12_read_config]
  have hsp15 : s15.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s14 2) 11#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp14]
  have hpres15 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s15.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut (cpuAdvance s14 2) 11#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 11#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hpres14 r hr hr2
  -- Step 15: i15 (addi a1, a1, 952) at +42
  obtain ⟨m16, hs16, hb16, hv16⟩ := step_itype_base m15 s15 e.base 42 (by decide) (by decide)
    0x3b858593#32 952#12 11#5 11#5 .ADDI (Or.inl rfl)
    (by rw [hpc15, read32_linked s15 e.base hi1 lo1 hi2 lo2 42 (by decide) hcode12]; simp [linkedByte]; decide)
    (by rw [hpc15, read16_linked s15 e.base hi1 lo1 hi2 lo2 42 (by decide) hcode12]; simp [linkedByte]; decide)
    (dec_i15 m15 hb15) hb15 hv15 hWinCode hBaseAlign hImgWithin hpc15
  obtain ⟨s16, hs16_eq⟩ : ∃ s16, s16 = cpuStep s15 i15 := ⟨_, rfl⟩
  have hv16' : StateAgrees e.canRead m16 s16 := hs16_eq ▸ hv16
  have hmem16 : s16.mem = s12.mem := by rw [hs16_eq]; rfl
  have hcode16 : ∀ i < 74, s16.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by rw [hmem16]; exact hcode12
  have hpc16 : s16.pc = e.base + BitVec.ofNat 64 46 := by
    rw [hs16_eq]; change (cpuPut (cpuAdvance s15 4) 11#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc15, bv64_add_add e.base 42 4 46 rfl]
  have ha0_16 : s16.reg 10#5 = addr (a.parent + powBlockTotalDifficultyOffset) := by
    rw [hs16_eq]; change (cpuPut (cpuAdvance s15 4) 11#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_15]
  have ha1_16 : s16.reg 11#5 = addr (a.config + terminalTotalDifficultyOffset) := by
    rw [hs16_eq]; change (cpuPut (cpuAdvance s15 4) 11#5 (s15.reg 11#5 + (952#12 : BitVec 12).signExtend 64)).reg 11#5 = _
    rw [cpuPut_reg_self _ (by decide), ha1_15, show (952#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 952 from rfl]
    exact addr_add_nat a.config 952 (by have := hent.2.2.2.2.2.1; unfold Fits configSize at this; omega)
  have hsp16 : s16.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hs16_eq]; change (cpuPut (cpuAdvance s15 4) 11#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp15]
  have hpres16 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s16.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; rw [hs16_eq]; change (cpuPut (cpuAdvance s15 4) 11#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 11#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hpres15 r hr hr2
  -- Step 16: i16 (auipc ra, hi2) at +46
  have hw16_32 : readValue s16.mem s16.pc 4 = auipcWord hi2 := by
    rw [hpc16, read32_linked s16 e.base hi1 lo1 hi2 lo2 46 (by decide) hcode16]
    simp only [linkedByte, show ¬(20 ≤ 46 ∧ 46 < 24) by omega, show ¬(20 ≤ 47 ∧ 47 < 24) by omega,
      show ¬(20 ≤ 48 ∧ 48 < 24) by omega, show ¬(20 ≤ 49 ∧ 49 < 24) by omega,
      show ¬(24 ≤ 46 ∧ 46 < 28) by omega, show ¬(24 ≤ 47 ∧ 47 < 28) by omega,
      show ¬(24 ≤ 48 ∧ 48 < 28) by omega, show ¬(24 ≤ 49 ∧ 49 < 28) by omega,
      show 46 ≤ 46 ∧ 46 < 50 by omega, show 46 ≤ 47 ∧ 47 < 50 by omega,
      show 46 ≤ 48 ∧ 48 < 50 by omega, show 46 ≤ 49 ∧ 49 < 50 by omega, ↓reduceIte]
    exact word32_bytes_roundtrip (auipcWord hi2)
  have hnrvc16 : isRVC (readValue s16.mem s16.pc 2) = false := by
    rw [hpc16, read16_linked s16 e.base hi1 lo1 hi2 lo2 46 (by decide) hcode16]
    simp only [linkedByte, show ¬(20 ≤ 46 ∧ 46 < 24) by omega, show ¬(20 ≤ 47 ∧ 47 < 24) by omega,
      show ¬(24 ≤ 46 ∧ 46 < 28) by omega, show ¬(24 ≤ 47 ∧ 47 < 28) by omega,
      show 46 ≤ 46 ∧ 46 < 50 by omega, show 46 ≤ 47 ∧ 47 < 50 by omega, ↓reduceIte]
    exact isRVC_of_low3 _ _ (auipc_low_mod4 hi2)
  obtain ⟨m17, hs17, hb17, hv17⟩ := step_auipc m16 s16 e.base 46 (by decide) (by decide) hi2 hw16_32 hnrvc16
    hb16 hv16' hWinCode hBaseAlign hImgWithin hpc16
  let s17 := cpuStep s16 (i16 hi2)
  have hpc17 : s17.pc = e.base + BitVec.ofNat 64 50 := by
    change (cpuPut (cpuAdvance s16 4) 1#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc16, bv64_add_add e.base 46 4 50 rfl]
  have hra17 : s17.reg 1#5 = e.base + 46#64 + (hi2.signExtend 64 <<< 12) := by
    change (cpuPut (cpuAdvance s16 4) 1#5 (s16.pc + (hi2 ++ 0#12).signExtend 64)).reg 1#5 = _
    rw [cpuPut_reg_self _ (by decide), hpc16, auipc_append_signExtend]
  have ha0_17 : s17.reg 10#5 = addr (a.parent + powBlockTotalDifficultyOffset) := by
    change (cpuPut (cpuAdvance s16 4) 1#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_16]
  have ha1_17 : s17.reg 11#5 = addr (a.config + terminalTotalDifficultyOffset) := by
    change (cpuPut (cpuAdvance s16 4) 1#5 _).reg 11#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha1_16]
  have hsp17 : s17.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s16 4) 1#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp16]
  have hpres17 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s17.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut (cpuAdvance s16 4) 1#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 1#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hpres16 r hr hr2
  -- Step 17: i17 (jalr ra, lo2(ra)) at +50 -> calls c1Base
  have htarget17 : s17.reg 1#5 + lo2.signExtend 64 = c1Base := by rw [hra17, hReach2]
  have htarget17_even : (s17.reg 1#5 + lo2.signExtend 64).toNat % 2 = 0 := by rw [htarget17]; omega
  have hw17_32 : readValue s17.mem s17.pc 4 = jalrWord lo2 := by
    rw [hpc17, read32_linked s17 e.base hi1 lo1 hi2 lo2 50 (by decide) hcode16]
    simp only [linkedByte, show ¬(20 ≤ 50 ∧ 50 < 24) by omega, show ¬(20 ≤ 51 ∧ 51 < 24) by omega,
      show ¬(20 ≤ 52 ∧ 52 < 24) by omega, show ¬(20 ≤ 53 ∧ 53 < 24) by omega,
      show ¬(24 ≤ 50 ∧ 50 < 28) by omega, show ¬(24 ≤ 51 ∧ 51 < 28) by omega,
      show ¬(24 ≤ 52 ∧ 52 < 28) by omega, show ¬(24 ≤ 53 ∧ 53 < 28) by omega,
      show ¬(46 ≤ 50 ∧ 50 < 50) by omega, show ¬(46 ≤ 51 ∧ 51 < 50) by omega,
      show ¬(46 ≤ 52 ∧ 52 < 50) by omega, show ¬(46 ≤ 53 ∧ 53 < 50) by omega,
      show 50 ≤ 50 ∧ 50 < 54 by omega, show 50 ≤ 51 ∧ 51 < 54 by omega,
      show 50 ≤ 52 ∧ 52 < 54 by omega, show 50 ≤ 53 ∧ 53 < 54 by omega, ↓reduceIte]
    exact word32_bytes_roundtrip (jalrWord lo2)
  have hnrvc17 : isRVC (readValue s17.mem s17.pc 2) = false := by
    rw [hpc17, read16_linked s17 e.base hi1 lo1 hi2 lo2 50 (by decide) hcode16]
    simp only [linkedByte, show ¬(20 ≤ 50 ∧ 50 < 24) by omega, show ¬(20 ≤ 51 ∧ 51 < 24) by omega,
      show ¬(24 ≤ 50 ∧ 50 < 28) by omega, show ¬(24 ≤ 51 ∧ 51 < 28) by omega,
      show ¬(46 ≤ 50 ∧ 50 < 50) by omega, show ¬(46 ≤ 51 ∧ 51 < 50) by omega,
      show 50 ≤ 50 ∧ 50 < 54 by omega, show 50 ≤ 51 ∧ 51 < 54 by omega, ↓reduceIte]
    exact isRVC_of_low3 _ _ (jalr_low_mod4 lo2)
  obtain ⟨m18, hs18, hb18, hv18⟩ := step_jalr m17 s17 e.base 50 (by decide) (by decide) lo2 hw17_32 hnrvc17
    hb17 hv17 hWinCode hBaseAlign hImgWithin hpc17 htarget17_even
  let s18 := cpuStep s17 (i17 lo2)
  have hpc18 : s18.pc = c1Base := by
    change Sail.BitVec.update (s17.reg 1#5 + lo2.signExtend 64) 0 0#1 = _
    rw [sail_update_even _ htarget17_even, htarget17]
  have hra18 : s18.reg 1#5 = e.base + 54#64 := by
    change (cpuPut s17 1#5 (cpuAdvance s17 4).pc).reg 1#5 = _
    rw [cpuPut_reg_self _ (by decide), cpuAdvance_pc, hpc17, bv64_add_add e.base 50 4 54 rfl]
  have hra18_even : (s18.reg 1#5).toNat % 2 = 0 := by
    rw [hra18]; exact mod2_base_add e.base 54 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have ha0_18 : s18.reg 10#5 = addr (a.parent + powBlockTotalDifficultyOffset) := by
    change (cpuPut s17 1#5 (cpuAdvance s17 4).pc).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), ha0_17]
  have ha1_18 : s18.reg 11#5 = addr (a.config + terminalTotalDifficultyOffset) := by
    change (cpuPut s17 1#5 (cpuAdvance s17 4).pc).reg 11#5 = _; rw [cpuPut_reg_other _ (by decide), ha1_17]
  have hsp18 : s18.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut s17 1#5 (cpuAdvance s17 4).pc).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), hsp17]
  have hpres18 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s18.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut s17 1#5 (cpuAdvance s17 4).pc).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 1#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne]; exact hpres17 r hr hr2
  have hmem18_s12 : s18.mem = s12.mem := hmem16
  let evsMid : List Event :=
    [mkEvent fc1 i10, mkEvent s11 i11, mkEvent s12 i12, mkEvent s13 i13,
     mkEvent s14 i14, mkEvent s15 i15, mkEvent s16 (i16 hi2), mkEvent s17 (i17 lo2)]
  have ha_10 : mkEvent fc1 i10 = ⟨fc1.pc, e.cpu.reg 2#5 - 64#64, [], none⟩ := by
    simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, hfc1_sp]
  have ha_11 : mkEvent s11 i11 = ⟨s11.pc, e.cpu.reg 2#5 - 64#64, [⟨true, e.cpu.reg 2#5 - 32#64, 8⟩], none⟩ := by
    simp [mkEvent, dataAccessesAt, hsp11, bv64_sub64_add_off (e.cpu.reg 2#5) 32 32 rfl]
  have ha_12 : mkEvent s12 i12 = ⟨s12.pc, e.cpu.reg 2#5 - 64#64, [⟨false, e.cpu.reg 2#5 - 56#64, 8⟩], none⟩ := by
    simp [mkEvent, dataAccessesAt, hsp12, bv64_sub64_add_off (e.cpu.reg 2#5) 8 56 rfl]
  have ha_13 : mkEvent s13 i13 = ⟨s13.pc, e.cpu.reg 2#5 - 64#64, [], none⟩ := by
    simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, hsp13]
  have ha_14 : mkEvent s14 i14 = ⟨s14.pc, e.cpu.reg 2#5 - 64#64, [⟨false, e.cpu.reg 2#5 - 48#64, 8⟩], none⟩ := by
    simp [mkEvent, dataAccessesAt, hsp14, bv64_sub64_add_off (e.cpu.reg 2#5) 16 48 rfl]
  have ha_15 : mkEvent s15 i15 = ⟨s15.pc, e.cpu.reg 2#5 - 64#64, [], none⟩ := by
    simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, hsp15]
  have ha_16 : mkEvent s16 (i16 hi2) = ⟨s16.pc, e.cpu.reg 2#5 - 64#64, [], none⟩ := by
    simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, hsp16]
  have ha_17 : mkEvent s17 (i17 lo2) = ⟨s17.pc, e.cpu.reg 2#5 - 64#64, [], some c1Base⟩ := by
    simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, hsp17, htarget17]
  refine ⟨m18, s18, evsMid, ?_, hb18, hv18, hpc18, hra18, hra18_even, ha0_18, ha1_18, hsp18, hpres18,
    (by rw [hmem18_s12]; exact hmem12_out), (by rw [hmem18_s12]; exact hcode12),
    (by rw [hmem18_s12]; exact hs12_read_ra), (by rw [hmem18_s12]; exact hs12_read_b1),
    (by rw [hmem18_s12]; exact hs12_read_out), (by rw [hmem18_s12]; exact hs12_c1Code), rfl, ?_, ?_, ?_, ?_⟩
  · intro mf sf evsTail htail
    exact .step (by decide) (by decide) hs11 rfl hv11
      (.step (by decide) (by decide) hs12 hs12_eq hv12'
        (.step (by decide) (by decide) hs13 rfl hv13
          (.step (by decide) (by decide) hs14 rfl hv14
            (.step (by decide) (by decide) hs15 rfl hv15
              (.step (by decide) (by decide) hs16 hs16_eq hv16'
                (.step rfl rfl hs17 rfl hv17
                  (.call rfl hs18 rfl hv18 htail)))))))
  · have hf_stk : ∀ off, off + 8 ≤ 64 →
        (DataAccess.addresses ⟨false, e.cpu.reg 2#5 - BitVec.ofNat 64 (64 - off), 8⟩).filter
          (nonStackImageFilter e) = [] := by
      intro off hoff; rw [← bv64_sub64_add_off (e.cpu.reg 2#5) off (64 - off) (by omega)]; exact hStackFilter off 8 hoff
    have hf56 := hf_stk 8 (by omega)
    have hf48 := hf_stk 16 (by omega)
    change (DataAccess.addresses ⟨false, e.cpu.reg 2#5 - 56#64, 8⟩).filter (nonStackImageFilter e) = [] at hf56
    change (DataAccess.addresses ⟨false, e.cpu.reg 2#5 - 48#64, 8⟩).filter (nonStackImageFilter e) = [] at hf48
    simp only [evsMid, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      ha_10, ha_11, ha_12, ha_13, ha_14, ha_15, ha_16, ha_17, List.filter_cons, List.filter_nil,
      Bool.true_beq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.flatMap_append, List.filter_append]
    rw [hf56, hf48]; rfl
  · have hf_stk : ∀ off, off + 8 ≤ 64 →
        (DataAccess.addresses ⟨true, e.cpu.reg 2#5 - BitVec.ofNat 64 (64 - off), 8⟩).filter
          (nonStackImageFilter e) = [] := by
      intro off hoff; rw [← bv64_sub64_add_off (e.cpu.reg 2#5) off (64 - off) (by omega)]; exact hStackFilter off 8 hoff
    have hf32 := hf_stk 32 (by omega)
    simp only [show 64 - 32 = 32 by decide] at hf32
    simp only [evsMid, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      ha_10, ha_11, ha_12, ha_13, ha_14, ha_15, ha_16, ha_17, List.filter_cons, List.filter_nil,
      Bool.false_beq, beq_self_eq_true, ↓reduceIte, List.filter_append]
    exact hf32
  · simp [evsMid, ha_10, ha_11, ha_12, ha_13, ha_14, ha_15, ha_16, ha_17, hC1Name]
  · intro ev hev; rw [hsp2eq]; simp only [evsMid, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ha_10, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_11, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_12, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_13, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_14, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_15, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_16, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_17, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _

set_option maxHeartbeats 1000000 in
private theorem eval_epilog (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hText : e.textBytes = bytes0.size)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hCanWin : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hi1 : BitVec 20) (lo1 : BitVec 12) (hi2 : BitVec 20) (lo2 : BitVec 12)
    (hWinCode : RAMWindow e.base 76) (hBaseAlign : e.base.toNat % 4 = 0)
    (hPad74 : e.canRead (e.base + 74#64) 1 = true)
    (hPad75 : e.canRead (e.base + 75#64) 1 = true)
    (hCode0 : ∀ i < 74, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (mf2 : SailMachine) (fc2 : CPU) (hfc2_board : ScalarBoard mf2) (hfc2_ag : StateAgrees e.canRead mf2 fc2)
    (hfc2_pc : fc2.pc = e.base + 54#64)
    (hfc2_sp : fc2.reg 2#5 = e.cpu.reg 2#5 - 64#64)
    (hfc2_a0_val : fc2.reg 10#5 = if U256Lo.u256Lo m (parentU256Args a) then 1#64 else 0#64)
    (hfc2_pres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fc2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hfc2_mem_out : ∀ p, ¬stack e p → fc2.mem p = e.cpu.mem p)
    (hcode_fc2 : ∀ i < 74, fc2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i)
    (hfc2_read_ra : read64Mem fc2.mem (e.cpu.reg 2#5 - 16#64) = e.cpu.reg 1#5)
    (hfc2_read_b1 : read64Mem fc2.mem (e.cpu.reg 2#5 - 32#64) =
      if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64)
    (hfc2_read_out : read64Mem fc2.mem (e.cpu.reg 2#5 - 40#64) = addr a.out) :
    ∃ (mf : SailMachine) (fCpu : CPU) (evsEnd : List Event),
      SailDWalk e.canRead 0 mf2 fc2 mf fCpu evsEnd ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      (fCpu.reg 10#5).toNat = Status.OK ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      HoldsU64 fCpu.mem a.out (if expectedValid m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → fCpu.mem p = m p) ∧
      evsEnd.length = 8 ∧
      (((evsEnd.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap
        DataAccess.addresses).filter (nonStackImageFilter e) = [] ∧
      (((evsEnd.flatMap Event.accesses).filter (fun da => da.write == true)).flatMap
        DataAccess.addresses).filter (nonStackImageFilter e) =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter (nonStackImageFilter e) ∧
      evsEnd.filterMap (fun ev => ev.target.map e.calleeName) = [] ∧
      (∀ ev ∈ evsEnd, (e.cpu.reg 2 - ev.sp).toNat ≤ 64) := by
  have hBound64 : e.bound = 64 := hadm.stackBound
  have hsb : spec.stackBound Isa.riscv64 m a = 64 := rfl
  have hsp2eq : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hsp64 : 64 ≤ (e.cpu.reg 2#5).toNat := by
    have := hadm.stackRAM; rw [hsb, hsp2eq] at this; omega
  have hsp_lt : (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have := hadm.stackRAM.2; rwa [hsp2eq] at this
  have hstackIn : ∀ j < 64, stack e (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hBound64, hsp2eq]
    have htoNat : (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 64 + j := by
      have hsub : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
        rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hsp64)]; rfl
      rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [htoNat]; omega
  have hStackFilter : ∀ off n : Nat, off + n ≤ 64 →
      ((List.range n).map (fun j => (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j)).filter
        (nonStackImageFilter e) = [] := by
    intro off n hle; rw [List.filter_eq_nil_iff]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩
    have hst : stack e ((e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstackIn (off + j) (by omega)
    simp [nonStackImageFilter, hst]
  have hStackSlot (off : Nat) (hoff : off + 8 ≤ 64) (halign : off % 8 = 0) :
      RAMWindow (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off) 8 ∧
      (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
      (∀ j < 8, e.canRead (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) 1 = true) := by
    have hsub : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
      rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hsp64)]; rfl
    have htoNat : (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off).toNat = (e.cpu.reg 2#5).toNat - 64 + off := by
      rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hram := hadm.stackRAM; rw [hsb, hsp2eq] at hram
    have hwin : RAMWindow (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off) 8 := by
      unfold RAMWindow; rw [htoNat]; omega
    have hal : (e.cpu.reg 2#5 - 64#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
      rw [htoNat]; have hsp16 := hadm.spAligned; rw [hsp2eq] at hsp16; omega
    refine ⟨hwin, hal, fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hadm.stackPerm _ (hstackIn (off + j) (by omega))).1
  have hImgWithin : ∀ p, Within e.base.toNat 74 p → e.canRead p 1 = true := fun p hp =>
    hImgRead p (by unfold image; rw [hText, bytes0_size]; exact hp)
  -- Step 18: i18 (c.ldsp t0, 32(sp)) at +54 -> reads [sp - 32]
  have h32se : (32#12 : BitVec 12).signExtend 64 = 32#64 := rfl
  obtain ⟨hwin32, hal32, hcr32⟩ := hStackSlot 32 (by omega) (by decide)
  obtain ⟨m19, hs19, hb19, hv19⟩ := step_ldsp_gen mf2 fc2 e.base 54 (by decide) (by decide) 0x7282#16 i18 5#5 32#12
    (dec_i18 mf2 hfc2_board) (by rw [hfc2_pc, read16_linked fc2 e.base hi1 lo1 hi2 lo2 54 (by decide) hcode_fc2]; simp [linkedByte]; decide)
    (by decide) rfl (by simp [cpuStep, i18, h32se]) hfc2_board hfc2_ag hWinCode hBaseAlign hImgWithin hfc2_pc
    (by rw [hfc2_sp, h32se]; exact hwin32) (by rw [hfc2_sp, h32se]; exact hal32)
    (by rw [hfc2_sp, h32se]; exact canReadSpan_of 8 hcr32)
  let s19 := cpuStep fc2 i18
  have hpc19 : s19.pc = e.base + BitVec.ofNat 64 56 := by
    change (cpuPut (cpuAdvance fc2 2) 5#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hfc2_pc, bv64_add_add e.base 54 2 56 rfl]
  have ht0_19 : s19.reg 5#5 = if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64 := by
    change (cpuPut (cpuAdvance fc2 2) 5#5 (read64Mem fc2.mem (fc2.reg 2#5 + (32#12 : BitVec 12).signExtend 64))).reg 5#5 = _
    rw [cpuPut_reg_self _ (by decide), hfc2_sp, h32se, bv64_sub64_add_off (e.cpu.reg 2#5) 32 32 rfl, hfc2_read_b1]
  have ha0_19 : s19.reg 10#5 = if U256Lo.u256Lo m (parentU256Args a) then 1#64 else 0#64 := by
    change (cpuPut (cpuAdvance fc2 2) 5#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hfc2_a0_val]
  have hsp19 : s19.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance fc2 2) 5#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hfc2_sp]
  have hpres19 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s19.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut (cpuAdvance fc2 2) 5#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 5#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hfc2_pres r hr hr2
  -- Step 19: i19 (and a0, a0, t0) at +56
  obtain ⟨m20, hs20, hb20, hv20⟩ := step_and m19 s19 e.base hi1 lo1 hi2 lo2 hb19 hv19 hWinCode hBaseAlign hImgWithin hcode_fc2 hpc19
  let s20 := cpuStep s19 i19
  have hpc20 : s20.pc = e.base + BitVec.ofNat 64 60 := by
    change (cpuPut (cpuAdvance s19 4) 10#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc19, bv64_add_add e.base 56 4 60 rfl]
  have ha0_20 : s20.reg 10#5 = if expectedValid m a then 1#64 else 0#64 := by
    change (cpuPut (cpuAdvance s19 4) 10#5 (s19.reg 10#5 &&& s19.reg 5#5)).reg 10#5 = _
    rw [cpuPut_reg_self _ (by decide), ha0_19, ht0_19, expectedValid_eq_u256Lo]
    cases U256Lo.u256Lo m (blockU256Args a) <;> cases U256Lo.u256Lo m (parentU256Args a) <;> decide
  have hsp20 : s20.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s19 4) 10#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp19]
  have hpres20 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s20.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut (cpuAdvance s19 4) 10#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 10#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hpres19 r hr hr2
  -- Step 20: i20 (c.ldsp t1, 24(sp)) at +60 -> reads [sp - 40]
  have h24se : (24#12 : BitVec 12).signExtend 64 = 24#64 := rfl
  obtain ⟨hwin24, hal24, hcr24⟩ := hStackSlot 24 (by omega) (by decide)
  obtain ⟨m21, hs21, hb21, hv21⟩ := step_ldsp_gen m20 s20 e.base 60 (by decide) (by decide) 0x6362#16 i20 6#5 24#12
    (dec_i20 m20 hb20) (by rw [hpc20, read16_linked s20 e.base hi1 lo1 hi2 lo2 60 (by decide) hcode_fc2]; simp [linkedByte]; decide)
    (by decide) rfl (by simp [cpuStep, i20, h24se]) hb20 hv20 hWinCode hBaseAlign hImgWithin hpc20
    (by rw [hsp20, h24se]; exact hwin24) (by rw [hsp20, h24se]; exact hal24)
    (by rw [hsp20, h24se]; exact canReadSpan_of 8 hcr24)
  let s21 := cpuStep s20 i20
  have hpc21 : s21.pc = e.base + BitVec.ofNat 64 62 := by
    change (cpuPut (cpuAdvance s20 2) 6#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc20, bv64_add_add e.base 60 2 62 rfl]
  have ht1_21 : s21.reg 6#5 = addr a.out := by
    change (cpuPut (cpuAdvance s20 2) 6#5 (read64Mem s20.mem (s20.reg 2#5 + (24#12 : BitVec 12).signExtend 64))).reg 6#5 = _
    rw [cpuPut_reg_self _ (by decide), hsp20, h24se, bv64_sub64_add_off (e.cpu.reg 2#5) 24 40 rfl, show s20.mem = fc2.mem from rfl, hfc2_read_out]
  have ha0_21 : s21.reg 10#5 = if expectedValid m a then 1#64 else 0#64 := by
    change (cpuPut (cpuAdvance s20 2) 6#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_20]
  have hsp21 : s21.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s20 2) 6#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp20]
  have hpres21 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s21.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut (cpuAdvance s20 2) 6#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 6#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hpres20 r hr hr2
  -- Step 21: i21 (sd a0, 0(t1)) at +62 -> writes [addr a.out]
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.1
  have hout_align : a.out % 8 = 0 := hent.2.2.2.2.2.2.1
  have hout_win : RAMWindow (s21.reg 6#5) 8 := by
    rw [ht1_21]; apply ramWindow8_of
    · unfold Fits at hfit_out; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; omega
    · exact hCanWin
    · intro j hj
      exact (hadm.writePerm _ (show spec.writable m a (addr a.out + BitVec.ofNat 64 j) from by
        change Within a.out 8 _; simpa only [Nat.add_zero] using addr_within_sub (off := 0) hfit_out (by omega) hj)).1
  have hout_al : (s21.reg 6#5).toNat % 8 = 0 := by
    rw [ht1_21]; unfold Fits at hfit_out; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; omega
  obtain ⟨m22, hs22, hb22, hv22⟩ := step_sd m21 s21 e.base hi1 lo1 hi2 lo2 hb21 hv21 hWinCode hBaseAlign hImgWithin hcode_fc2 hpc21 hout_win hout_al
  obtain ⟨s22, hs22_eq⟩ : ∃ s22, s22 = cpuStep s21 i21 := ⟨_, rfl⟩
  have hv22' : StateAgrees e.canRead m22 s22 := hs22_eq ▸ hv22
  have hpc22 : s22.pc = e.base + BitVec.ofNat 64 66 := by
    rw [hs22_eq]; change (cpuAdvance s21 4).pc = _; rw [cpuAdvance_pc, hpc21, bv64_add_add e.base 62 4 66 rfl]
  have hsp22 : s22.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hs22_eq]; exact hsp21
  have hpres22 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s22.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; rw [hs22_eq]; exact hpres21 r hr hr2
  have hmem22 : s22.mem = store64Mem fc2.mem (addr a.out) (if expectedValid m a then 1#64 else 0#64) := by
    rw [hs22_eq]; change store64Mem s21.mem (s21.reg 6#5) (s21.reg 10#5) = _
    rw [ht1_21, ha0_21]; rfl
  have hmem22_unch : ∀ p, ¬spec.writable m a p → ¬stack e p → s22.mem p = m p := by
    intro p hnw hnst
    rw [hmem22, store64Mem_within_outside fc2.mem a.out 8 hfit_out _ p hnw (by omega), hfc2_mem_out p hnst, hadm.memory p]
  have hcode22 : ∀ i < 74, s22.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 hi2 lo2 i := by
    intro i hi
    have himg : image e (e.base + BitVec.ofNat 64 i) := by
      unfold image Within; rw [hText, bytes0_size]; have hpl := hWinCode.2
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmem22_unch _ (fun hw => hadm.dataApart _ hw himg) (fun hst => (hadm.stackApart _ hst).1 himg)]
    have h0 := hadm.memory (e.base + BitVec.ofNat 64 i)
    rw [← h0]; exact hCode0 i hi
  have hs22_read_ra : read64Mem s22.mem (e.cpu.reg 2#5 - 16#64) = e.cpu.reg 1#5 := by
    rw [hmem22]; unfold read64Mem
    have hnot : ∀ j < 8, ¬Within a.out 8 ((e.cpu.reg 2#5 - 16#64) + BitVec.ofNat 64 j) := fun j hj hw =>
      (hadm.stackApart _ (by rw [bv64_sub_add_j (e.cpu.reg 2#5) 48 16 j rfl]; exact hstackIn (48 + j) (by omega))).2.2 hw
    have hr (j : Nat) (hj : j < 8) := store64Mem_within_outside fc2.mem a.out 8 hfit_out
      (if expectedValid m a then 1#64 else 0#64) ((e.cpu.reg 2#5 - 16#64) + BitVec.ofNat 64 j) (hnot j hj) (by omega)
    have h0 : store64Mem fc2.mem (addr a.out) (if expectedValid m a then 1#64 else 0#64) (e.cpu.reg 2#5 - 16#64) = fc2.mem (e.cpu.reg 2#5 - 16#64) := by simpa using hr 0 (by omega)
    change read64Mem (store64Mem fc2.mem (addr a.out) _) _ = _
    unfold read64Mem
    rw [h0, hr 1 (by omega), hr 2 (by omega), hr 3 (by omega), hr 4 (by omega), hr 5 (by omega), hr 6 (by omega), hr 7 (by omega)]
    exact hfc2_read_ra
  -- Step 22: i22 (c.li a0, 0) at +66
  obtain ⟨m23, hs23, hb23, hv23⟩ := step_cli_0 m22 s22 e.base hi1 lo1 hi2 lo2 hb22 hv22' hWinCode hBaseAlign hImgWithin hcode22 hpc22
  let s23 := cpuStep s22 i22
  have hpc23 : s23.pc = e.base + BitVec.ofNat 64 68 := by
    change (cpuPut (cpuAdvance s22 2) 10#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc22, bv64_add_add e.base 66 2 68 rfl]
  have ha0_23 : s23.reg 10#5 = 0#64 := by
    change (cpuPut (cpuAdvance s22 2) 10#5 ((0#6 : BitVec 6).signExtend 64)).reg 10#5 = _
    rw [cpuPut_reg_self _ (by decide)]; rfl
  have hsp23 : s23.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s22 2) 10#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp22]
  have hpres23 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s23.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut (cpuAdvance s22 2) 10#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 10#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hpres22 r hr hr2
  -- Step 23: i23 (c.ldsp ra, 48(sp)) at +68 -> reads [sp - 16]
  have h48se : (48#12 : BitVec 12).signExtend 64 = 48#64 := rfl
  obtain ⟨hwin48, hal48, hcr48⟩ := hStackSlot 48 (by omega) (by decide)
  obtain ⟨m24, hs24, hb24, hv24⟩ := step_ldsp_gen m23 s23 e.base 68 (by decide) (by decide) 0x70c2#16 i23 1#5 48#12
    (dec_i23 m23 hb23) (by rw [hpc23, read16_linked s23 e.base hi1 lo1 hi2 lo2 68 (by decide) hcode22]; simp [linkedByte]; decide)
    (by decide) rfl (by simp [cpuStep, i23, h48se]) hb23 hv23 hWinCode hBaseAlign hImgWithin hpc23
    (by rw [hsp23, h48se]; exact hwin48) (by rw [hsp23, h48se]; exact hal48)
    (by rw [hsp23, h48se]; exact canReadSpan_of 8 hcr48)
  let s24 := cpuStep s23 i23
  have hpc24 : s24.pc = e.base + BitVec.ofNat 64 70 := by
    change (cpuPut (cpuAdvance s23 2) 1#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc23, bv64_add_add e.base 68 2 70 rfl]
  have hra24 : s24.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance s23 2) 1#5 (read64Mem s23.mem (s23.reg 2#5 + (48#12 : BitVec 12).signExtend 64))).reg 1#5 = _
    rw [cpuPut_reg_self _ (by decide), hsp23, h48se, bv64_sub64_add_off (e.cpu.reg 2#5) 48 16 rfl, show s23.mem = s22.mem from rfl, hs22_read_ra]
  have ha0_24 : s24.reg 10#5 = 0#64 := by change (cpuPut (cpuAdvance s23 2) 1#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_23]
  have hsp24 : s24.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by change (cpuPut (cpuAdvance s23 2) 1#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp23]
  have hpres24 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s24.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; change (cpuPut (cpuAdvance s23 2) 1#5 _).reg (BitVec.ofNat 5 r) = _
    have hne : BitVec.ofNat 5 r ≠ 1#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
      have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
      rw [Nat.mod_eq_of_lt hrl] at this; simp [lp64dPreservedRegs] at hr; omega
    rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hpres23 r hr hr2
  -- Step 24: i24 (c.addi16sp 64) at +70
  obtain ⟨m25, hs25, hb25, hv25⟩ := step_addi16sp m24 s24 e.base 70 (by decide) (by decide) 0x6121#16 4#6 (by decide)
    (dec_i24 m24 hb24) (by rw [hpc24, read16_linked s24 e.base hi1 lo1 hi2 lo2 70 (by decide) hcode22]; simp [linkedByte]; decide)
    (by decide) hb24 hv24 hWinCode hBaseAlign hImgWithin hpc24
  let s25 := cpuStep s24 i24
  have hpc25 : s25.pc = e.base + BitVec.ofNat 64 72 := by
    change (cpuPut (cpuAdvance s24 2) 2#5 _).pc = _; rw [cpuPut_pc, cpuAdvance_pc, hpc24, bv64_add_add e.base 70 2 72 rfl]
  have hsp25 : s25.reg 2#5 = e.cpu.reg 2#5 := by
    change (cpuPut (cpuAdvance s24 2) 2#5 (s24.reg 2#5 + (((4#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64))).reg 2#5 = _
    rw [cpuPut_reg_self _ (by decide), hsp24, show (((4#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64) = 64#64 from rfl, bv64_sub64_add64]
  have hra25 : s25.reg 1#5 = e.cpu.reg 1#5 := by change (cpuPut (cpuAdvance s24 2) 2#5 _).reg 1#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hra24]
  have ha0_25 : s25.reg 10#5 = 0#64 := by change (cpuPut (cpuAdvance s24 2) 2#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_24]
  have hpres25 : ∀ r ∈ lp64dPreservedRegs, s25.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; by_cases hr2 : r = 2
    · subst hr2; exact hsp25
    · change (cpuPut (cpuAdvance s24 2) 2#5 _).reg (BitVec.ofNat 5 r) = _
      have hne : BitVec.ofNat 5 r ≠ 2#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
        have hrl : r < 32 := by simp [lp64dPreservedRegs] at hr; omega
        rw [Nat.mod_eq_of_lt hrl] at this; exact hr2 (by omega)
      rw [cpuPut_reg_other _ hne, cpuAdvance_reg]; exact hpres24 r hr hr2
  -- Step 25: i25 (c.jr ra) at +72
  obtain ⟨mf, hs26, hbf, hvf⟩ := step_jr_ra m25 s25 e.base hi1 lo1 hi2 lo2 hb25 hv25 hWinCode hBaseAlign hImgWithin hPad74 hPad75 hcode22 hpc25
    (by rw [hra25]; exact hadm.raEven)
  let fCpu := cpuStep s25 i25
  have hf_pc : fCpu.pc = e.cpu.reg 1#5 := by
    change s25.reg 1#5 &&& ~~~(1 : Addr) = _; rw [hra25]; exact mask1_eq_of_even _ hadm.raEven
  have hf_a0 : (fCpu.reg 10#5).toNat = Status.OK := by
    change (s25.reg 10#5).toNat = _; rw [ha0_25]; rfl
  have hf_pres : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := hpres25
  have hf_mem : fCpu.mem = s22.mem := rfl
  have hHoldsOut : HoldsU64 fCpu.mem a.out (if expectedValid m a then 1 else 0) := by
    rw [hf_mem, hmem22]
    have hv : (if expectedValid m a then (1#64 : BitVec 64) else 0#64).toNat =
        if expectedValid m a then 1 else 0 := by cases expectedValid m a <;> decide
    have h0 := holdsU64_store64Mem fc2.mem a.out hfit_out (if expectedValid m a then 1#64 else 0#64) (by
      cases expectedValid m a <;> first | (left; decide) | (right; decide))
    rwa [hv] at h0
  have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → fCpu.mem p = m p := by
    intro p hnw hnst; rw [hf_mem]; exact hmem22_unch p hnw hnst
  let evsEnd : List Event :=
    [mkEvent fc2 i18, mkEvent s19 i19, mkEvent s20 i20, mkEvent s21 i21,
     mkEvent s22 i22, mkEvent s23 i23, mkEvent s24 i24, mkEvent s25 i25]
  have ha_18 : mkEvent fc2 i18 = ⟨fc2.pc, e.cpu.reg 2#5 - 64#64, [⟨false, e.cpu.reg 2#5 - 32#64, 8⟩], none⟩ := by
    simp [mkEvent, dataAccessesAt, hfc2_sp, bv64_sub64_add_off (e.cpu.reg 2#5) 32 32 rfl]
  have ha_19 : mkEvent s19 i19 = ⟨s19.pc, e.cpu.reg 2#5 - 64#64, [], none⟩ := by
    simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, hsp19]
  have ha_20 : mkEvent s20 i20 = ⟨s20.pc, e.cpu.reg 2#5 - 64#64, [⟨false, e.cpu.reg 2#5 - 40#64, 8⟩], none⟩ := by
    simp [mkEvent, dataAccessesAt, hsp20, bv64_sub64_add_off (e.cpu.reg 2#5) 24 40 rfl]
  have ha_21 : mkEvent s21 i21 = ⟨s21.pc, e.cpu.reg 2#5 - 64#64, [⟨true, addr a.out, 8⟩], none⟩ := by
    simp [mkEvent, dataAccessesAt, hsp21, ht1_21]
  have ha_22 : mkEvent s22 i22 = ⟨s22.pc, e.cpu.reg 2#5 - 64#64, [], none⟩ := by
    simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, hsp22]
  have ha_23 : mkEvent s23 i23 = ⟨s23.pc, e.cpu.reg 2#5 - 64#64, [⟨false, e.cpu.reg 2#5 - 16#64, 8⟩], none⟩ := by
    simp [mkEvent, dataAccessesAt, hsp23, bv64_sub64_add_off (e.cpu.reg 2#5) 48 16 rfl]
  have ha_24 : mkEvent s24 i24 = ⟨s24.pc, e.cpu.reg 2#5 - 64#64, [], none⟩ := by
    simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, hsp24]
  have ha_25 : mkEvent s25 i25 = ⟨s25.pc, e.cpu.reg 2#5, [], none⟩ := by
    simp [mkEvent, dataAccessesAt, Lantern.Proofs.RISCV64.lantern_u256_lo.dataAccessesAt, hsp25]
  refine ⟨mf, fCpu, evsEnd, ?_, hf_pc, hf_a0, hf_pres, hHoldsOut, hUnch, rfl, ?_, ?_, ?_, ?_⟩
  · exact .step (by decide) (by decide) hs19 rfl hv19
      (.step (by decide) (by decide) hs20 rfl hv20
        (.step (by decide) (by decide) hs21 rfl hv21
          (.step (by decide) (by decide) hs22 hs22_eq hv22'
            (.step (by decide) (by decide) hs23 rfl hv23
              (.step (by decide) (by decide) hs24 rfl hv24
                (.step (by decide) (by decide) hs25 rfl hv25
                  (.done rfl hs26 rfl hvf)))))))
  · have hf_stk : ∀ off, off + 8 ≤ 64 →
        (DataAccess.addresses ⟨false, e.cpu.reg 2#5 - BitVec.ofNat 64 (64 - off), 8⟩).filter
          (nonStackImageFilter e) = [] := by
      intro off hoff; rw [← bv64_sub64_add_off (e.cpu.reg 2#5) off (64 - off) (by omega)]; exact hStackFilter off 8 hoff
    have hf32 := hf_stk 32 (by omega)
    have hf40 := hf_stk 24 (by omega)
    have hf16 := hf_stk 48 (by omega)
    change (DataAccess.addresses ⟨false, e.cpu.reg 2#5 - 32#64, 8⟩).filter (nonStackImageFilter e) = [] at hf32
    change (DataAccess.addresses ⟨false, e.cpu.reg 2#5 - 40#64, 8⟩).filter (nonStackImageFilter e) = [] at hf40
    change (DataAccess.addresses ⟨false, e.cpu.reg 2#5 - 16#64, 8⟩).filter (nonStackImageFilter e) = [] at hf16
    simp only [evsEnd, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      ha_18, ha_19, ha_20, ha_21, ha_22, ha_23, ha_24, ha_25, List.filter_cons, List.filter_nil,
      Bool.true_beq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.flatMap_append, List.filter_append]
    rw [hf32, hf40, hf16]; rfl
  · simp only [evsEnd, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      ha_18, ha_19, ha_20, ha_21, ha_22, ha_23, ha_24, ha_25, List.filter_cons, List.filter_nil,
      Bool.false_beq, beq_self_eq_true, ↓reduceIte, List.filter_append]
    simp [DataAccess.addresses]
  · simp [evsEnd, ha_18, ha_19, ha_20, ha_21, ha_22, ha_23, ha_24, ha_25]
  · intro ev hev; rw [hsp2eq]; simp only [evsEnd, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ha_18, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_19, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_20, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_21, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_22, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_23, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_24, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · rw [ha_25]; simp

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs, SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      dataBytes e false evs =
        (limbsReadsFrom 3 m (blockU256Args a) ++ limbsReadsFrom 3 m (parentU256Args a)).filter
          (nonStackImageFilter e) ∧
      dataBytes e true evs =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
          (nonStackImageFilter e) ∧
      calls e evs = ["lantern_u256_lo", "lantern_u256_lo"] ∧
      evs.length = 28 + limbsStepsFrom 3 m (blockU256Args a) + limbsStepsFrom 3 m (parentU256Args a) := by
  rcases hfix with ⟨hText, hEntry, hBoardEq, hViewEq, hImgReadEq, hCanWin, hExecRun,
    c1Base, hi1, lo1, hi2, lo2, _, hC1Name, hReach1, hReach2, hPlacedEq, hC1Win, hC1Align, hC1Props, hC1Mem⟩
  rcases (hPlacedEq ▸ hadm.placed) with ⟨hWinCode, hBaseAlign, hPad74, hPad75, hCode0⟩
  have hBoard : ScalarBoard e.sail := hBoardEq ▸ hadm.board
  have hView : StateAgrees e.canRead e.sail e.cpu := hViewEq ▸ hadm.view
  have hImgRead : ∀ p, image e p → e.canRead p 1 = true := hImgReadEq ▸ hadm.imageRead
  have hBound64 : e.bound = 64 := hadm.stackBound
  have hsb : spec.stackBound Isa.riscv64 m a = 64 := rfl
  have hsp2eq : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hsp64 : 64 ≤ (e.cpu.reg 2#5).toNat := by
    have := hadm.stackRAM; rw [hsb, hsp2eq] at this; omega
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.1
  -- Prolog
  obtain ⟨m10, s10, evsPre, hpreD, hb10, hv10, hpc10, hra10, hra10_even, ha0_10, ha1_10, hsp10, hpres10,
    hmem10_out, hcode10, hs10_read_ra, hs10_read_parent, hs10_read_config, hs10_read_out, hs10_c1Code,
    hPre_len, hPre_rd, hPre_wr, hPre_calls, hPre_sp⟩ :=
    eval_prolog e m a hent hadm hText hEntry hBoard hView hImgRead c1Base hi1 lo1 hi2 lo2
      hC1Name hReach1 hWinCode hBaseAlign (bytes0_size ▸ hCode0) hC1Win hC1Align hC1Props hC1Mem
  -- Call 1
  let c1Args := blockU256Args a
  have hc1Ent : U256Lo.spec.entry s10.mem c1Args := by
    change U256Lo.spec.entry m c1Args; exact @blockU256Args_entry m a hent
  let eC1 : Env :=
    { sail := m10, cpu := s10, base := c1Base, textBytes := 40, calleeName := e.calleeName,
      canRead := e.canRead, canWrite := e.canWrite, bound := 0, entryOffset := 0,
      board := ScalarBoard m10, view := StateAgrees e.canRead m10 s10,
      placed := RAMWindow c1Base 40 ∧ c1Base.toNat % 4 = 0 ∧
        ∀ i < 40, s10.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte i,
      imageRead := ∀ p, Within c1Base.toNat 40 p → e.canRead p 1 = true,
      execRun := Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk e.canRead }
  have hc1Adm : Lantern.RISCV64.lantern_u256_lo.machine.admissible eC1 s10.mem c1Args := by
    refine ⟨⟨Lantern.Models.RISCV64.lantern_u256_lo.variants.head (by decide), List.mem_cons_self ..,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCanWin, rfl⟩, ?_⟩
    exact
      { board := hb10
        view := hv10
        placed := ⟨hC1Win, hC1Align, hs10_c1Code⟩
        imageRead := fun p hp => (hC1Props p hp).1
        memory := fun _ => rfl
        pc := by change s10.pc = c1Base + BitVec.ofNat 64 0; rw [hpc10, BitVec.add_zero]
        argCount := by simp [U256Lo.argsList]
        argRegs := fun i hi => by
          match i with
          | 0 => change s10.reg 10#5 = addr (a.block + powBlockTotalDifficultyOffset); exact ha0_10
          | 1 => change s10.reg 11#5 = addr (a.config + terminalTotalDifficultyOffset); exact ha1_10
          | _ + 2 => simp [U256Lo.argsList] at hi; omega
        argFit := fun v hv => by
          rcases hc1Ent with ⟨_, ha_fit, _, hb_fit⟩
          simp only [U256Lo.argsList, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact Nat.lt_of_lt_of_le (by omega) ha_fit
          · exact Nat.lt_of_lt_of_le (by omega) hb_fit
        spAligned := by
          have hsub : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
            rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hsp64)]; rfl
          have hsp_al := hadm.spAligned; rw [hsp2eq] at hsp_al
          change (s10.reg 2#5).toNat % 16 = 0; rw [hsp10, hsub]; omega
        stackBound := rfl
        stackRAM := by
          have hsub : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
            rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hsp64)]; rfl
          change 0x80000000 + 0 ≤ (s10.reg 2#5).toNat ∧ (s10.reg 2#5).toNat ≤ 0x100000000
          have hram := hadm.stackRAM; rw [hsb, hsp2eq] at hram; rw [hsp10, hsub]; omega
        raEven := hra10_even
        stackApart := fun p hp => by
          simp only [stack] at hp; change (s10.reg 2#5).toNat - 0 ≤ p.toNat ∧ p.toNat < (s10.reg 2#5).toNat at hp; omega
        dataApart := fun p hp => False.elim hp
        stackPerm := fun p hp => by
          simp only [stack] at hp; change (s10.reg 2#5).toNat - 0 ≤ p.toNat ∧ p.toNat < (s10.reg 2#5).toNat at hp; omega
        readPerm := fun p hp => hadm.readPerm p (@blockU256Args_readable m a hent p hp)
        writePerm := fun p hp => False.elim hp }
  obtain ⟨⟨⟨mf1, fc1⟩, runC1, evsC1, hwC1, rfl⟩, hForallC1⟩ :=
    Lantern.RISCV64.lantern_u256_lo.equal eC1 s10.mem c1Args hc1Ent hc1Adm
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 ⟨mf1, fc1⟩ _ ⟨evsC1, hwC1, rfl⟩
  have hCanA1 : ∀ off, off + 8 ≤ 32 → ∀ j < 8, e.canRead (addr (c1Args.a + off) + BitVec.ofNat 64 j) 1 = true :=
    fun off hoff j hj => hadm.readPerm _ (@blockU256Args_readable m a hent _ (Or.inl (addr_within_sub hc1Ent.2.1 hoff hj)))
  have hCanB1 : ∀ off, off + 8 ≤ 32 → ∀ j < 8, e.canRead (addr (c1Args.b + off) + BitVec.ofNat 64 j) 1 = true :=
    fun off hoff j hj => hadm.readPerm _ (@blockU256Args_readable m a hent _ (Or.inr (addr_within_sub hc1Ent.2.2.2 hoff hj)))
  obtain ⟨hwC1_dwalk, hfc1_board, hfc1_mem, hevsC1_info, hC1_wr, hC1_rd, hC1_len⟩ :=
    u256_trace_info c1Base hC1Align hC1Win (fun p hp => (hC1Props p hp).1) hCanWin
      c1Args hc1Ent.1 hc1Ent.2.1 hc1Ent.2.2.1 hc1Ent.2.2.2 hCanA1 hCanB1 m10 s10 mf1 fc1 evsC1
      hb10 hv10 hpc10 hs10_c1Code ha0_10 ha1_10 hra10_even hwC1
  have hfc1_ag : StateAgrees e.canRead mf1 fc1 := sailDWalk_final_agrees hwC1_dwalk
  have hfc1_pc : fc1.pc = e.base + 28#64 := by rw [hRetC1.1]; exact hra10
  have hfc1_sp : fc1.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    have h := hRetC1.2 2 (by simp [lp64dPreservedRegs])
    change fc1.reg 2#5 = s10.reg 2#5 at h; exact h.trans hsp10
  have hfc1_a0_val : fc1.reg 10#5 = if U256Lo.u256Lo m (blockU256Args a) then 1#64 else 0#64 := by
    have hr := hGC1.result.2
    change (fc1.reg 10).toNat = if U256Lo.u256Lo s10.mem c1Args then 1 else 0 at hr
    have hagree : U256Lo.u256Lo s10.mem c1Args = U256Lo.u256Lo m (blockU256Args a) := by
      apply u256Lo_congr hc1Ent
      intro p hp
      exact (hmem10_out p (fun hst => (hadm.stackApart p hst).2.1 (@blockU256Args_readable m a hent p hp))).trans (hadm.memory p)
    rw [hagree] at hr
    apply BitVec.eq_of_toNat_eq
    change (fc1.reg 10#5).toNat = _
    cases hb : U256Lo.u256Lo m (blockU256Args a) <;> simp [hb] at hr ⊢ <;> exact hr
  have hfc1_pres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fc1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; exact (hRetC1.2 r hr).trans (hpres10 r hr hr2)
  have hb1_congr := limbsFrom_congr 3 (by decide) (m₂ := m) hc1Ent
    (fun p hp => (hmem10_out p (fun hst => (hadm.stackApart p hst).2.1 (@blockU256Args_readable m a hent p hp))).trans (hadm.memory p))
  -- Mid
  obtain ⟨m18, s18, evsMid, hmidD, hb18, hv18, hpc18, hra18, hra18_even, ha0_18, ha1_18, hsp18, hpres18,
    hmem18_out, hcode18, hs18_read_ra, hs18_read_b1, hs18_read_out, hs18_c1Code,
    hMid_len, hMid_rd, hMid_wr, hMid_calls, hMid_sp⟩ :=
    eval_mid e m a hent hadm hText hImgRead c1Base hi1 lo1 hi2 lo2 hC1Name hReach2 hWinCode hBaseAlign
      hC1Win hC1Align hC1Props hC1Mem (bytes0_size ▸ hCode0) mf1 fc1 hfc1_board hfc1_ag hfc1_pc hfc1_sp hfc1_a0_val hfc1_pres
      (fun p hp => by rw [hfc1_mem]; exact hmem10_out p hp)
      (fun i hi => by rw [hfc1_mem]; exact hcode10 i hi)
      (by rw [hfc1_mem]; exact hs10_read_ra)
      (by rw [hfc1_mem]; exact hs10_read_parent)
      (by rw [hfc1_mem]; exact hs10_read_config)
      (by rw [hfc1_mem]; exact hs10_read_out)
  -- Call 2
  let c2Args := parentU256Args a
  have hc2Ent : U256Lo.spec.entry s18.mem c2Args := by
    change U256Lo.spec.entry m c2Args; exact @parentU256Args_entry m a hent
  let eC2 : Env :=
    { sail := m18, cpu := s18, base := c1Base, textBytes := 40, calleeName := e.calleeName,
      canRead := e.canRead, canWrite := e.canWrite, bound := 0, entryOffset := 0,
      board := ScalarBoard m18, view := StateAgrees e.canRead m18 s18,
      placed := RAMWindow c1Base 40 ∧ c1Base.toNat % 4 = 0 ∧
        ∀ i < 40, s18.mem (c1Base + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte i,
      imageRead := ∀ p, Within c1Base.toNat 40 p → e.canRead p 1 = true,
      execRun := Lantern.Proofs.RISCV64.lantern_u256_lo.SailWalk e.canRead }
  have hc2Adm : Lantern.RISCV64.lantern_u256_lo.machine.admissible eC2 s18.mem c2Args := by
    refine ⟨⟨Lantern.Models.RISCV64.lantern_u256_lo.variants.head (by decide), List.mem_cons_self ..,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCanWin, rfl⟩, ?_⟩
    exact
      { board := hb18
        view := hv18
        placed := ⟨hC1Win, hC1Align, hs18_c1Code⟩
        imageRead := fun p hp => (hC1Props p hp).1
        memory := fun _ => rfl
        pc := by change s18.pc = c1Base + BitVec.ofNat 64 0; rw [hpc18, BitVec.add_zero]
        argCount := by simp [U256Lo.argsList]
        argRegs := fun i hi => by
          match i with
          | 0 => change s18.reg 10#5 = addr (a.parent + powBlockTotalDifficultyOffset); exact ha0_18
          | 1 => change s18.reg 11#5 = addr (a.config + terminalTotalDifficultyOffset); exact ha1_18
          | _ + 2 => simp [U256Lo.argsList] at hi; omega
        argFit := fun v hv => by
          rcases hc2Ent with ⟨_, ha_fit, _, hb_fit⟩
          simp only [U256Lo.argsList, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact Nat.lt_of_lt_of_le (by omega) ha_fit
          · exact Nat.lt_of_lt_of_le (by omega) hb_fit
        spAligned := by
          have hsub : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
            rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hsp64)]; rfl
          have hsp_al := hadm.spAligned; rw [hsp2eq] at hsp_al
          change (s18.reg 2#5).toNat % 16 = 0; rw [hsp18, hsub]; omega
        stackBound := rfl
        stackRAM := by
          have hsub : (e.cpu.reg 2#5 - 64#64).toNat = (e.cpu.reg 2#5).toNat - 64 := by
            rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hsp64)]; rfl
          change 0x80000000 + 0 ≤ (s18.reg 2#5).toNat ∧ (s18.reg 2#5).toNat ≤ 0x100000000
          have hram := hadm.stackRAM; rw [hsb, hsp2eq] at hram; rw [hsp18, hsub]; omega
        raEven := hra18_even
        stackApart := fun p hp => by
          simp only [stack] at hp; change (s18.reg 2#5).toNat - 0 ≤ p.toNat ∧ p.toNat < (s18.reg 2#5).toNat at hp; omega
        dataApart := fun p hp => False.elim hp
        stackPerm := fun p hp => by
          simp only [stack] at hp; change (s18.reg 2#5).toNat - 0 ≤ p.toNat ∧ p.toNat < (s18.reg 2#5).toNat at hp; omega
        readPerm := fun p hp => hadm.readPerm p (@parentU256Args_readable m a hent p hp)
        writePerm := fun p hp => False.elim hp }
  obtain ⟨⟨⟨mf2, fc2⟩, runC2, evsC2, hwC2, rfl⟩, hForallC2⟩ :=
    Lantern.RISCV64.lantern_u256_lo.equal eC2 s18.mem c2Args hc2Ent hc2Adm
  obtain ⟨hGC2, hRetC2⟩ := hForallC2 ⟨mf2, fc2⟩ _ ⟨evsC2, hwC2, rfl⟩
  have hCanA2 : ∀ off, off + 8 ≤ 32 → ∀ j < 8, e.canRead (addr (c2Args.a + off) + BitVec.ofNat 64 j) 1 = true :=
    fun off hoff j hj => hadm.readPerm _ (@parentU256Args_readable m a hent _ (Or.inl (addr_within_sub hc2Ent.2.1 hoff hj)))
  have hCanB2 : ∀ off, off + 8 ≤ 32 → ∀ j < 8, e.canRead (addr (c2Args.b + off) + BitVec.ofNat 64 j) 1 = true :=
    fun off hoff j hj => hadm.readPerm _ (@parentU256Args_readable m a hent _ (Or.inr (addr_within_sub hc2Ent.2.2.2 hoff hj)))
  obtain ⟨hwC2_dwalk, hfc2_board, hfc2_mem, hevsC2_info, hC2_wr, hC2_rd, hC2_len⟩ :=
    u256_trace_info c1Base hC1Align hC1Win (fun p hp => (hC1Props p hp).1) hCanWin
      c2Args hc2Ent.1 hc2Ent.2.1 hc2Ent.2.2.1 hc2Ent.2.2.2 hCanA2 hCanB2 m18 s18 mf2 fc2 evsC2
      hb18 hv18 hpc18 hs18_c1Code ha0_18 ha1_18 hra18_even hwC2
  have hfc2_ag : StateAgrees e.canRead mf2 fc2 := sailDWalk_final_agrees hwC2_dwalk
  have hfc2_pc : fc2.pc = e.base + 54#64 := by rw [hRetC2.1]; exact hra18
  have hfc2_sp : fc2.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    have h := hRetC2.2 2 (by simp [lp64dPreservedRegs])
    change fc2.reg 2#5 = s18.reg 2#5 at h; exact h.trans hsp18
  have hfc2_a0_val : fc2.reg 10#5 = if U256Lo.u256Lo m (parentU256Args a) then 1#64 else 0#64 := by
    have hr := hGC2.result.2
    change (fc2.reg 10).toNat = if U256Lo.u256Lo s18.mem c2Args then 1 else 0 at hr
    have hagree : U256Lo.u256Lo s18.mem c2Args = U256Lo.u256Lo m (parentU256Args a) := by
      apply u256Lo_congr hc2Ent
      intro p hp
      exact (hmem18_out p (fun hst => (hadm.stackApart p hst).2.1 (@parentU256Args_readable m a hent p hp))).trans (hadm.memory p)
    rw [hagree] at hr
    apply BitVec.eq_of_toNat_eq
    change (fc2.reg 10#5).toNat = _
    cases hb : U256Lo.u256Lo m (parentU256Args a) <;> simp [hb] at hr ⊢ <;> exact hr
  have hfc2_pres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fc2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2; exact (hRetC2.2 r hr).trans (hpres18 r hr hr2)
  have hb2_congr := limbsFrom_congr 3 (by decide) (m₂ := m) hc2Ent
    (fun p hp => (hmem18_out p (fun hst => (hadm.stackApart p hst).2.1 (@parentU256Args_readable m a hent p hp))).trans (hadm.memory p))
  -- Epilog
  obtain ⟨mf, fCpu, evsEnd, hendD, hf_pc, hf_a0, hf_pres, hHoldsOut, hUnch,
    hEnd_len, hEnd_rd, hEnd_wr, hEnd_calls, hEnd_sp⟩ :=
    eval_epilog e m a hent hadm hText hImgRead hCanWin hi1 lo1 hi2 lo2 hWinCode hBaseAlign
      hPad74 hPad75 (bytes0_size ▸ hCode0) mf2 fc2 hfc2_board hfc2_ag hfc2_pc hfc2_sp hfc2_a0_val hfc2_pres
      (fun p hp => by rw [hfc2_mem]; exact hmem18_out p hp)
      (fun i hi => by rw [hfc2_mem]; exact hcode18 i hi)
      (by rw [hfc2_mem]; exact hs18_read_ra)
      (by rw [hfc2_mem]; exact hs18_read_b1)
      (by rw [hfc2_mem]; exact hs18_read_out)
  -- Stitch
  have hwC2_lifted : SailDWalk e.canRead 1 m18 s18 mf fCpu (evsC2 ++ evsEnd) :=
    saildwalk_compose_call (Nat.le_refl 1) hwC2_dwalk hendD
  have hw_mid : SailDWalk e.canRead 0 mf1 fc1 mf fCpu (evsMid ++ (evsC2 ++ evsEnd)) :=
    hmidD mf fCpu (evsC2 ++ evsEnd) hwC2_lifted
  have hwC1_lifted : SailDWalk e.canRead 1 m10 s10 mf fCpu (evsC1 ++ (evsMid ++ (evsC2 ++ evsEnd))) :=
    saildwalk_compose_call (Nat.le_refl 1) hwC1_dwalk hw_mid
  let evs := evsPre ++ (evsC1 ++ (evsMid ++ (evsC2 ++ evsEnd)))
  have hw_full : SailDWalk e.canRead 0 e.sail e.cpu mf fCpu evs :=
    hpreD mf fCpu (evsC1 ++ (evsMid ++ (evsC2 ++ evsEnd))) hwC1_lifted
  have hDataR : dataBytes e false evs =
      (limbsReadsFrom 3 m (blockU256Args a) ++ limbsReadsFrom 3 m (parentU256Args a)).filter
        (nonStackImageFilter e) := by
    change (((evs.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses).filter
        (nonStackImageFilter e) = _
    dsimp only [evs]
    simp only [List.flatMap_append, List.filter_append]
    rw [hPre_rd, hC1_rd, hMid_rd, hC2_rd, hEnd_rd, hb1_congr.1, hb2_congr.1]
    simp [c1Args, c2Args]
  have hDataW : dataBytes e true evs =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
        (nonStackImageFilter e) := by
    change (((evs.flatMap Event.accesses).filter (fun da => da.write == true)).flatMap DataAccess.addresses).filter
        (nonStackImageFilter e) = _
    dsimp only [evs]
    simp only [List.flatMap_append, List.filter_append]
    rw [hPre_wr, hC1_wr, hMid_wr, hC2_wr, hEnd_wr]
    simp
  have hCalls : calls e evs = ["lantern_u256_lo", "lantern_u256_lo"] := by
    unfold calls
    have hc1_fm : evsC1.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [(hevsC1_info ev hev).2]
    have hc2_fm : evsC2.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [(hevsC2_info ev hev).2]
    dsimp only [evs]
    simp only [List.filterMap_append]
    rw [hPre_calls, hc1_fm, hMid_calls, hc2_fm, hEnd_calls]
    rfl
  have hStack : stackUse e evs ≤ 64 := by
    unfold stackUse
    have hfold : ∀ (l : List Nat) (acc : Nat), acc ≤ 64 → (∀ x ∈ l, x ≤ 64) → l.foldl max acc ≤ 64 := by
      intro l; induction l with
      | nil => intro acc hacc _; exact hacc
      | cons x xs ih => intro acc hacc hl; exact ih _ (Nat.max_le.mpr ⟨hacc, hl x (List.mem_cons_self ..)⟩) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    apply hfold _ 0 (Nat.zero_le _)
    intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨ev, hev, rfl⟩
    dsimp only [evs] at hev
    simp only [List.mem_append] at hev
    rcases hev with h1 | h2 | h3 | h4 | h5
    · exact hPre_sp ev h1
    · rw [hsp2eq, (hevsC1_info ev h2).1, hsp10, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · exact hMid_sp ev h3
    · rw [hsp2eq, (hevsC2_info ev h4).1, hsp18, bv64_sub64_sub_self_toNat (e.cpu.reg 2#5) hsp64]; exact Nat.le_refl _
    · exact hEnd_sp ev h5
  have hLen : evs.length = 28 + limbsStepsFrom 3 m (blockU256Args a) + limbsStepsFrom 3 m (parentU256Args a) := by
    dsimp only [evs]
    simp only [List.length_append]
    rw [hPre_len, hC1_len, hMid_len, hC2_len, hEnd_len, hb1_congr.2, hb2_congr.2]
    dsimp only [c1Args, c2Args]; omega
  have hReads : ∀ p ∈ (project e fCpu evs).reads, spec.readable m a p ∨ spec.writable m a p := by
    intro p hp; change p ∈ dataBytes e false evs at hp; rw [hDataR] at hp
    simp only [List.mem_filter, List.mem_append] at hp
    left; rcases hp.1 with hp1 | hp2
    · exact @blockU256Args_readable m a hent p (limbsReadsFrom_readable 3 (by decide) m (blockU256Args a) (@blockU256Args_entry m a hent) p hp1)
    · exact @parentU256Args_readable m a hent p (limbsReadsFrom_readable 3 (by decide) m (parentU256Args a) (@parentU256Args_entry m a hent) p hp2)
  have hWrites : ∀ p ∈ (project e fCpu evs).writes, spec.writable m a p := by
    intro p hp; change p ∈ dataBytes e true evs at hp; rw [hDataW] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩; change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa only [Nat.add_zero] using addr_within_sub (off := 0) hfit_out (by omega) hj
  have hStepBound : (project e fCpu evs).steps ≤ stepBound m a := by
    change evs.length ≤ stepBound m a; rw [hLen, stepBound]
    have h1 := limbsStepsFrom_le 3 m (blockU256Args a)
    have h2 := limbsStepsFrom_le 3 m (parentU256Args a)
    omega
  refine ⟨mf, fCpu, evs, hw_full, ?_, ⟨hf_pc, hf_pres⟩, hDataR, hDataW, hCalls, hLen⟩
  exact
    { result := ⟨hf_a0, hHoldsOut⟩
      writes := fun p hp => Or.inl (hWrites p hp)
      reads := fun p hp => match hReads p hp with | Or.inl h => Or.inl h | Or.inr h => Or.inr (Or.inl h)
      unchanged := fun p hnw _ hnst => hUnch p hnw hnst
      rollback := fun h => absurd hf_a0 h
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        change c ∈ calls e evs at hc; rw [hCalls] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> decide
      stack := hStack
      steps := hStepBound
      effects := rfl }

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm
  let f : Lantern.Proofs.RISCV64.Contract.Final := ⟨fSail, fCpu⟩
  refine ⟨⟨f, project e f.cpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hfix.2.2.2.2.2.2.1]; exact hwalk
  · rintro ⟨mf', sf'⟩ run' ⟨evs', hw', hproj⟩
    rw [hfix.2.2.2.2.2.2.1] at hw'
    obtain ⟨hmf, hcpu, rfl⟩ := SailDWalk.unique hwalk hw'
    subst hproj
    have hg' : spec.Guarantees .riscv64 stepBound (stack e) m a (project e sf' evs) := by
      simpa [f, hcpu] using hguar
    have hr' : Returned e ⟨mf', sf'⟩ := by
      simpa [f, hmf, hcpu] using hret
    exact ⟨hg', hr'⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hnonsec hex1 hex2
  obtain ⟨_, _, evs₁, hw₁, _, _, hR1, hW1, hC1, hL1⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨_, _, evs₂, hw₂, _, _, hR2, hW2, hC2, hL2⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1', hw1', hrun1⟩
  rcases hex2 with ⟨evs2', hw2', hrun2⟩
  have heq1 : e₁.execRun = SailDWalk e₁.canRead 0 := hfix1.2.2.2.2.2.2.1
  have heq2 : e₂.execRun = SailDWalk e₂.canRead 0 := hfix2.2.2.2.2.2.2.1
  obtain ⟨_, _, rfl⟩ := SailDWalk.unique hw₁ (heq1 ▸ hw1')
  obtain ⟨_, _, rfl⟩ := SailDWalk.unique hw₂ (heq2 ▸ hw2')
  subst hrun1; subst hrun2
  have hAgree1 : ∀ p, U256Lo.spec.readable m₁ (blockU256Args a) p → m₁ p = m₂ p :=
    fun p hp => hnonsec p (@blockU256Args_readable m₁ a hent1 p hp) (fun h => False.elim h)
  have hAgree2 : ∀ p, U256Lo.spec.readable m₁ (parentU256Args a) p → m₁ p = m₂ p :=
    fun p hp => hnonsec p (@parentU256Args_readable m₁ a hent1 p hp) (fun h => False.elim h)
  have hb1 := limbsFrom_congr 3 (by decide) (@blockU256Args_entry m₁ a hent1) hAgree1
  have hb2 := limbsFrom_congr 3 (by decide) (@parentU256Args_entry m₁ a hent1) hAgree2
  have hfilt : nonStackImageFilter e₁ = nonStackImageFilter e₂ :=
    nonStackImageFilter_eq e₁ e₂ hpub.1 hpub.2.1 hpub.2.2.2.1 hpub.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change dataBytes e₁ false evs₁ = dataBytes e₂ false evs₂
    rw [hR1, hR2, hfilt, hb1.1, hb2.1]
  · change dataBytes e₁ true evs₁ = dataBytes e₂ true evs₂
    rw [hW1, hW2, hfilt]
  · change calls e₁ evs₁ = calls e₂ evs₂; rw [hC1, hC2]
  · rfl
  · change evs₁.length = evs₂.length; rw [hL1, hL2, hb1.2, hb2.2]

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
      simp; rw [show base + (i' + 1) = (base + 1) + i' by omega]
      exact ih (base + 1) i' (by simp at hi; omega)

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : base ≠ k := by simp at hk; omega
    simp [hne]; exact ih (base + 1) (by simp at hk; omega)

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by simp [hi]

private def wBase : Addr := 0x80000000#64
private def wC1Base : Addr := 0x80000100#64
private def wHi1 : BitVec 20 := 0#20
private def wLo1 : BitVec 12 := 0x0ec#12
private def wHi2 : BitVec 20 := 0#20
private def wLo2 : BitVec 12 := 0x0d2#12
private def wRa : Addr := 0x80000400#64
private def wSp : Addr := 0x80002000#64
private def wArgs : Args := ⟨0x80003000, 0x80004000, 0x80005000, 0x80006000⟩

private def wCanRead : Addr → Nat → Bool
  | p, 1 =>
      (0x80000000 ≤ p.toNat ∧ p.toNat < 0x8000004c) ||
      (0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000128) ||
      (0x80001fc0 ≤ p.toNat ∧ p.toNat < 0x80002000) ||
      (0x80003000 ≤ p.toNat ∧ p.toNat < 0x80003060) ||
      (0x80004000 ≤ p.toNat ∧ p.toNat < 0x80004060) ||
      (0x80005000 ≤ p.toNat ∧ p.toNat < 0x80005788) ||
      (0x80006000 ≤ p.toNat ∧ p.toNat < 0x80006008)
  | _, _ => false

private def wCanWrite : Addr → Nat → Bool
  | p, 1 =>
      (0x80001fc0 ≤ p.toNat ∧ p.toNat < 0x80002000) ||
      (0x80006000 ≤ p.toNat ∧ p.toNat < 0x80006008)
  | _, _ => false

private def wCallerBytes : List (BitVec 8) :=
  (List.range 74).map (linkedByte wHi1 wLo1 wHi2 wLo2)

private def wC1Bytes : List (BitVec 8) :=
  (List.range 40).map Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte

private theorem wCallerBytes_length : wCallerBytes.length = 74 := by simp [wCallerBytes]
private theorem wC1Bytes_length : wC1Bytes.length = 40 := by simp [wC1Bytes]

private def wMem : Lantern.Reference.Memory := fun p =>
  if _h0 : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x8000004a then
    linkedByte wHi1 wLo1 wHi2 wLo2 (p.toNat - 0x80000000)
  else if _h1 : 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000128 then
    Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte (p.toNat - 0x80000100)
  else 0#8

private def wSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillBytes (fillZeros ∅ 0x80000000 0x6008) 0x80000000 wCallerBytes) 0x80000100 wC1Bytes

private def wCpu : CPU :=
  { pc := wBase
    regs := fun r =>
      if r = 1#5 then wRa
      else if r = 2#5 then wSp
      else if r = 10#5 then addr wArgs.block
      else if r = 11#5 then addr wArgs.parent
      else if r = 12#5 then addr wArgs.config
      else if r = 13#5 then addr wArgs.out
      else 0#64
    mem := wMem }

private def wSail : SailMachine := scalarStateInit wCpu.pc wCpu.regs wSailMem

private theorem wC1Bytes_getElem (i : Nat) (hi : i < 40) :
    wC1Bytes[i]'(by rw [wC1Bytes_length]; exact hi) = Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte i := by
  change ((List.range 40).map Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte)[i]'(by simp; exact hi) = _
  rw [List.getElem_map, List.getElem_range]

private theorem wCallerBytes_getElem (i : Nat) (hi : i < 74) :
    wCallerBytes[i]'(by rw [wCallerBytes_length]; exact hi) = linkedByte wHi1 wLo1 wHi2 wLo2 i := by
  change ((List.range 74).map (linkedByte wHi1 wLo1 wHi2 wLo2))[i]'(by simp; exact hi) = _
  rw [List.getElem_map, List.getElem_range]

private theorem wAgrees : StateAgrees wCanRead wSail wCpu := by
  refine ⟨scalarStateInit_regsAgree wCpu wSailMem, ?_⟩
  intro p hp
  have hwin : 0x80000000 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80006008 := by
    unfold wCanRead at hp; simp only [Bool.or_eq_true, decide_eq_true_eq] at hp; omega
  change wSailMem.get? p.toNat = some (wMem p)
  dsimp only [wSailMem]
  by_cases h1 : 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000128
  · have hlen : p.toNat - 0x80000100 < wC1Bytes.length := by rw [wC1Bytes_length]; omega
    have hit := fillBytes_get?_hit (fillBytes (fillZeros ∅ 0x80000000 0x6008) 0x80000000 wCallerBytes)
      0x80000100 wC1Bytes (p.toNat - 0x80000100) hlen
    rw [show 0x80000100 + (p.toNat - 0x80000100) = p.toNat by omega] at hit
    rw [hit]
    have h0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x8000004a) := by omega
    have hwm' : wMem p = Lantern.Proofs.RISCV64.lantern_u256_lo.linkedByte (p.toNat - 0x80000100) := by
      simp only [wMem, h0, h1, and_self, ↓reduceDIte]
    rw [hwm', wC1Bytes_getElem (p.toNat - 0x80000100) (by omega)]
  · rw [fillBytes_get?_miss _ 0x80000100 wC1Bytes p.toNat (by rw [wC1Bytes_length]; omega)]
    by_cases h0 : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x8000004a
    · have hlen : p.toNat - 0x80000000 < wCallerBytes.length := by rw [wCallerBytes_length]; omega
      have hit := fillBytes_get?_hit (fillZeros ∅ 0x80000000 0x6008) 0x80000000 wCallerBytes (p.toNat - 0x80000000) hlen
      rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hit
      rw [hit]
      have hwm' : wMem p = linkedByte wHi1 wLo1 wHi2 wLo2 (p.toNat - 0x80000000) := by
        simp only [wMem, h0, and_self, ↓reduceDIte]
      rw [hwm', wCallerBytes_getElem (p.toNat - 0x80000000) (by omega)]
    · rw [fillBytes_get?_miss _ 0x80000000 wCallerBytes p.toNat (by rw [wCallerBytes_length]; omega)]
      rw [fillZeros_get? ∅ 0x80000000 0x6008 p.toNat (by omega)]
      have hwm' : wMem p = 0#8 := by simp only [wMem, h0, h1, ↓reduceDIte]
      rw [hwm']

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let wPlacedProp : Prop := RAMWindow wBase 76 ∧ wBase.toNat % 4 = 0 ∧
    wCanRead (wBase + 74#64) 1 = true ∧ wCanRead (wBase + 75#64) 1 = true ∧
    ∀ i < bytes0.size, wCpu.mem (wBase + BitVec.ofNat 64 i) = linkedByte wHi1 wLo1 wHi2 wLo2 i
  let wImgReadProp : Prop := ∀ p, Within wBase.toNat bytes0.size p → wCanRead p 1 = true
  let e : Env :=
    { sail := wSail
      cpu := wCpu
      base := wBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 64
      calleeName := fun a => if a = wC1Base then "lantern_u256_lo" else ""
      view := StateAgrees wCanRead wSail wCpu
      board := ScalarBoard wSail
      placed := wPlacedProp
      imageRead := wImgReadProp
      canRead := wCanRead
      canWrite := wCanWrite
      execRun := SailDWalk wCanRead 0 }
  refine ⟨e, wMem, wArgs, ?_, ⟨?_, ?_⟩⟩
  · unfold spec IsValidTerminalPowBlock.spec IsValidTerminalPowBlock.entry Fits powBlockBytes configSize Apart wArgs
    decide
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl,
      wC1Base, wHi1, wLo1, wHi2, wLo2, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; dsimp only [e] at hp; unfold wCanRead at hp
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
      unfold RAMWindow; omega
    · dsimp only [e]; decide
    · dsimp only [e]; decide
    · dsimp only [e]; decide
    · rfl
    · unfold RAMWindow; simp [wC1Base]
    · decide
    · intro p hp; unfold Within at hp; simp [wC1Base] at hp
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [e]; unfold wCanRead; simp only [Bool.or_eq_true, decide_eq_true_eq]
        left; left; left; left; left; right; exact hp
      · dsimp only [e]; unfold stack; simp [wCpu, wSp, CPU.reg]; omega
      · dsimp only [e]; unfold image Within; rw [bytes0_size]; simp [wBase]; omega
      · dsimp only [e]; unfold wCanWrite; simp [Bool.or_eq_true]; omega
    · intro i hi
      dsimp only [e, wCpu]
      have h0 : ¬(0x80000000 ≤ (wC1Base + BitVec.ofNat 64 i).toNat ∧
          (wC1Base + BitVec.ofNat 64 i).toNat < 0x8000004a) := by
        have : CalleeBytes.size = 40 := by decide
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show wC1Base.toNat = 0x80000100 from rfl,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80000100 + i < 2 ^ 64)]
        omega
      have h1 : 0x80000100 ≤ (wC1Base + BitVec.ofNat 64 i).toNat ∧
          (wC1Base + BitVec.ofNat 64 i).toNat < 0x80000128 := by
        have : CalleeBytes.size = 40 := by decide
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show wC1Base.toNat = 0x80000100 from rfl,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80000100 + i < 2 ^ 64)]
        omega
      have hsub : (wC1Base + BitVec.ofNat 64 i).toNat - 0x80000100 = i := by
        have : CalleeBytes.size = 40 := by decide
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show wC1Base.toNat = 0x80000100 from rfl,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80000100 + i < 2 ^ 64)]
        omega
      simp only [wMem, h0, h1, and_self, ↓reduceDIte, hsub]
  · refine
      { placed := by
          refine ⟨by unfold RAMWindow; simp [wBase], by decide, by decide, by decide, fun i hi => ?_⟩
          dsimp only [e, wCpu]
          have h0 : 0x80000000 ≤ (wBase + BitVec.ofNat 64 i).toNat ∧
              (wBase + BitVec.ofNat 64 i).toNat < 0x8000004a := by
            rw [bytes0_size] at hi
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, show wBase.toNat = 0x80000000 from rfl,
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80000000 + i < 2 ^ 64)]
            omega
          have hsub : (wBase + BitVec.ofNat 64 i).toNat - 0x80000000 = i := by
            rw [bytes0_size] at hi
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, show wBase.toNat = 0x80000000 from rfl,
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80000000 + i < 2 ^ 64)]
            omega
          simp only [wMem, h0, and_self, ↓reduceDIte, hsub]
        board := scalarStateInit_board wCpu.pc wCpu.regs wSailMem
        view := wAgrees
        imageRead := fun p hp => by
          unfold Within at hp; rw [bytes0_size] at hp
          unfold wCanRead; simp only [Bool.or_eq_true, decide_eq_true_eq]
          left; left; left; left; left; left
          have hb : wBase.toNat = 0x80000000 := rfl; rw [hb] at hp; omega
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | 2 => decide +revert
          | 3 => decide +revert
          | _ + 4 => simp [argsList] at hi; omega
        argFit := by decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := fun p hp => by
          change stack e p at hp
          dsimp only [e] at hp
          unfold stack at hp; simp [wCpu, wSp, CPU.reg] at hp
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [e]; unfold image Within; rw [bytes0_size]; simp [wBase]; omega
          · unfold spec IsValidTerminalPowBlock.spec IsValidTerminalPowBlock.readable Within
            simp [wArgs, powBlockBytes, configSize]; omega
          · unfold spec IsValidTerminalPowBlock.spec IsValidTerminalPowBlock.writable Within
            simp [wArgs]; omega
        dataApart := fun p hp => by
          unfold spec IsValidTerminalPowBlock.spec IsValidTerminalPowBlock.writable Within at hp
          simp [wArgs] at hp
          dsimp only [e]; unfold image Within; rw [bytes0_size]; simp [wBase]; omega
        stackPerm := fun p hp => by
          change stack e p at hp
          dsimp only [e] at hp
          unfold stack at hp; simp [wCpu, wSp, CPU.reg] at hp
          constructor
          · dsimp only [e]; unfold wCanRead; simp only [Bool.or_eq_true, decide_eq_true_eq]
            left; left; left; left; right; exact hp
          · dsimp only [e]; unfold wCanWrite; simp only [Bool.or_eq_true, decide_eq_true_eq]
            left; exact hp
        readPerm := fun p hp => by
          unfold spec IsValidTerminalPowBlock.spec IsValidTerminalPowBlock.readable Within at hp
          simp [wArgs, powBlockBytes, configSize] at hp
          dsimp only [e]; unfold wCanRead; simp only [Bool.or_eq_true, decide_eq_true_eq]
          rcases hp with h | h | h
          · left; left; left; right; exact h
          · left; left; right; exact h
          · left; right; exact h
        writePerm := fun p hp => by
          unfold spec IsValidTerminalPowBlock.spec IsValidTerminalPowBlock.writable Within at hp
          simp [wArgs] at hp
          constructor
          · dsimp only [e]; unfold wCanRead; simp only [Bool.or_eq_true, decide_eq_true_eq]
            right; exact hp
          · dsimp only [e]; unfold wCanWrite; simp only [Bool.or_eq_true, decide_eq_true_eq]
            right; exact hp }

end Witness

end Lantern.Proofs.RISCV64.lantern_is_valid_terminal_pow_block

namespace Lantern.RISCV64.lantern_is_valid_terminal_pow_block

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsValidTerminalPowBlock.Args :=
  Lantern.Proofs.RISCV64.lantern_is_valid_terminal_pow_block.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.IsValidTerminalPowBlock.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_is_valid_terminal_pow_block.stepBound

theorem equal :
    Lantern.Reference.IsValidTerminalPowBlock.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_is_valid_terminal_pow_block.equal

theorem publicTrace :
    Lantern.Reference.IsValidTerminalPowBlock.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_is_valid_terminal_pow_block.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.IsValidTerminalPowBlock.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_is_valid_terminal_pow_block.nonVacuity

end Lantern.RISCV64.lantern_is_valid_terminal_pow_block
