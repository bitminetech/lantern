import LanternReference.HasEth1WithdrawalCredential
import LanternReference.IsCompoundingWithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternReference.HasExecutionWithdrawalCredential
import LanternReference.GetMaxEffectiveBalance
import LanternReference.IsPartiallyWithdrawableValidator
import LanternModels.ARM64.lantern_has_eth1_withdrawal_credentialImage
import LanternModels.ARM64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.ARM64.lantern_has_compounding_withdrawal_credentialImage
import LanternModels.ARM64.lantern_has_execution_withdrawal_credentialImage
import LanternModels.ARM64.lantern_get_max_effective_balanceImage
import LanternModels.ARM64.lantern_is_partially_withdrawable_validatorImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_has_eth1_withdrawal_credential.Equal
import LanternProofs.ARM64.lantern_get_max_effective_balance.Equal
import LanternProofs.ARM64.lantern_has_execution_withdrawal_credential.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_is_partially_withdrawable_validator` (`<fork>.o`, capella..gloas × 2 presets).

Covers both built-code images:
- `words0` (100B, capella..deneb): calls `lantern_has_eth1_withdrawal_credential` and uses `MAX_EFFECTIVE_BALANCE`.
- `words1` (92B, electra..gloas): calls `lantern_get_max_effective_balance` and
  `lantern_has_execution_withdrawal_credential`.
-/
namespace Lantern.Proofs.ARM64.lantern_is_partially_withdrawable_validator

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_partially_withdrawable_validator
open Lantern.Reference
open Lantern.Reference.IsPartiallyWithdrawableValidator
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.IsPartiallyWithdrawableValidator.spec

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if 5 ≤ a.fork.number then
    if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 72 else 83
  else 31

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def linkedWords0 (base c1Base : BitVec 64) : List (BitVec 32) :=
  [words0[0], words0[1], words0[2], words0[3], words0[4], words0[5], words0[6], words0[7],
   words0[8], words0[9],
   blWord (callImm (base + 40#64) c1Base),
   words0[11], words0[12], words0[13], words0[14], words0[15], words0[16], words0[17],
   words0[18], words0[19], words0[20], words0[21], words0[22], words0[23], words0[24]]

def linkedWords1 (base gmbBase execBase : BitVec 64) : List (BitVec 32) :=
  [words1[0], words1[1], words1[2], words1[3], words1[4],
   blWord (callImm (base + 20#64) gmbBase),
   words1[6], words1[7],
   blWord (callImm (base + 32#64) execBase),
   words1[9], words1[10], words1[11], words1[12], words1[13], words1[14], words1[15],
   words1[16], words1[17], words1[18], words1[19], words1[20], words1[21], words1[22]]

def HasImage0 (e : Contract.Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ c1Base : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords0 e.base c1Base) ∧
    CallReach (e.base + 40#64) c1Base ∧
    e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential" ∧
    (Arm64.Program.ofWords c1Base
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList).CodeLoaded e.state.mem ∧
    (∀ p, Within c1Base.toNat
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size p → ¬stack e p)

def HasImage1 (e : Contract.Env) : Prop :=
  e.textBytes = bytes1.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ gmbBase execBase c1Base c2Base c3Base : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords1 e.base gmbBase execBase) ∧
    CallReach (e.base + 20#64) gmbBase ∧
    CallReach (e.base + 32#64) execBase ∧
    CallReach (gmbBase + 16#64) c2Base ∧
    CallReach (execBase + 16#64) c1Base ∧
    CallReach (execBase + 32#64) c2Base ∧
    CallReach (c2Base + 12#64) c3Base ∧
    e.calleeName gmbBase = "lantern_get_max_effective_balance" ∧
    e.calleeName execBase = "lantern_has_execution_withdrawal_credential" ∧
    e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential" ∧
    e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential" ∧
    e.calleeName c3Base = "lantern_is_compounding_withdrawal_credential" ∧
    (Arm64.Program.ofWords gmbBase
      (Lantern.Proofs.ARM64.lantern_get_max_effective_balance.linkedWords gmbBase c2Base)).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords execBase
      (Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.linkedWords execBase c1Base c2Base)).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c1Base
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c3Base
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded e.state.mem ∧
    (∀ p, Within gmbBase.toNat
      Lantern.Models.ARM64.lantern_get_max_effective_balance.bytes0.size p → ¬stack e p) ∧
    (∀ p, Within execBase.toNat
      Lantern.Models.ARM64.lantern_has_execution_withdrawal_credential.bytes0.size p → ¬stack e p) ∧
    (∀ p, Within c1Base.toNat
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size p → ¬stack e p) ∧
    (∀ p, Within c2Base.toNat
      Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size p → ¬stack e p) ∧
    (∀ p, Within c3Base.toNat
      Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size p → ¬stack e p)

def HasImage (e : Contract.Env) (v : Variant) : Prop :=
  (v.imageIdx = 0 ∧ HasImage0 e) ∨ (v.imageIdx = 1 ∧ HasImage1 e)

def fixEnv (e : Contract.Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Contract.Env) (p : Preset) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

/-! ### Instructions and Decodes -/

private def ip0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-64#64))
private def ip1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def ip2 : Arm64.Instr := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
private def ip3 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset .sp 32#64)

private def i0_4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 9#5) 0x4000#16 0
private def i0_5 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 9#5) 0x7359#16 16
private def i0_6 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 9#5) 0x7#16 32
private def i0_7 : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset .sp 40#64)
private def i0_8 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 16#64)
private def i0_9 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 48#12 false

private def i1_4 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 40#12 false
private def i1_6 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 16#64)
private def i1_7 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 48#12 false

private def it0 : Arm64.Instr := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
private def it1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset .sp 48#64)
private def it2 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset .sp 40#64)
private def it3 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 0#5) 80#64)
private def it4 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 11#5) (.gpr 10#5) .LSL 0
private def it5 : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 9#5) (.gpr 9#5) .xzr .EQ
private def it6 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 1#5) 0#64)
private def it7 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 11#5) (.gpr 10#5) .LSL 0
private def it8 : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 9#5) (.gpr 9#5) .xzr .HI
private def it9 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset .sp 32#64)
private def it10 : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 2#5) 0#64)
private def it11 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def it12 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 64#64)
private def it13 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0_0 : decode words0[0] = some ip0 := by decide
private theorem dec0_1 : decode words0[1] = some ip1 := by decide
private theorem dec0_2 : decode words0[2] = some ip2 := by decide
private theorem dec0_3 : decode words0[3] = some ip3 := by decide
private theorem dec0_4 : decode words0[4] = some i0_4 := by decide
private theorem dec0_5 : decode words0[5] = some i0_5 := by decide
private theorem dec0_6 : decode words0[6] = some i0_6 := by decide
private theorem dec0_7 : decode words0[7] = some i0_7 := by decide
private theorem dec0_8 : decode words0[8] = some i0_8 := by decide
private theorem dec0_9 : decode words0[9] = some i0_9 := by decide
private theorem dec0_11 : decode words0[11] = some it0 := by decide
private theorem dec0_12 : decode words0[12] = some it1 := by decide
private theorem dec0_13 : decode words0[13] = some it2 := by decide
private theorem dec0_14 : decode words0[14] = some it3 := by decide
private theorem dec0_15 : decode words0[15] = some it4 := by decide
private theorem dec0_16 : decode words0[16] = some it5 := by decide
private theorem dec0_17 : decode words0[17] = some it6 := by decide
private theorem dec0_18 : decode words0[18] = some it7 := by decide
private theorem dec0_19 : decode words0[19] = some it8 := by decide
private theorem dec0_20 : decode words0[20] = some it9 := by decide
private theorem dec0_21 : decode words0[21] = some it10 := by decide
private theorem dec0_22 : decode words0[22] = some it11 := by decide
private theorem dec0_23 : decode words0[23] = some it12 := by decide
private theorem dec0_24 : decode words0[24] = some it13 := by decide

private theorem dec1_0 : decode words1[0] = some ip0 := by decide
private theorem dec1_1 : decode words1[1] = some ip1 := by decide
private theorem dec1_2 : decode words1[2] = some ip2 := by decide
private theorem dec1_3 : decode words1[3] = some ip3 := by decide
private theorem dec1_4 : decode words1[4] = some i1_4 := by decide
private theorem dec1_6 : decode words1[6] = some i1_6 := by decide
private theorem dec1_7 : decode words1[7] = some i1_7 := by decide
private theorem dec1_9 : decode words1[9] = some it0 := by decide
private theorem dec1_10 : decode words1[10] = some it1 := by decide
private theorem dec1_11 : decode words1[11] = some it2 := by decide
private theorem dec1_12 : decode words1[12] = some it3 := by decide
private theorem dec1_13 : decode words1[13] = some it4 := by decide
private theorem dec1_14 : decode words1[14] = some it5 := by decide
private theorem dec1_15 : decode words1[15] = some it6 := by decide
private theorem dec1_16 : decode words1[16] = some it7 := by decide
private theorem dec1_17 : decode words1[17] = some it8 := by decide
private theorem dec1_18 : decode words1[18] = some it9 := by decide
private theorem dec1_19 : decode words1[19] = some it10 := by decide
private theorem dec1_20 : decode words1[20] = some it11 := by decide
private theorem dec1_21 : decode words1[21] = some it12 := by decide
private theorem dec1_22 : decode words1[22] = some it13 := by decide

/-! ### BitVec, Memory, Flag, and `bl` Helpers -/

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem blWord_top (imm : BitVec 26) :
    blWord imm &&& 0xfc000000#32 = 0x94000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [blWord, BitVec.getLsbD_and, BitVec.getLsbD_append]
  have hsplit : k < 26 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  rcases hsplit with hlt | rfl | rfl | rfl | rfl | rfl | rfl
  · have hf : (0xfc000000#32 : BitVec 32).getLsbD k = false := by
      revert hlt; revert k; decide
    have hf2 : (0x94000000#32 : BitVec 32).getLsbD k = false := by
      revert hlt; revert k; decide
    rw [hf, hf2, Bool.and_false]
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide

private theorem blWord_mask_ne (imm : BitVec 26) (mask val : BitVec 32)
    (h : ((0x94000000#32 &&& (mask &&& 0xfc000000#32)) == (val &&& (mask &&& 0xfc000000#32))) = false) :
    (blWord imm &&& mask == val) = false := by
  apply Bool.eq_false_iff.mpr
  intro heq
  have h1 := congrArg (· &&& (mask &&& 0xfc000000#32)) (beq_iff_eq.mp heq)
  have h2 : (blWord imm &&& mask) &&& (mask &&& 0xfc000000#32) =
      (blWord imm &&& 0xfc000000#32) &&& (mask &&& 0xfc000000#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro k _
    simp [BitVec.getLsbD_and, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  rw [h2, blWord_top] at h1
  exact Bool.false_ne_true (h.symm.trans (beq_iff_eq.mpr h1))

private theorem decode_blWord (imm : BitVec 26) :
    decode (blWord imm) = some (.bl ((imm.signExtend 64) <<< 2)) := by
  have hget31 : (blWord imm).getLsbD 31 = true := by
    simp only [blWord, BitVec.getLsbD_append]
    rw [ite_eq_right (fun h => absurd h (by omega))]
    decide
  have hextr : (blWord imm).extractLsb' 0 26 = imm := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [blWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hk]
  have htop : (blWord imm &&& 0x7c000000#32 == 0x14000000#32) = true := by
    apply beq_iff_eq.mpr
    have h1 := congrArg (· &&& 0x7c000000#32) (blWord_top imm)
    have h2 : (blWord imm &&& 0xfc000000#32) &&& 0x7c000000#32 = blWord imm &&& 0x7c000000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and]
      have hmask : ∀ j : Nat, j < 32 →
          ((0xfc000000#32 : BitVec 32).getLsbD j && (0x7c000000#32 : BitVec 32).getLsbD j) =
            (0x7c000000#32 : BitVec 32).getLsbD j := by decide
      rw [Bool.and_assoc, hmask k hk]
    rw [h2] at h1
    exact h1.trans (by decide)
  have h6 := blWord_mask_ne imm 0xffffffff#32 0xd503201f#32 (by decide)
  have h11 := blWord_mask_ne imm 0xffe0001f#32 0xd4000001#32 (by decide)
  have h12 := blWord_mask_ne imm 0xffe0001f#32 0xd4200000#32 (by decide)
  have h13 := blWord_mask_ne imm 0xfffff01f#32 0xd503201f#32 (by decide)
  have h14 : (blWord imm &&& 0xffff0000#32 == 0#32 && blWord imm != 0#32) = false := by
    rw [blWord_mask_ne imm 0xffff0000#32 0#32 (by decide), Bool.false_and]
  have h15 := blWord_mask_ne imm 0xffffffe0#32 0xd50b7420#32 (by decide)
  have h16 := blWord_mask_ne imm 0x1f000000#32 0x10000000#32 (by decide)
  have h17 := blWord_mask_ne imm 0x1f800000#32 0x11000000#32 (by decide)
  have h18 := blWord_mask_ne imm 0x1f800000#32 0x12000000#32 (by decide)
  have h19 := blWord_mask_ne imm 0x1f800000#32 0x12800000#32 (by decide)
  have h20 := blWord_mask_ne imm 0x1f800000#32 0x13000000#32 (by decide)
  have h21 := blWord_mask_ne imm 0x7f800000#32 0x13800000#32 (by decide)
  have h00 : (blWord imm == 0xd503201f#32) = false := by
    apply Bool.eq_false_iff.mpr; intro heq
    have h0' := congrArg (· &&& 0xffffffff#32) (beq_iff_eq.mp heq)
    have : (blWord imm &&& 0xffffffff#32 == 0xd503201f#32) = true := beq_iff_eq.mpr (by simpa using h0')
    rw [h6] at this; exact Bool.false_ne_true this
  unfold decode
  simp only [htop, h00, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, Bool.false_eq_true, ↓reduceIte, hget31, hextr]

private theorem call_target_of_reach (pc tgt : BitVec 64) (h : CallReach pc tgt) :
    pc + ((callImm pc tgt).signExtend 64 <<< 2) = tgt := by
  have h1 : BitVec.signExtend 64 (callImm pc tgt) <<< 2 = tgt - pc := h
  rw [h1]
  bv_omega

private theorem fetchMem_ofWords_eq (base1 base2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords base1 w1).fetchMem m pc =
      (Arm64.Program.ofWords base2 w2).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

private theorem dwalk_compose_call {base1 base2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mkEv : Arm64.Instr → Arm64.State → Event} {f_final : Arm64.State} {evs_after : List Event} :
    ∀ {d : Nat} {s t : Arm64.State} {evs : List Event} {k : Nat},
      1 ≤ k →
      DWalk (Arm64.Program.ofWords base1 w1) mkEv d s t evs →
      DWalk (Arm64.Program.ofWords base2 w2) mkEv (k - 1) t f_final evs_after →
      DWalk (Arm64.Program.ofWords base2 w2) mkEv (d + k) s f_final (evs ++ evs_after)
  | _, s, _, _, k, hk, .last hrun hfetch hisret _, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    dsimp only [List.singleton_append]
    refine .step hrun hfetch2 (fun h => by omega) ?_
    rw [depthAfter_ret (0 + k) hisret, heval]
    simpa [Nat.zero_add] using hafter
  | d, s, t, _, k, hk, .step hrun hfetch hinner hrest, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    dsimp only [List.cons_append]
    refine .step hrun hfetch2 (fun h => by omega) ?_
    rw [depthAfter_shift _ d k hinner, heval]
    exact dwalk_compose_call hk hrest hafter

private theorem addWithCarry64_sub_ps (x y : BitVec 64) :
    let ps := (AddWithCarry64 x (~~~ y) true).2
    ps.z = decide (x.toNat = y.toNat) ∧
    (ps.c && !ps.z) = decide (y.toNat < x.toNat) := by
  dsimp only [AddWithCarry64]
  simp only [↓reduceIte, BitVec.zeroExtend, BitVec.truncate]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have husum :
      (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_not]
    simp only [BitVec.toNat_ofNat]
    omega
  have hres :
      (BitVec.setWidth 64 (1#65 + ((~~~y).setWidth 65 + x.setWidth 65))).toNat =
        (2 ^ 64 + x.toNat - y.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_setWidth, husum]
  have hz :
      (BitVec.setWidth 64 (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)) == 0#64) =
        decide (x.toNat = y.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h0
      have h0n := congrArg BitVec.toNat h0
      rw [hres] at h0n
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h0n
      omega
    · intro hxy
      apply BitVec.eq_of_toNat_eq
      rw [hres]
      simp [hxy]
  have hc :
      (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat) := by
    rw [BitVec.msb_eq_decide, husum]
    change decide (2 ^ 64 ≤ 2 ^ 64 + x.toNat - y.toNat) = decide (y.toNat ≤ x.toNat)
    by_cases hle : y.toNat ≤ x.toNat <;> simp [hle] <;> omega
  constructor
  · exact hz
  · rw [hz, hc]
    by_cases hlt : y.toNat < x.toNat
    · have hle : y.toNat ≤ x.toNat := Nat.le_of_lt hlt
      have hne : x.toNat ≠ y.toNat := by omega
      simp [hlt, hle, hne]
    · by_cases hle : y.toNat ≤ x.toNat
      · have heq : x.toNat = y.toNat := by omega
        simp [heq]
      · simp [hlt, hle]

private theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false)
    (a : BitVec 64) (n : Nat) :
    m1.canRead a n = true → m2.canRead a n = true := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k
    induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  have hallL : ∀ (base : BitVec 64) (k : Nat),
      m1.allNoLazyFree base k = true → m2.allNoLazyFree base k = true := by
    intro base k h1
    induction k generalizing base with
    | zero => rfl
    | succ k ih =>
      simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
      exact ⟨hl base h1.1, ih (base + 1#64) h1.2⟩
  intro h1
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h1 ⊢
  exact ⟨(hall _ _ _).trans h1.1, hallL a n h1.2⟩

private theorem canWrite_of_perm_eq {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p) (a : BitVec 64) (n : Nat) :
    m2.canWrite a n = m1.canWrite a n := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k
    induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  simp [Arm64.Memory.canWrite, hall]

private theorem codeLoaded_of_mem_eq {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (h : prog.CodeLoaded m1)
    (hr : ∀ (i : Nat), i < prog.code.length →
      m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i))
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  rw [Arm64.Program.CodeLoaded] at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  have hpt := h.2.2 i hi
  exact ⟨(hr i hi).trans hpt.1, (hp _).trans hpt.2.1, hl _ hpt.2.2⟩

private theorem codeLoaded_perm_rx {base : BitVec 64} {words : List (BitVec 32)}
    {m : Arm64.Memory} (hload : (Arm64.Program.ofWords base words).CodeLoaded m)
    {p : BitVec 64} (hp : Within base.toNat (4 * words.length) p) :
    m.perm p = some Perm.rx := by
  rw [Arm64.Program.CodeLoaded] at hload
  obtain ⟨_, hfit, hb⟩ := hload
  have hlen : (Arm64.Program.ofWords base words).code.length = 4 * words.length :=
    ofWords_code_length base words
  unfold Within at hp
  have hj : p.toNat - base.toNat < (Arm64.Program.ofWords base words).code.length := by
    rw [hlen]; omega
  have hp_eq : p = (Arm64.Program.ofWords base words).base + BitVec.ofNat 64 (p.toNat - base.toNat) := by
    apply BitVec.eq_of_toNat_eq
    change p.toNat = (base + BitVec.ofNat 64 (p.toNat - base.toNat)).toNat
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt := p.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hp_eq]
  exact (hb (p.toNat - base.toNat) hj).2.1

private theorem read8_write8_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8]

private theorem read8_write8_ne (m : Arm64.Memory) {a p : BitVec 64} (v : BitVec 8) (hne : p ≠ a) :
    (m.write8 a v).read8 p = m.read8 p := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8, hne]

private theorem read8_write64_outside (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 64) (p : BitVec 64)
    (h0 : p ≠ a) (h1 : p ≠ a + 1#64) (h2 : p ≠ a + 2#64) (h3 : p ≠ a + 3#64)
    (h4 : p ≠ a + 4#64) (h5 : p ≠ a + 5#64) (h6 : p ≠ a + 6#64) (h7 : p ≠ a + 7#64) :
    (m.write64 a v).read8 p = m.read8 p := by
  simp only [Arm64.Memory.write64, BitVec.add_zero]
  rw [read8_write8_ne _ _ h7, read8_write8_ne _ _ h6, read8_write8_ne _ _ h5,
    read8_write8_ne _ _ h4, read8_write8_ne _ _ h3, read8_write8_ne _ _ h2,
    read8_write8_ne _ _ h1, read8_write8_ne _ _ h0]

private theorem read8_write64_ne_of_forall (m : Arm64.Memory) (a v p : BitVec 64)
    (h : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 p = m.read8 p :=
  read8_write64_outside m a v p
    (by simpa using h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega)) (h 3 (by omega))
    (h 4 (by omega)) (h 5 (by omega)) (h 6 (by omega)) (h 7 (by omega))

private theorem read8_write64_byte (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 64)
    (j : Nat) (hj : j < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hneq : ∀ k : Nat, k < 8 → k ≠ j →
      a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k := by
    intro k hk hne heq
    have hsub : BitVec.ofNat 64 j = BitVec.ofNat 64 k := by bv_omega
    have hnat := congrArg BitVec.toNat hsub
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hnat
    exact hne hnat.symm
  simp only [Arm64.Memory.write64]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 3 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 2 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 1 (by omega) (by omega)),
        BitVec.add_zero, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 3 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 2 (by omega) (by omega)),
        read8_write8_eq]
  · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 3 (by omega) (by omega)),
        read8_write8_eq]
  · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 4 (by omega) (by omega)),
        read8_write8_eq]
  · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_eq]
  · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_eq]
  · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_eq]
  · rw [read8_write8_eq]

private theorem pack_extractLsb8 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.sub_sub]
  have hk_split : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases hk_split with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h]
  · simp [show ¬(k < 8) by omega, show k - 8 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show k - 16 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show k - 24 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show ¬(k - 24 < 8) by omega, show k - 32 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show ¬(k - 24 < 8) by omega, show ¬(k - 32 < 8) by omega, show k - 40 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show ¬(k - 24 < 8) by omega, show ¬(k - 32 < 8) by omega, show ¬(k - 40 < 8) by omega,
      show k - 48 < 8 by omega]; congr 1; omega
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
      show ¬(k - 24 < 8) by omega, show ¬(k - 32 < 8) by omega, show ¬(k - 40 < 8) by omega,
      show ¬(k - 48 < 8) by omega, show k - 56 < 8 by omega]; congr 1; omega

private theorem read64_write64 (m : Arm64.Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64
  dsimp only
  have hb (j : Nat) (hj : j < 8) := read8_write64_byte m a v j hj
  have h0 : (m.write64 a v).read8 (a + 0#64) = v.extractLsb' 0 8 := by
    simpa [BitVec.add_zero] using hb 0 (by omega)
  have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega); have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact pack_extractLsb8 v

private theorem read64_of_holdsU64 (m : Arm64.Memory) (a v : Nat)
    (hfit : Fits a 8) (hv : v < 2 ^ 64) (hu : HoldsU64 m.read8 a v) :
    m.read64 (addr a) = BitVec.ofNat 64 v := by
  have hadd (j : Nat) (hj : j < 8) : addr a + BitVec.ofNat 64 j = addr (a + j) := by
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a + j < 2 ^ 64)]
  have huv := hu.2
  simp only [u64At, readLE, byteAt, UInt8.toNat, Nat.add_assoc] at huv
  rw [show a + (1 + 1) = a + 2 from by omega,
    show a + (1 + (1 + 1)) = a + 3 from by omega,
    show a + (1 + (1 + (1 + 1))) = a + 4 from by omega,
    show a + (1 + (1 + (1 + (1 + 1)))) = a + 5 from by omega,
    show a + (1 + (1 + (1 + (1 + (1 + 1))))) = a + 6 from by omega,
    show a + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))) = a + 7 from by omega] at huv
  have hb (k : Nat) : (m.read8 (addr (a + k))).toNat < 256 := (m.read8 _).isLt
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  have hb4 := hb 4; have hb5 := hb 5; have hb6 := hb 6; have hb7 := hb 7
  have hbyte (k : Nat) (hk : (m.read8 (addr (a + k))).toNat = (v / 2 ^ (8 * k)) % 256) :
      m.read8 (addr (a + k)) = (BitVec.ofNat 64 v).extractLsb' (8 * k) 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [hk, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
      Nat.shiftRight_eq_div_pow, show (2 ^ 8 : Nat) = 256 from rfl]
  have h0' : (m.read8 (addr a)).toNat = (m.read8 (addr (a + 0))).toNat := by simp
  have h0 : m.read8 (addr a + 0#64) = (BitVec.ofNat 64 v).extractLsb' 0 8 := by
    rw [hadd 0 (by omega)]; exact hbyte 0 (by rw [← h0'] at hb0; simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]; omega)
  have h1 : m.read8 (addr a + 1#64) = (BitVec.ofNat 64 v).extractLsb' 8 8 := by
    rw [hadd 1 (by omega)]; exact hbyte 1 (by simp only [show 2 ^ (8 * 1) = 256 from rfl]; omega)
  have h2 : m.read8 (addr a + 2#64) = (BitVec.ofNat 64 v).extractLsb' 16 8 := by
    rw [hadd 2 (by omega)]; exact hbyte 2 (by simp only [show 2 ^ (8 * 2) = 65536 from rfl]; omega)
  have h3 : m.read8 (addr a + 3#64) = (BitVec.ofNat 64 v).extractLsb' 24 8 := by
    rw [hadd 3 (by omega)]; exact hbyte 3 (by simp only [show 2 ^ (8 * 3) = 16777216 from rfl]; omega)
  have h4 : m.read8 (addr a + 4#64) = (BitVec.ofNat 64 v).extractLsb' 32 8 := by
    rw [hadd 4 (by omega)]; exact hbyte 4 (by simp only [show 2 ^ (8 * 4) = 4294967296 from rfl]; omega)
  have h5 : m.read8 (addr a + 5#64) = (BitVec.ofNat 64 v).extractLsb' 40 8 := by
    rw [hadd 5 (by omega)]; exact hbyte 5 (by simp only [show 2 ^ (8 * 5) = 1099511627776 from rfl]; omega)
  have h6 : m.read8 (addr a + 6#64) = (BitVec.ofNat 64 v).extractLsb' 48 8 := by
    rw [hadd 6 (by omega)]; exact hbyte 6 (by simp only [show 2 ^ (8 * 6) = 281474976710656 from rfl]; omega)
  have h7 : m.read8 (addr a + 7#64) = (BitVec.ofNat 64 v).extractLsb' 56 8 := by
    rw [hadd 7 (by omega)]; exact hbyte 7 (by simp only [show 2 ^ (8 * 7) = 72057594037927936 from rfl]; omega)
  unfold Arm64.Memory.read64
  dsimp only
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact pack_extractLsb8 (BitVec.ofNat 64 v)


/-! ### Generic Instruction Step Helpers -/

private theorem checkAddrSPAligned_gpr (s : Arm64.State) (i : BitVec 5) (off : BitVec 64) :
    checkAddrSPAligned s (.Offset (.gpr i) off) = true := rfl

private theorem checkAddrSPAligned_sp_off (s : Arm64.State) (off : BitVec 64)
    (h : s.spAligned = true) : checkAddrSPAligned s (.Offset .sp off) = true := h

private theorem checkAddrSPAligned_sp_pre (s : Arm64.State) (off : BitVec 64)
    (h : s.spAligned = true) : checkAddrSPAligned s (.PreIndex .sp off) = true := h

private theorem checkAddrSPAligned_sp_post (s : Arm64.State) (off : BitVec 64)
    (h : s.spAligned = true) : checkAddrSPAligned s (.PostIndex .sp off) = true := h

private theorem step_ldr_offset_gpr {prog : Arm64.Program} {s s' : Arm64.State}
    {w : RegWidth} {sz : MemWidth} {signed : Bool} {rt rn : BitVec 5} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.ldr w sz signed (.gpr rt) (.Offset (.gpr rn) off)) s)
    (hCr : s.mem.canRead (s.readReg64 (.gpr rn) + off) sz.bytes = true) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    (rt ≠ 31#5 → s'.readReg64 (.gpr rt) =
      (match w with
      | .W32 => BitVec.zeroExtend 64 (BitVec.truncate 32 (s.mem.readSized sz signed (s.readReg64 (.gpr rn) + off)))
      | .W64 => s.mem.readSized sz signed (s.readReg64 (.gpr rn) + off))) ∧
    (∀ j : BitVec 5, j ≠ rt → s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned_gpr,
    evalAddrMode, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [hCr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun hrt => ?_, fun j hj => ?_⟩
  · cases w <;> exact writeReg64_readReg64_same s rt hrt _
  · exact writeReg64_readReg64_diff s rt j _ hj

private theorem step_ldr_offset_sp {prog : Arm64.Program} {s s' : Arm64.State}
    {rt : BitVec 5} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s)
    (hSp : s.spAligned = true)
    (hCr : s.mem.canRead (s.sp + off) 8 = true) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    (rt ≠ 31#5 → s'.readReg64 (.gpr rt) = s.mem.read64 (s.sp + off)) ∧
    (∀ j : BitVec 5, j ≠ rt → s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execLdr]
  rw [checkAddrSPAligned_sp_off s off hSp]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hCr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun hrt => ?_, fun j hj => ?_⟩
  · change (s.writeReg64 (.gpr rt) (s.mem.readSized .X64 false (s.sp + off))).readReg64 (.gpr rt) =
      s.mem.read64 (s.sp + off)
    simpa [Memory.readSized] using writeReg64_readReg64_same s rt hrt (s.mem.read64 (s.sp + off))
  · exact writeReg64_readReg64_diff s rt j _ hj

private theorem step_str_offset_gpr {prog : Arm64.Program} {s s' : Arm64.State}
    {rt rn : BitVec 5} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s)
    (hCw : s.mem.canWrite (s.readReg64 (.gpr rn) + off) 8 = true) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem.write64 (s.readReg64 (.gpr rn) + off) (s.readReg64 (.gpr rt)) ∧
    s'.pstate = s.pstate ∧
    (∀ j : BitVec 5, s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned_gpr,
    evalAddrMode, MemWidth.bytes]
  simp only [hCw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_str_offset_sp {prog : Arm64.Program} {s s' : Arm64.State}
    {rt : BitVec 5} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.str .X64 (.gpr rt) (.Offset .sp off)) s)
    (hSp : s.spAligned = true)
    (hCw : s.mem.canWrite (s.sp + off) 8 = true) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt)) ∧
    s'.pstate = s.pstate ∧
    (∀ j : BitVec 5, s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execStr]
  rw [checkAddrSPAligned_sp_off s off hSp]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hCw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_stp_pre_sp {prog : Arm64.Program} {s s' : Arm64.State}
    {rt1 rt2 : BitVec 5} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.stp .W64 (.gpr rt1) (.gpr rt2) (.PreIndex .sp off)) s)
    (hSp : s.spAligned = true)
    (hCw1 : s.mem.canWrite (s.sp + off) 8 = true)
    (hCw2 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp + off ∧
    s'.mem = (s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt1))).write64
      (s.sp + off + 8#64) (s.readReg64 (.gpr rt2)) ∧
    s'.pstate = s.pstate ∧
    (∀ j : BitVec 5, s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execStp]
  rw [checkAddrSPAligned_sp_pre s off hSp]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hCw1, hCw2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_stp_offset_sp {prog : Arm64.Program} {s s' : Arm64.State}
    {rt1 rt2 : BitVec 5} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s)
    (hSp : s.spAligned = true)
    (hCw1 : s.mem.canWrite (s.sp + off) 8 = true)
    (hCw2 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = (s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt1))).write64
      (s.sp + off + 8#64) (s.readReg64 (.gpr rt2)) ∧
    s'.pstate = s.pstate ∧
    (∀ j : BitVec 5, s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execStp]
  rw [checkAddrSPAligned_sp_off s off hSp]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hCw1, hCw2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_ldp_offset_sp {prog : Arm64.Program} {s s' : Arm64.State}
    {rt1 rt2 : BitVec 5} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s)
    (hSp : s.spAligned = true)
    (hCr1 : s.mem.canRead (s.sp + off) 8 = true)
    (hCr2 : s.mem.canRead (s.sp + off + 8#64) 8 = true)
    (hne : rt1 ≠ rt2) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    (rt1 ≠ 31#5 → s'.readReg64 (.gpr rt1) = s.mem.read64 (s.sp + off)) ∧
    (rt2 ≠ 31#5 → s'.readReg64 (.gpr rt2) = s.mem.read64 (s.sp + off + 8#64)) ∧
    (∀ j : BitVec 5, j ≠ rt1 → j ≠ rt2 → s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execLdp]
  rw [checkAddrSPAligned_sp_off s off hSp]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hCr1, hCr2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun h1 => ?_, fun h2 => ?_, fun j hj1 hj2 => ?_⟩
  · change ((s.writeReg64 (.gpr rt1) (s.mem.read64 (s.sp + off))).writeReg64 (.gpr rt2)
      (s.mem.read64 (s.sp + off + 8#64))).readReg64 (.gpr rt1) = s.mem.read64 (s.sp + off)
    rw [writeReg64_readReg64_diff _ _ _ _ hne]
    exact writeReg64_readReg64_same s rt1 h1 _
  · change ((s.writeReg64 (.gpr rt1) (s.mem.read64 (s.sp + off))).writeReg64 (.gpr rt2)
      (s.mem.read64 (s.sp + off + 8#64))).readReg64 (.gpr rt2) = s.mem.read64 (s.sp + off + 8#64)
    exact writeReg64_readReg64_same _ rt2 h2 _
  · change ((s.writeReg64 (.gpr rt1) _).writeReg64 (.gpr rt2) _).readReg64 (.gpr j) =
      s.readReg64 (.gpr j)
    rw [writeReg64_readReg64_diff _ _ _ _ hj2, writeReg64_readReg64_diff _ _ _ _ hj1]

private theorem step_ldp_post_sp {prog : Arm64.Program} {s s' : Arm64.State}
    {rt1 rt2 : BitVec 5} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.PostIndex .sp off)) s)
    (hSp : s.spAligned = true)
    (hCr1 : s.mem.canRead s.sp 8 = true)
    (hCr2 : s.mem.canRead (s.sp + 8#64) 8 = true)
    (hne : rt1 ≠ rt2) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp + off ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    (rt1 ≠ 31#5 → s'.readReg64 (.gpr rt1) = s.mem.read64 s.sp) ∧
    (rt2 ≠ 31#5 → s'.readReg64 (.gpr rt2) = s.mem.read64 (s.sp + 8#64)) ∧
    (∀ j : BitVec 5, j ≠ rt1 → j ≠ rt2 → s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execLdp]
  rw [checkAddrSPAligned_sp_post s off hSp]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hCr1, hCr2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun h1 => ?_, fun h2 => ?_, fun j hj1 hj2 => ?_⟩
  · change (((s.writeReg64 .sp (s.sp + off)).writeReg64 (.gpr rt1) (s.mem.read64 s.sp)).writeReg64
      (.gpr rt2) (s.mem.read64 (s.sp + 8#64))).readReg64 (.gpr rt1) = s.mem.read64 s.sp
    rw [writeReg64_readReg64_diff _ _ _ _ hne]
    exact writeReg64_readReg64_same _ rt1 h1 _
  · change (((s.writeReg64 .sp (s.sp + off)).writeReg64 (.gpr rt1) (s.mem.read64 s.sp)).writeReg64
      (.gpr rt2) (s.mem.read64 (s.sp + 8#64))).readReg64 (.gpr rt2) = s.mem.read64 (s.sp + 8#64)
    exact writeReg64_readReg64_same _ rt2 h2 _
  · change (((s.writeReg64 .sp (s.sp + off)).writeReg64 (.gpr rt1) _).writeReg64
      (.gpr rt2) _).readReg64 (.gpr j) = s.readReg64 (.gpr j)
    rw [writeReg64_readReg64_diff _ _ _ _ hj2, writeReg64_readReg64_diff _ _ _ _ hj1]
    rfl

private theorem step_add_sp_gpr {prog : Arm64.Program} {s s' : Arm64.State}
    {rd : BitVec 5} {imm12 : BitVec 12}
    (hs' : s' = prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) .sp imm12 false) s) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    (rd ≠ 31#5 → s'.readReg64 (.gpr rd) = s.sp + BitVec.zeroExtend 64 imm12) ∧
    (∀ j : BitVec 5, j ≠ rd → s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.readReg64, Bool.false_eq_true, ↓reduceIte, State.advancePC, State.writeReg]
  rw [addWithCarry64_false_res]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun h => ?_, fun j hj => ?_⟩
  · exact writeReg64_readReg64_same s rd h _
  · exact writeReg64_readReg64_diff s rd j _ hj

private theorem step_add_gpr_gpr {prog : Arm64.Program} {s s' : Arm64.State}
    {rd rn : BitVec 5} {imm12 : BitVec 12}
    (hs' : s' = prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm12 false) s) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    (rd ≠ 31#5 → s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + BitVec.zeroExtend 64 imm12) ∧
    (∀ j : BitVec 5, j ≠ rd → s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, Bool.false_eq_true, ↓reduceIte, State.advancePC, State.writeReg]
  rw [addWithCarry64_false_res]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun h => ?_, fun j hj => ?_⟩
  · exact writeReg64_readReg64_same s rd h _
  · exact writeReg64_readReg64_diff s rd j _ hj

private theorem step_subsImm_xzr {prog : Arm64.Program} {s s' : Arm64.State}
    {w : RegWidth} {rn : BitVec 5} {imm12 : BitVec 12}
    (hs' : s' = prog.evalInst (.addSubImm w .SUBS .xzr (.gpr rn) imm12 false) s) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    (∀ j : BitVec 5, s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
  simp only [↓reduceIte, Bool.false_eq_true]
  cases evalAddSub w .SUBS (s.readReg w (.gpr rn)) (BitVec.zeroExtend 64 imm12) with
  | mk res optPs =>
    cases optPs with
    | none =>
      refine ⟨rfl, rfl, rfl, rfl, fun j => ?_⟩
      change (s.writeReg w .xzr res).readReg64 (.gpr j) = s.readReg64 (.gpr j)
      by_cases hj : j = 31#5
      · subst hj; rfl
      · cases w
        · exact writeReg64_readReg64_diff s 31#5 j (BitVec.zeroExtend 64 (BitVec.truncate 32 res)) hj
        · exact writeReg64_readReg64_diff s 31#5 j res hj
    | some ps =>
      refine ⟨rfl, rfl, rfl, rfl, fun j => ?_⟩
      change ((s.writeReg w .xzr res).setPState ps).readReg64 (.gpr j) = s.readReg64 (.gpr j)
      by_cases hj : j = 31#5
      · subst hj; rfl
      · cases w
        · exact writeReg64_readReg64_diff s 31#5 j (BitVec.zeroExtend 64 (BitVec.truncate 32 res)) hj
        · exact writeReg64_readReg64_diff s 31#5 j res hj

private theorem step_condSelect_gpr {prog : Arm64.Program} {s s' : Arm64.State}
    {op : CondSelectOp} {rd : BitVec 5} {rn rm : Reg} {cond : CondCode}
    (hs' : s' = prog.evalInst (.condSelect .W64 op (.gpr rd) rn rm cond) s) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    (rd ≠ 31#5 → s'.readReg64 (.gpr rd) =
      if ConditionHolds cond s.pstate = true then s.readReg .W64 rn
      else match op with
        | .CSEL => s.readReg .W64 rm
        | .CSINC => s.readReg .W64 rm + 1#64
        | .CSINV => ~~~(s.readReg .W64 rm)
        | .CSNEG => 0#64 - s.readReg .W64 rm) ∧
    (∀ j : BitVec 5, j ≠ rd → s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun h => ?_, fun j hj => ?_⟩
  · cases op <;> exact writeReg64_readReg64_same s rd h _
  · cases op <;> exact writeReg64_readReg64_diff s rd j _ hj

private theorem step_moveWide_gpr {prog : Arm64.Program} {s s' : Arm64.State}
    {op : MoveWideOp} {rd : BitVec 5} {imm16 : BitVec 16} {hw : Nat}
    (hs' : s' = prog.evalInst (.moveWide .W64 op (.gpr rd) imm16 hw) s) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    (rd ≠ 31#5 → s'.readReg64 (.gpr rd) =
      match op with
      | .MOVZ => BitVec.zeroExtend 64 imm16 <<< hw
      | .MOVN => ~~~(BitVec.zeroExtend 64 imm16 <<< hw)
      | .MOVK => (s.readReg64 (.gpr rd) &&& ~~~(65535#64 <<< hw)) ||| (BitVec.zeroExtend 64 imm16 <<< hw)) ∧
    (∀ j : BitVec 5, j ≠ rd → s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execMoveWide, State.advancePC, State.writeReg]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun h => ?_, fun j hj => ?_⟩
  · cases op <;> exact writeReg64_readReg64_same s rd h _
  · exact writeReg64_readReg64_diff s rd j _ hj

private theorem step_bl {prog : Arm64.Program} {s s' : Arm64.State} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.bl off) s) :
    s'.status = s.status ∧
    s'.pc = s.pc + off ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr 30#5) = s.pc + 4#64 ∧
    (∀ j : BitVec 5, j ≠ 30#5 → s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, State.setPC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun j hj => ?_⟩
  · exact writeReg64_readReg64_same s 30#5 (by decide) _
  · exact writeReg64_readReg64_diff s 30#5 j _ hj

private theorem step_ret {prog : Arm64.Program} {s s' : Arm64.State}
    (hs' : s' = prog.evalInst (.ret (.gpr 30#5)) s) :
    s'.status = s.status ∧
    s'.pc = s.readReg64 (.gpr 30#5) ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    (∀ j : BitVec 5, s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_cbnz {prog : Arm64.Program} {s s' : Arm64.State} {rt : BitVec 5} {off : BitVec 64}
    (hs' : s' = prog.evalInst (.cbz .W64 true (.gpr rt) off) s) :
    s'.status = s.status ∧
    s'.pc = (if (s.readReg64 (.gpr rt) == 0#64) = false then s.pc + off else s.pc + 4#64) ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = s.pstate ∧
    (∀ j : BitVec 5, s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, State.readReg]
  by_cases h0 : (s.readReg64 (.gpr rt) == 0#64) = true
  · simp [h0]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · simp [h0]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_subsShift_xzr {prog : Arm64.Program} {s s' : Arm64.State}
    {rn rm : BitVec 5}
    (hs' : s' = prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s) :
    s'.status = s.status ∧
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.mem = s.mem ∧
    s'.pstate = (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2 ∧
    (∀ j : BitVec 5, s'.readReg64 (.gpr j) = s.readReg64 (.gpr j)) := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg]
  simp only [↓reduceIte]
  have hsh : s.readReg64 (.gpr rm) <<< 0 = s.readReg64 (.gpr rm) := by bv_omega
  rw [hsh]
  cases h : AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true with
  | mk res ps =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun j => ?_⟩
    change ((s.writeReg64 .xzr res).setPState ps).readReg64 (.gpr j) = s.readReg64 (.gpr j)
    by_cases hj : j = 31#5
    · subst hj; rfl
    · exact writeReg64_readReg64_diff s 31#5 j res hj

private theorem spAligned_of_mod16 (sp : BitVec 64) (h : sp.toNat % 16 = 0) :
    (sp &&& 15#64 == 0#64) = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, h]; rfl

private theorem canRead8_of_stack {m : Arm64.Memory} {sp : BitVec 64} {n off : Nat}
    (_hRoom : n ≤ sp.toNat) (hOff : off + 8 ≤ n)
    (hStack : ∀ j < n, m.canRead (sp - BitVec.ofNat 64 n + BitVec.ofNat 64 j) 1 = true) :
    m.canRead (sp - BitVec.ofNat 64 n + BitVec.ofNat 64 off) 8 = true :=
  canRead8_of_canRead1 m _ fun j hj => by
    have ha : sp - BitVec.ofNat 64 n + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
        sp - BitVec.ofNat 64 n + BitVec.ofNat 64 (off + j) := by bv_omega
    rw [ha]; exact hStack (off + j) (by omega)

private theorem canWrite8_of_stack {m : Arm64.Memory} {sp : BitVec 64} {n off : Nat}
    (_hRoom : n ≤ sp.toNat) (hOff : off + 8 ≤ n)
    (hStack : ∀ j < n, m.canWrite (sp - BitVec.ofNat 64 n + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite (sp - BitVec.ofNat 64 n + BitVec.ofNat 64 off) 8 = true :=
  canWrite8_of_canWrite1 m _ fun j hj => by
    have ha : sp - BitVec.ofNat 64 n + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
        sp - BitVec.ofNat 64 n + BitVec.ofNat 64 (off + j) := by bv_omega
    rw [ha]; exact hStack (off + j) (by omega)

private theorem canRead8_of_stack0 {m : Arm64.Memory} {sp : BitVec 64} {n : Nat}
    (_hRoom : n ≤ sp.toNat) (_hn8 : 8 ≤ n)
    (hStack : ∀ j < n, m.canRead (sp - BitVec.ofNat 64 n + BitVec.ofNat 64 j) 1 = true) :
    m.canRead (sp - BitVec.ofNat 64 n) 8 = true :=
  canRead8_of_canRead1 m _ fun j hj => hStack j (by omega)

private theorem canWrite8_of_stack0 {m : Arm64.Memory} {sp : BitVec 64} {n : Nat}
    (_hRoom : n ≤ sp.toNat) (_hn8 : 8 ≤ n)
    (hStack : ∀ j < n, m.canWrite (sp - BitVec.ofNat 64 n + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite (sp - BitVec.ofNat 64 n) 8 = true :=
  canWrite8_of_canWrite1 m _ fun j hj => hStack j (by omega)

private theorem dwalk_flat {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s' t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false)
    (hcall : isCall i = false)
    (hs' : s' = prog.evalInst i s)
    (hrest : DWalk prog mkEv 0 s' t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs'
  exact dwalk_flat_step hrun hfetch hret hcall hrest

private theorem dwalk_last {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s' : Arm64.State} {i : Arm64.Instr}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = true)
    (hs' : s' = prog.evalInst i s)
    (halive : s'.status = .Running) :
    DWalk prog mkEv 0 s s' [mkEv i s] := by
  subst hs'
  exact .last hrun hfetch hret halive

private theorem dwalk_call_step {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s' t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false)
    (hcall : isCall i = true)
    (hs' : s' = prog.evalInst i s)
    (hrest : DWalk prog mkEv 1 s' t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs'
  refine .step hrun hfetch (fun h => by simp [hret] at h) ?_
  rw [depthAfter_call 0 hcall]
  exact hrest

private theorem bv_pc_step (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 (4 * k) + 4#64 = b + BitVec.ofNat 64 (4 * (k + 1)) := by
  have hk : BitVec.ofNat 64 (4 * k) + 4#64 = BitVec.ofNat 64 (4 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [BitVec.add_assoc, hk]

private theorem bv_pc_off_step (b : BitVec 64) (off k : Nat) :
    b + BitVec.ofNat 64 (off + 4 * k) + 4#64 = b + BitVec.ofNat 64 (off + 4 * (k + 1)) := by
  have hk : BitVec.ofNat 64 (off + 4 * k) + 4#64 = BitVec.ofNat 64 (off + 4 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [BitVec.add_assoc, hk]

private theorem bv_pc_add_nat (base : BitVec 64) (a b c : Nat) (h : a + b = c) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  subst h; bv_omega

private theorem bv_sp_mod16 (sp : BitVec 64) (n : Nat) (hmod : sp.toNat % 16 = 0)
    (hn16 : n % 16 = 0) (hroom : n ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  have hlt := sp.isLt
  have hnlt : n < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt]
  have h1 : (2 ^ 64 - n + sp.toNat) % 2 ^ 64 = sp.toNat - n := by omega
  rw [h1]; omega

private theorem bv_sub_ge (sp : BitVec 64) (a b : Nat) (h : a + b ≤ sp.toNat) :
    b ≤ (sp - BitVec.ofNat 64 a).toNat := by
  have hlt := sp.isLt
  have halt : a < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt halt]
  have h1 : (2 ^ 64 - a + sp.toNat) % 2 ^ 64 = sp.toNat - a := by omega
  rw [h1]; omega

private theorem bv_sub_low_le (sp low : BitVec 64) (k n : Nat)
    (h : low = sp - BitVec.ofNat 64 k) (hk : k ≤ n) (hk_lt : k < 2 ^ 64) :
    (sp - low).toNat ≤ n := by
  subst h
  have hsub : sp - (sp - BitVec.ofNat 64 k) = BitVec.ofNat 64 k := by bv_omega
  rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt]
  exact hk

private theorem bv_within_sub_off (sp : BitVec 64) (n k : Nat) (hroom : n ≤ sp.toNat) (hk : k < n) :
    Within (sp.toNat - n) n (sp - BitVec.ofNat 64 n + BitVec.ofNat 64 k) := by
  have hlt := sp.isLt
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have h1 : (2 ^ 64 - n + sp.toNat) % 2 ^ 64 = sp.toNat - n := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv_within_sub_add_off (sp : BitVec 64) (a off n : Nat) (hroom : n ≤ sp.toNat)
    (ha : a ≤ n) (hoff : off ≤ a) (hpos : 0 < a - off) :
    Within (sp.toNat - n) n (sp - BitVec.ofNat 64 a + BitVec.ofNat 64 off) := by
  have hlt := sp.isLt
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  have h1 : (2 ^ 64 - a + sp.toNat) % 2 ^ 64 = sp.toNat - a := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv_within_sub_add_off_sub (sp : BitVec 64) (a off m n : Nat) (hroom : n ≤ sp.toNat)
    (ha : a ≤ n) (hoff : off ≤ a) (hm : n - a + off < m) (_hle : m ≤ n) :
    Within (sp.toNat - n) m (sp - BitVec.ofNat 64 a + BitVec.ofNat 64 off) := by
  have hlt := sp.isLt
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  have h1 : (2 ^ 64 - a + sp.toNat) % 2 ^ 64 = sp.toNat - a := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv_not_within_sub_sub (sp p : BitVec 64) (a m w n k : Nat)
    (hns : ¬Within (sp.toNat - n) w p) (ha : a ≤ n) (hm : m ≤ a)
    (hbound : n - a + m ≤ w) (hk : k < m) (hroom : n ≤ sp.toNat)
    (heq : p = sp - BitVec.ofNat 64 a + BitVec.ofNat 64 k) : False := by
  apply hns
  subst heq
  have hlt := sp.isLt
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have h1 : (2 ^ 64 - a + sp.toNat) % 2 ^ 64 = sp.toNat - a := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv_within_sub_direct (sp : BitVec 64) (n k : Nat) (hroom : n ≤ sp.toNat)
    (hk1 : k ≤ n) (hk2 : 0 < k) :
    Within (sp.toNat - n) n (sp - BitVec.ofNat 64 k) := by
  have hlt := sp.isLt
  unfold Within
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have h1 : (2 ^ 64 - k + sp.toNat) % 2 ^ 64 = sp.toNat - k := by omega
  rw [h1]
  omega

private theorem bv_within_sub_8 (sp p : BitVec 64) (a n k : Nat)
    (hroom : n ≤ sp.toNat) (ha : a ≤ n) (ha8 : 8 ≤ a) (hk : k < 8)
    (heq : p = sp - BitVec.ofNat 64 a + BitVec.ofNat 64 k) :
    Within (sp.toNat - a) 8 p := by
  subst heq; have hlt := sp.isLt; unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have h1 : (2 ^ 64 - a + sp.toNat) % 2 ^ 64 = sp.toNat - a := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv_sub_add_cancel (sp a : BitVec 64) : sp - a + a = sp := by bv_omega

private theorem bv_not_within_sub (sp p : BitVec 64) (a m n k : Nat)
    (hns : ¬Within (sp.toNat - n) n p) (ha : a ≤ n) (hm : m ≤ a) (hk : k < m)
    (hroom : n ≤ sp.toNat) (heq : p = sp - BitVec.ofNat 64 a + BitVec.ofNat 64 k) : False := by
  apply hns
  subst heq
  have hlt := sp.isLt
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have h1 : (2 ^ 64 - a + sp.toNat) % 2 ^ 64 = sp.toNat - a := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv_disj_sub_slots (sp : BitVec 64) (a b : Nat) (hroom : a ≤ sp.toNat)
    (hb : 8 ≤ b) (hdiff : b + 8 ≤ a) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    sp - BitVec.ofNat 64 a + BitVec.ofNat 64 j ≠ sp - BitVec.ofNat 64 b + BitVec.ofNat 64 k := by
  intro heq
  have hlt := sp.isLt
  have hnat := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hnat
  have h1 : (2 ^ 64 - a + sp.toNat) % 2 ^ 64 = sp.toNat - a := by omega
  have h2 : (2 ^ 64 - b + sp.toNat) % 2 ^ 64 = sp.toNat - b := by omega
  rw [h1, h2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

private theorem bv_sub_add_eq (sp : BitVec 64) (a b c : Nat) (h : a = b + c) :
    sp - BitVec.ofNat 64 a + BitVec.ofNat 64 b = sp - BitVec.ofNat 64 c := by
  subst h; bv_omega

private theorem bv_sub_sub_eq (sp : BitVec 64) (a b : Nat) :
    sp - BitVec.ofNat 64 a - BitVec.ofNat 64 b = sp - BitVec.ofNat 64 (a + b) := by
  bv_omega

private theorem bv_sub_frame_le (sp low : BitVec 64) (a m n : Nat)
    (h : (sp - BitVec.ofNat 64 a - low).toNat ≤ m)
    (hroom : a + m ≤ sp.toNat) (hsum : a + m ≤ n) :
    (sp - low).toNat ≤ n := by
  have hlt := sp.isLt; have hlow := low.isLt
  have ha : a < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at h
  have h1 : (2 ^ 64 - a + sp.toNat) % 2 ^ 64 = sp.toNat - a := by omega
  rw [h1] at h
  have hle : low.toNat ≤ sp.toNat - a := Nat.le_of_not_gt fun hgt => by
    have : (2 ^ 64 - low.toNat + (sp.toNat - a)) % 2 ^ 64 = 2 ^ 64 - low.toNat + (sp.toNat - a) := by omega
    omega
  rw [BitVec.toNat_sub]
  have h2 : (2 ^ 64 - low.toNat + sp.toNat) % 2 ^ 64 = sp.toNat - low.toNat := by omega
  have h3 : (2 ^ 64 - low.toNat + (sp.toNat - a)) % 2 ^ 64 = sp.toNat - a - low.toNat := by omega
  rw [h2]; rw [h3] at h; omega

private theorem bv_add_neg (sp : BitVec 64) (n : Nat) (_hn : n < 2 ^ 64) :
    sp + (-BitVec.ofNat 64 n : BitVec 64) = sp - BitVec.ofNat 64 n := by bv_omega

private theorem bv_within_sub_to_big {sp : BitVec 64} {a b n m : Nat} {p : BitVec 64}
    (hroom : n ≤ sp.toNat) (ha : a ≤ n) (_hab : m ≤ a + b) (_hle : n - a + m ≤ n)
    (h1 : Within ((sp - BitVec.ofNat 64 a).toNat - b) m p) (h2 : a + b ≤ n) :
    Within (sp.toNat - n) n p := by
  have hlt := sp.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)] at h1
  have h3 : (2 ^ 64 - a + sp.toNat) % 2 ^ 64 = sp.toNat - a := by omega
  rw [h3] at h1
  unfold Within at h1 ⊢; omega

private def keepBytes (keep : BitVec 64 → Bool) (w : Bool) (evs : List Event) : List (BitVec 64) :=
  (((evs.flatMap Event.accesses).filter fun a => a.write == w).flatMap DataAccess.addresses).filter keep

private theorem keepBytes_nil (keep : BitVec 64 → Bool) (w : Bool) :
    keepBytes keep w [] = [] := rfl

private theorem keepBytes_append (keep : BitVec 64 → Bool) (w : Bool) (l1 l2 : List Event) :
    keepBytes keep w (l1 ++ l2) = keepBytes keep w l1 ++ keepBytes keep w l2 := by
  unfold keepBytes
  rw [List.flatMap_append, List.filter_append, List.flatMap_append, List.filter_append]

private theorem keepBytes_cons_empty (keep : BitVec 64 → Bool) (w : Bool) (ev : Event)
    (evs : List Event) (hempty : ev.accesses = []) :
    keepBytes keep w (ev :: evs) = keepBytes keep w evs := by
  unfold keepBytes
  rw [List.flatMap_cons, hempty, List.nil_append]

private theorem keepBytes_cons_skip (keep : BitVec 64 → Bool) (w : Bool) (ev : Event)
    (evs : List Event)
    (hskip : ∀ acc ∈ ev.accesses, acc.write = w → ∀ p ∈ acc.addresses, keep p = false) :
    keepBytes keep w (ev :: evs) = keepBytes keep w evs := by
  unfold keepBytes
  have heq :
      ((((ev :: evs).flatMap Event.accesses).filter fun a => a.write == w).flatMap
          DataAccess.addresses).filter keep =
        (((evs.flatMap Event.accesses).filter fun a => a.write == w).flatMap
          DataAccess.addresses).filter keep := by
    rw [List.flatMap_cons, List.filter_append, List.flatMap_append, List.filter_append]
    have h0 :
        (((ev.accesses.filter fun a => a.write == w).flatMap DataAccess.addresses).filter keep) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp
      rcases hp with ⟨acc, ⟨hacc, hw⟩, hpacc⟩
      rw [hskip acc hacc hw p hpacc]
      decide
    rw [h0, List.nil_append]
  exact heq

private theorem keepBytes_cons_one (keep : BitVec 64 → Bool) (w : Bool) (ev : Event)
    (evs : List Event) (acc : DataAccess) (hacc : ev.accesses = [acc]) (hw : acc.write = w) :
    keepBytes keep w (ev :: evs) = acc.addresses.filter keep ++ keepBytes keep w evs := by
  unfold keepBytes
  rw [List.flatMap_cons, hacc, List.filter_append, List.flatMap_append, List.filter_append]
  simp [hw]

private theorem keepBytes_cons_write_ne (keep : BitVec 64 → Bool) (w : Bool) (ev : Event)
    (evs : List Event) (h : ∀ acc ∈ ev.accesses, acc.write ≠ w) :
    keepBytes keep w (ev :: evs) = keepBytes keep w evs :=
  keepBytes_cons_skip keep w ev evs (fun acc ha hw => absurd hw (h acc ha))

private theorem keepBytes_cons_one_other (keep : BitVec 64 → Bool) (w : Bool) (ev : Event)
    (evs : List Event) (acc : DataAccess) (hacc : ev.accesses = [acc]) (hne : acc.write ≠ w) :
    keepBytes keep w (ev :: evs) = keepBytes keep w evs := by
  unfold keepBytes
  rw [List.flatMap_cons, hacc, List.filter_append, List.flatMap_append, List.filter_append]
  simp [hne]

private theorem calls_eq_map_targets (e : Contract.Env) (evs : List Event) :
    calls e evs = (evs.filterMap Event.target).map e.calleeName := by
  unfold calls
  induction evs with
  | nil => rfl
  | cons ev tl ih => cases h : ev.target <;> simp [h, ih]

private theorem filterMap_target_nil_of_none (evs : List Event)
    (hnone : ∀ ev ∈ evs, ev.target = none) :
    evs.filterMap Event.target = [] := by
  induction evs with
  | nil => rfl
  | cons ev tl ih =>
    have h1 := hnone ev (List.mem_cons_self ..)
    simp [h1, ih (fun y hy => hnone y (List.mem_cons_of_mem _ hy))]

private theorem filter_stack_drop {keep : BitVec 64 → Bool} {sp : BitVec 64} {n a : Nat}
    (hkeep : ∀ p, Within (sp.toNat - n) n p → keep p = false)
    (hroom : n ≤ sp.toNat) (ha : a ≤ n) (ha8 : 8 ≤ a)
    {acc : DataAccess} (haddr : acc.address = sp - BitVec.ofNat 64 a) (hbytes : acc.bytes = 8) :
    ∀ p ∈ acc.addresses, keep p = false := by
  intro p hp
  simp only [DataAccess.addresses, haddr, hbytes, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  exact hkeep _ (bv_within_sub_add_off sp a j n hroom ha (by omega) (by omega))

private theorem filter_dataAccess_single_addr (acc : DataAccess) (a : BitVec 64)
    (haddr : acc.address = a) (hbytes : acc.bytes = 1) :
    acc.addresses = [a] := by
  simp [DataAccess.addresses, haddr, hbytes]

/-! ### Callee `DWalk` Lemmas (`c1`, `c3`, `c2`, `gmb`, `exec`) -/

private abbrev c1Words := Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0
private abbrev c3Words := Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.words0
private abbrev c2Words := Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.words0
private abbrev gmbWords := Lantern.Models.ARM64.lantern_get_max_effective_balance.words0
private abbrev execWords := Lantern.Models.ARM64.lantern_has_execution_withdrawal_credential.words0

private def c1_0 : Arm64.Instr := .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 48#64)
private def c1_1 : Arm64.Instr := .addSubImm .W32 .SUBS .xzr (.gpr 2#5) 1#12 false
private def c1_2 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 2#5) .xzr .xzr .NE
private def c1_3 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def c1_4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def c1_5 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_c1_0 : decode c1Words[0] = some c1_0 := by decide
private theorem dec_c1_1 : decode c1Words[1] = some c1_1 := by decide
private theorem dec_c1_2 : decode c1Words[2] = some c1_2 := by decide
private theorem dec_c1_3 : decode c1Words[3] = some c1_3 := by decide
private theorem dec_c1_4 : decode c1Words[4] = some c1_4 := by decide
private theorem dec_c1_5 : decode c1Words[5] = some c1_5 := by decide

private def c3_0 : Arm64.Instr := .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)
private def c3_1 : Arm64.Instr := .addSubImm .W32 .SUBS .xzr (.gpr 2#5) 2#12 false
private def c3_2 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 3#5) .xzr .xzr .NE
private def c3_3 : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)
private def c3_4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def c3_5 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_c3_0 : decode c3Words[0] = some c3_0 := by decide
private theorem dec_c3_1 : decode c3Words[1] = some c3_1 := by decide
private theorem dec_c3_2 : decode c3Words[2] = some c3_2 := by decide
private theorem dec_c3_3 : decode c3Words[3] = some c3_3 := by decide
private theorem dec_c3_4 : decode c3Words[4] = some c3_4 := by decide
private theorem dec_c3_5 : decode c3Words[5] = some c3_5 := by decide

private def c2_0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64))
private def c2_1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def c2_2 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 48#12 false
private def c2_4 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64)
private def c2_5 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_c2_0 : decode c2Words[0] = some c2_0 := by decide
private theorem dec_c2_1 : decode c2Words[1] = some c2_1 := by decide
private theorem dec_c2_2 : decode c2Words[2] = some c2_2 := by decide
private theorem dec_c2_4 : decode c2Words[4] = some c2_4 := by decide
private theorem dec_c2_5 : decode c2Words[5] = some c2_5 := by decide

private def gmb_0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-32#64))
private def gmb_1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def gmb_2 : Arm64.Instr := .str .X64 (.gpr 1#5) (.Offset .sp 16#64)
private def gmb_3 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 24#12 false
private def gmb_5 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset .sp 24#64)
private def gmb_6 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0
private def gmb_7 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 3#5) 0xd650#16 16
private def gmb_8 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 3#5) 0x1dc#16 32
private def gmb_9 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 4#5) 0x4000#16 0
private def gmb_10 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 4#5) 0x7359#16 16
private def gmb_11 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 4#5) 0x7#16 32
private def gmb_12 : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0#12 false
private def gmb_13 : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 3#5) (.gpr 3#5) (.gpr 4#5) .NE
private def gmb_14 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset .sp 16#64)
private def gmb_15 : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)
private def gmb_16 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def gmb_17 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64)
private def gmb_18 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_gmb_0 : decode gmbWords[0] = some gmb_0 := by decide
private theorem dec_gmb_1 : decode gmbWords[1] = some gmb_1 := by decide
private theorem dec_gmb_2 : decode gmbWords[2] = some gmb_2 := by decide
private theorem dec_gmb_3 : decode gmbWords[3] = some gmb_3 := by decide
private theorem dec_gmb_5 : decode gmbWords[5] = some gmb_5 := by decide
private theorem dec_gmb_6 : decode gmbWords[6] = some gmb_6 := by decide
private theorem dec_gmb_7 : decode gmbWords[7] = some gmb_7 := by decide
private theorem dec_gmb_8 : decode gmbWords[8] = some gmb_8 := by decide
private theorem dec_gmb_9 : decode gmbWords[9] = some gmb_9 := by decide
private theorem dec_gmb_10 : decode gmbWords[10] = some gmb_10 := by decide
private theorem dec_gmb_11 : decode gmbWords[11] = some gmb_11 := by decide
private theorem dec_gmb_12 : decode gmbWords[12] = some gmb_12 := by decide
private theorem dec_gmb_13 : decode gmbWords[13] = some gmb_13 := by decide
private theorem dec_gmb_14 : decode gmbWords[14] = some gmb_14 := by decide
private theorem dec_gmb_15 : decode gmbWords[15] = some gmb_15 := by decide
private theorem dec_gmb_16 : decode gmbWords[16] = some gmb_16 := by decide
private theorem dec_gmb_17 : decode gmbWords[17] = some gmb_17 := by decide
private theorem dec_gmb_18 : decode gmbWords[18] = some gmb_18 := by decide

private def ex_0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
private def ex_1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def ex_2 : Arm64.Instr := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
private def ex_3 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 32#12 false
private def ex_5 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset .sp 32#64)
private def ex_6 : Arm64.Instr := .cbz .W64 true (.gpr 9#5) 20#64
private def ex_7 : Arm64.Instr := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
private def ex_9 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
private def ex_10 : Arm64.Instr := .ret (.gpr 30#5)
private def ex_11 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset .sp 24#64)
private def ex_12 : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 1#5) 0#64)
private def ex_13 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def ex_14 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
private def ex_15 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_ex_0 : decode execWords[0] = some ex_0 := by decide
private theorem dec_ex_1 : decode execWords[1] = some ex_1 := by decide
private theorem dec_ex_2 : decode execWords[2] = some ex_2 := by decide
private theorem dec_ex_3 : decode execWords[3] = some ex_3 := by decide
private theorem dec_ex_5 : decode execWords[5] = some ex_5 := by decide
private theorem dec_ex_6 : decode execWords[6] = some ex_6 := by decide
private theorem dec_ex_7 : decode execWords[7] = some ex_7 := by decide
private theorem dec_ex_9 : decode execWords[9] = some ex_9 := by decide
private theorem dec_ex_10 : decode execWords[10] = some ex_10 := by decide
private theorem dec_ex_11 : decode execWords[11] = some ex_11 := by decide
private theorem dec_ex_12 : decode execWords[12] = some ex_12 := by decide
private theorem dec_ex_13 : decode execWords[13] = some ex_13 := by decide
private theorem dec_ex_14 : decode execWords[14] = some ex_14 := by decide
private theorem dec_ex_15 : decode execWords[15] = some ex_15 := by decide

private theorem step_subsImm_xzr_pstate {prog : Arm64.Program} {s s' : Arm64.State}
    {w : RegWidth} {rn : BitVec 5} {imm12 : BitVec 12}
    (hs' : s' = prog.evalInst (.addSubImm w .SUBS .xzr (.gpr rn) imm12 false) s) :
    s'.pstate =
      match (evalAddSub w .SUBS (s.readReg w (.gpr rn)) (BitVec.zeroExtend 64 imm12)).2 with
      | some ps => ps | none => s.pstate := by
  subst hs'
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
  simp only [↓reduceIte, Bool.false_eq_true]
  cases evalAddSub w .SUBS (s.readReg w (.gpr rn)) (BitVec.zeroExtend 64 imm12) with
  | mk _ opt => cases opt <;> rfl

private theorem c1_cond_ne_eq (b : BitVec 8) (psFallback : PState) :
    (let x := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b))
     let ps := match (evalAddSub .W32 .SUBS (BitVec.zeroExtend 64 (BitVec.truncate 32 x)) (BitVec.zeroExtend 64 1#12)).2 with
       | some ps => ps | none => psFallback
     if ConditionHolds .NE ps = true then 0#64 else 0#64 + 1#64) =
      if b == 1#8 then 1#64 else 0#64 := by
  have hne : (evalAddSub .W32 .SUBS
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)))))
      (BitVec.zeroExtend 64 1#12)).2 ≠ none := by
    revert b; decide
  have hc : ∀ x : BitVec 8,
      (let ps' := match (evalAddSub .W32 .SUBS
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 x)))))
          (BitVec.zeroExtend 64 1#12)).2 with
        | some p => p | none => default
       if ConditionHolds .NE ps' = true then (0#64 : BitVec 64) else 0#64 + 1#64) =
        if x == 1#8 then 1#64 else 0#64 := by
    decide
  cases h : (evalAddSub .W32 .SUBS
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)))))
      (BitVec.zeroExtend 64 1#12)).2 with
  | none => exact absurd h hne
  | some ps =>
    have hcb := hc b
    rw [h] at hcb
    dsimp only
    rw [h]
    exact hcb

private theorem c1_dwalk {c1Base : BitVec 64} {s0 : Arm64.State}
    {valAddr outAddr : BitVec 64}
    (hRun : s0.status = .Running)
    (hPc : s0.pc = c1Base)
    (hLoad : (Arm64.Program.ofWords c1Base c1Words.toList).CodeLoaded s0.mem)
    (hx0 : s0.readReg64 (.gpr 0#5) = valAddr)
    (hx1 : s0.readReg64 (.gpr 1#5) = outAddr)
    (hOutFit : Fits outAddr.toNat 8)
    (hCr : s0.mem.canRead (valAddr + 48#64) 1 = true)
    (hCw : s0.mem.canWrite outAddr 8 = true)
    (hDisjOut : ∀ j < 24, ¬Within outAddr.toNat 8 (c1Base + BitVec.ofNat 64 j)) :
    ∃ f evs,
      DWalk (Arm64.Program.ofWords c1Base c1Words.toList)
        Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent 0 s0 f evs ∧
      DWalk (Arm64.Program.ofWords c1Base c1Words.toList) mkEvent 0 s0 f evs ∧
      f.status = .Running ∧
      f.pc = s0.readReg64 (.gpr 30#5) ∧
      f.sp = s0.sp ∧
      f.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) ∧
      f.mem.read64 outAddr = (if s0.mem.read8 (valAddr + 48#64) == 1#8 then 1#64 else 0#64) ∧
      (∀ p, ¬Within outAddr.toNat 8 p → f.mem.read8 p = s0.mem.read8 p) ∧
      (∀ p, f.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
      (∀ ev ∈ evs, ev.low = s0.sp) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses,
        (acc.write = false ∧ acc.address = valAddr + 48#64 ∧ acc.bytes = 1) ∨
        (acc.write = true ∧ acc.address = outAddr ∧ acc.bytes = 8)) ∧
      evs.length = 6 ∧
      evs.filterMap Event.target = [] ∧
      (∀ keep, keepBytes keep false evs = [valAddr + 48#64].filter keep ∧
        keepBytes keep true evs = (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep) := by
  let prog := Arm64.Program.ofWords c1Base c1Words.toList
  have hfetch (idx : Nat) (hi : idx < 6) (m : Arm64.Memory) (hl : prog.CodeLoaded m) :
      prog.fetchMem m (c1Base + BitVec.ofNat 64 (4 * idx)) = decode c1Words[idx] :=
    fetch_word_at c1Base c1Words m hl ⟨idx, hi⟩
  -- 0: ldr w2, [x0, #48]
  have hf0 : prog.fetchMem s0.mem s0.pc = some c1_0 := by
    have h := hfetch 0 (by omega) s0.mem hLoad
    rw [show c1Base + BitVec.ofNat 64 (4 * 0) = c1Base from by bv_omega] at h
    rw [hPc]; exact h.trans dec_c1_0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = prog.evalInst c1_0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_run, hs1_pc, hs1_sp, hs1_mem, _, hs1_x2', hs1_reg⟩ :=
    step_ldr_offset_gpr hs1 (by rw [hx0]; exact hCr)
  have hs1_x2 : s1.readReg64 (.gpr 2#5) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (s0.mem.read8 (valAddr + 48#64)))) := by
    rw [hs1_x2' (by decide), hx0]; rfl
  have hs1_run' : s1.status = .Running := hs1_run.trans hRun
  have hs1_pc' : s1.pc = c1Base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc, hPc]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = outAddr := (hs1_reg 1#5 (by decide)).trans hx1
  have hs1_x29 : s1.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) := hs1_reg 29#5 (by decide)
  have hs1_x30 : s1.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := hs1_reg 30#5 (by decide)
  -- 1: subs wzr, w2, #1
  have hf1 : prog.fetchMem s1.mem s1.pc = some c1_1 := by
    rw [hs1_pc', hs1_mem]; exact (hfetch 1 (by omega) s0.mem hLoad).trans dec_c1_1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = prog.evalInst c1_1 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_run, hs2_pc, hs2_sp, hs2_mem, hs2_reg⟩ := step_subsImm_xzr hs2
  have hs2_ps := step_subsImm_xzr_pstate hs2
  have hs2_run' : s2.status = .Running := hs2_run.trans hs1_run'
  have hs2_pc' : s2.pc = c1Base + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc, hs1_pc']; bv_omega
  have hs2_mem' : s2.mem = s0.mem := hs2_mem.trans hs1_mem
  have hs2_sp' : s2.sp = s0.sp := hs2_sp.trans hs1_sp
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = outAddr := (hs2_reg 1#5).trans hs1_x1
  have hs2_x29 : s2.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) := (hs2_reg 29#5).trans hs1_x29
  have hs2_x30 : s2.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := (hs2_reg 30#5).trans hs1_x30
  -- 2: csinc x2, xzr, xzr, ne
  have hf2 : prog.fetchMem s2.mem s2.pc = some c1_2 := by
    rw [hs2_pc', hs2_mem']; exact (hfetch 2 (by omega) s0.mem hLoad).trans dec_c1_2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = prog.evalInst c1_2 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_run, hs3_pc, hs3_sp, hs3_mem, _, hs3_x2', hs3_reg⟩ := step_condSelect_gpr hs3
  have hs3_x2 : s3.readReg64 (.gpr 2#5) =
      if s0.mem.read8 (valAddr + 48#64) == 1#8 then 1#64 else 0#64 := by
    have h := hs3_x2' (by decide)
    dsimp only [State.readReg] at h
    have h0 : s2.readReg64 .xzr = 0#64 := rfl
    have hx2w : s1.readReg .W32 (.gpr 2#5) =
        BitVec.zeroExtend 64 (BitVec.truncate 32 (s1.readReg64 (.gpr 2#5))) := rfl
    rw [h0, hs2_ps, hx2w, hs1_x2] at h
    exact h.trans (c1_cond_ne_eq (s0.mem.read8 (valAddr + 48#64)) s1.pstate)
  have hs3_run' : s3.status = .Running := hs3_run.trans hs2_run'
  have hs3_pc' : s3.pc = c1Base + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc, hs2_pc']; bv_omega
  have hs3_mem' : s3.mem = s0.mem := hs3_mem.trans hs2_mem'
  have hs3_sp' : s3.sp = s0.sp := hs3_sp.trans hs2_sp'
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = outAddr := (hs3_reg 1#5 (by decide)).trans hs2_x1
  have hs3_x29 : s3.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) :=
    (hs3_reg 29#5 (by decide)).trans hs2_x29
  have hs3_x30 : s3.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) :=
    (hs3_reg 30#5 (by decide)).trans hs2_x30
  -- 3: str x2, [x1, #0]
  have hf3 : prog.fetchMem s3.mem s3.pc = some c1_3 := by
    rw [hs3_pc', hs3_mem']; exact (hfetch 3 (by omega) s0.mem hLoad).trans dec_c1_3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = prog.evalInst c1_3 s3 := ⟨_, rfl⟩
  obtain ⟨hs4_run, hs4_pc, hs4_sp, hs4_mem, _, hs4_reg⟩ :=
    step_str_offset_gpr hs4 (by rw [hs3_mem', hs3_x1, BitVec.add_zero]; exact hCw)
  have hs4_mem' : s4.mem = s0.mem.write64 outAddr (s3.readReg64 (.gpr 2#5)) := by
    rw [hs3_mem', hs3_x1, BitVec.add_zero] at hs4_mem; exact hs4_mem
  have hs4_run' : s4.status = .Running := hs4_run.trans hs3_run'
  have hs4_pc' : s4.pc = c1Base + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc, hs3_pc']; bv_omega
  have hs4_sp' : s4.sp = s0.sp := hs4_sp.trans hs3_sp'
  have hs4_x29 : s4.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) :=
    (hs4_reg 29#5).trans hs3_x29
  have hs4_x30 : s4.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) :=
    (hs4_reg 30#5).trans hs3_x30
  have hs4_perm : ∀ p, s4.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s4.mem.isLazyFree p = false) := by
    intro p; rw [hs4_mem']
    exact ⟨perm_write64 s0.mem outAddr p _, fun hp => isLazyFree_write64_false s0.mem outAddr p _ hp⟩
  have hs4_load : prog.CodeLoaded s4.mem := by
    refine codeLoaded_of_mem_eq hLoad (fun j hj => ?_) (fun p => (hs4_perm p).1)
      (fun p hp => (hs4_perm p).2 hp)
    rw [hs4_mem']
    have hlen : prog.code.length = 24 := ofWords_code_length c1Base c1Words.toList
    refine read8_write64_ne_of_forall s0.mem outAddr _ _ fun k hk heq => ?_
    apply hDisjOut j (by omega)
    unfold Within; unfold Fits at hOutFit
    change c1Base + BitVec.ofNat 64 j = outAddr + BitVec.ofNat 64 k at heq
    rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  -- 4: movz x0, #0
  have hf4 : prog.fetchMem s4.mem s4.pc = some c1_4 := by
    rw [hs4_pc']; exact (hfetch 4 (by omega) s4.mem hs4_load).trans dec_c1_4
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = prog.evalInst c1_4 s4 := ⟨_, rfl⟩
  obtain ⟨hs5_run, hs5_pc, hs5_sp, hs5_mem, _, _, hs5_reg⟩ := step_moveWide_gpr hs5
  have hs5_run' : s5.status = .Running := hs5_run.trans hs4_run'
  have hs5_pc' : s5.pc = c1Base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc, hs4_pc']; bv_omega
  have hs5_sp' : s5.sp = s0.sp := hs5_sp.trans hs4_sp'
  have hs5_x29 : s5.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) :=
    (hs5_reg 29#5 (by decide)).trans hs4_x29
  have hs5_x30 : s5.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) :=
    (hs5_reg 30#5 (by decide)).trans hs4_x30
  -- 5: ret x30
  have hf5 : prog.fetchMem s5.mem s5.pc = some c1_5 := by
    rw [hs5_pc', hs5_mem]; exact (hfetch 5 (by omega) s4.mem hs4_load).trans dec_c1_5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = prog.evalInst c1_5 s5 := ⟨_, rfl⟩
  obtain ⟨hs6_run, hs6_pc, hs6_sp, hs6_mem, _, hs6_reg⟩ := step_ret hs6
  have hs6_run' : s6.status = .Running := hs6_run.trans hs5_run'
  have hs6_pc' : s6.pc = s0.readReg64 (.gpr 30#5) := hs6_pc.trans hs5_x30
  have hs6_sp' : s6.sp = s0.sp := hs6_sp.trans hs5_sp'
  have hs6_x29 : s6.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) :=
    (hs6_reg 29#5).trans hs5_x29
  have hs6_perm : ∀ p, s6.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s6.mem.isLazyFree p = false) := by
    intro p; rw [hs6_mem, hs5_mem]; exact hs4_perm p
  let evs : List Event :=
    [mkEvent c1_0 s0, mkEvent c1_1 s1, mkEvent c1_2 s2,
     mkEvent c1_3 s3, mkEvent c1_4 s4, mkEvent c1_5 s5]
  have hDw2 : DWalk prog mkEvent 0 s0 s6 evs :=
    .step hRun hf0 (by simp [c1_0, isReturn]) <| by
      rw [depthAfter_flat 0 (by simp [c1_0, isReturn]) (by simp [c1_0, isCall]), ← hs1]
      exact .step hs1_run' hf1 (by simp [c1_1, isReturn]) <| by
        rw [depthAfter_flat 0 (by simp [c1_1, isReturn]) (by simp [c1_1, isCall]), ← hs2]
        exact .step hs2_run' hf2 (by simp [c1_2, isReturn]) <| by
          rw [depthAfter_flat 0 (by simp [c1_2, isReturn]) (by simp [c1_2, isCall]), ← hs3]
          exact .step hs3_run' hf3 (by simp [c1_3, isReturn]) <| by
            rw [depthAfter_flat 0 (by simp [c1_3, isReturn]) (by simp [c1_3, isCall]), ← hs4]
            exact .step hs4_run' hf4 (by simp [c1_4, isReturn]) <| by
              rw [depthAfter_flat 0 (by simp [c1_4, isReturn]) (by simp [c1_4, isCall]), ← hs5]
              rw [hs6]
              exact .last hs5_run' hf5 (by simp [c1_5, isReturn]) (by rw [← hs6]; exact hs6_run')
  have hev0 : Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent c1_0 s0 = mkEvent c1_0 s0 := rfl
  have hev1 : Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent c1_1 s1 = mkEvent c1_1 s1 := rfl
  have hev2 : Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent c1_2 s2 = mkEvent c1_2 s2 := rfl
  have hev3 : Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent c1_3 s3 = mkEvent c1_3 s3 := rfl
  have hev4 : Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent c1_4 s4 = mkEvent c1_4 s4 := rfl
  have hev5 : Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent c1_5 s5 = mkEvent c1_5 s5 := rfl
  have hDw1 : DWalk prog Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent 0 s0 s6 evs := by
    dsimp only [evs]
    rw [← hev0, ← hev1, ← hev2, ← hev3, ← hev4, ← hev5]
    exact .step hRun hf0 (by simp [c1_0, isReturn]) <| by
      rw [depthAfter_flat 0 (by simp [c1_0, isReturn]) (by simp [c1_0, isCall]), ← hs1]
      exact .step hs1_run' hf1 (by simp [c1_1, isReturn]) <| by
        rw [depthAfter_flat 0 (by simp [c1_1, isReturn]) (by simp [c1_1, isCall]), ← hs2]
        exact .step hs2_run' hf2 (by simp [c1_2, isReturn]) <| by
          rw [depthAfter_flat 0 (by simp [c1_2, isReturn]) (by simp [c1_2, isCall]), ← hs3]
          exact .step hs3_run' hf3 (by simp [c1_3, isReturn]) <| by
            rw [depthAfter_flat 0 (by simp [c1_3, isReturn]) (by simp [c1_3, isCall]), ← hs4]
            exact .step hs4_run' hf4 (by simp [c1_4, isReturn]) <| by
              rw [depthAfter_flat 0 (by simp [c1_4, isReturn]) (by simp [c1_4, isCall]), ← hs5]
              rw [hs6]
              exact .last hs5_run' hf5 (by simp [c1_5, isReturn]) (by rw [← hs6]; exact hs6_run')
  have hs6_out : s6.mem.read64 outAddr =
      if s0.mem.read8 (valAddr + 48#64) == 1#8 then 1#64 else 0#64 := by
    rw [hs6_mem, hs5_mem, hs4_mem', read64_write64, hs3_x2]
  have hs6_unch : ∀ p, ¬Within outAddr.toNat 8 p → s6.mem.read8 p = s0.mem.read8 p := by
    intro p hnw; rw [hs6_mem, hs5_mem, hs4_mem']
    refine read8_write64_ne_of_forall s0.mem outAddr _ p fun k hk heq => ?_
    apply hnw; unfold Within; unfold Fits at hOutFit
    rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨s6, evs, hDw1, hDw2, hs6_run', hs6_pc', hs6_sp', hs6_x29, hs6_out, hs6_unch, hs6_perm, ?_, ?_, rfl, ?_, ?_⟩
  · intro ev hev
    dsimp only [evs] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · rfl
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hs1_sp
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hs2_sp'
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hs3_sp'
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hs4_sp'
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hs5_sp'
    · cases hev
  · intro ev hev acc hacc
    dsimp only [evs] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · simp only [mkEvent, c1_0, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
      left; subst hacc; exact ⟨rfl, by rw [hx0], rfl⟩
    rcases List.mem_cons.mp hev with rfl | hev
    · simp [mkEvent, c1_1, dataAccesses] at hacc
    rcases List.mem_cons.mp hev with rfl | hev
    · simp [mkEvent, c1_2, dataAccesses] at hacc
    rcases List.mem_cons.mp hev with rfl | hev
    · simp only [mkEvent, c1_3, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
      right; subst hacc; exact ⟨rfl, by rw [hs3_x1, BitVec.add_zero], rfl⟩
    rcases List.mem_cons.mp hev with rfl | hev
    · simp [mkEvent, c1_4, dataAccesses] at hacc
    rcases List.mem_cons.mp hev with rfl | hev
    · simp [mkEvent, c1_5, dataAccesses] at hacc
    · cases hev
  · simp [evs, mkEvent, c1_0, c1_1, c1_2, c1_3, c1_4, c1_5]
  · intro keep
    have he0 : (mkEvent c1_0 s0).accesses = [{ write := false, address := valAddr + 48#64, bytes := 1 }] := by
      simp [mkEvent, c1_0, dataAccesses, evalAddrMode, MemWidth.bytes, hx0]
    have he1 : (mkEvent c1_1 s1).accesses = [] := by simp [mkEvent, c1_1, dataAccesses]
    have he2 : (mkEvent c1_2 s2).accesses = [] := by simp [mkEvent, c1_2, dataAccesses]
    have he3 : (mkEvent c1_3 s3).accesses = [{ write := true, address := outAddr, bytes := 8 }] := by
      simp [mkEvent, c1_3, dataAccesses, evalAddrMode, MemWidth.bytes, hs3_x1]
    have he4 : (mkEvent c1_4 s4).accesses = [] := by simp [mkEvent, c1_4, dataAccesses]
    have he5 : (mkEvent c1_5 s5).accesses = [] := by simp [mkEvent, c1_5, dataAccesses]
    refine ⟨?_, ?_⟩
    · dsimp only [evs]
      rw [keepBytes_cons_one _ _ _ _ _ he0 rfl, keepBytes_cons_empty _ _ _ _ he1,
        keepBytes_cons_empty _ _ _ _ he2, keepBytes_cons_one_other _ _ _ _ _ he3 Bool.false_ne_true.symm,
        keepBytes_cons_empty _ _ _ _ he4, keepBytes_cons_empty _ _ _ _ he5, keepBytes_nil]
      simp [DataAccess.addresses]
    · dsimp only [evs]
      rw [keepBytes_cons_one_other _ _ _ _ _ he0 Bool.false_ne_true, keepBytes_cons_empty _ _ _ _ he1,
        keepBytes_cons_empty _ _ _ _ he2, keepBytes_cons_one _ _ _ _ _ he3 rfl,
        keepBytes_cons_empty _ _ _ _ he4, keepBytes_cons_empty _ _ _ _ he5, keepBytes_nil,
        List.append_nil]

private theorem read64_eq_of_read8_eq {m1 m2 : Arm64.Memory} {a : BitVec 64}
    (h : ∀ j < 8, m1.read8 (a + BitVec.ofNat 64 j) = m2.read8 (a + BitVec.ofNat 64 j)) :
    m1.read64 a = m2.read64 a := by
  unfold Arm64.Memory.read64
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem c3_dwalk {c3Base : BitVec 64} {s0 : Arm64.State}
    {valAddr outAddr : BitVec 64}
    (hRun : s0.status = .Running)
    (hPc : s0.pc = c3Base)
    (hLoad : (Arm64.Program.ofWords c3Base c3Words.toList).CodeLoaded s0.mem)
    (hx0 : s0.readReg64 (.gpr 0#5) = valAddr)
    (hx1 : s0.readReg64 (.gpr 1#5) = outAddr)
    (hOutFit : Fits outAddr.toNat 8)
    (hCr : s0.mem.canRead valAddr 1 = true)
    (hCw : s0.mem.canWrite outAddr 8 = true)
    (hDisjOut : ∀ j < 24, ¬Within outAddr.toNat 8 (c3Base + BitVec.ofNat 64 j)) :
    ∃ f evs,
      DWalk (Arm64.Program.ofWords c3Base c3Words.toList) mkEvent 0 s0 f evs ∧
      f.status = .Running ∧
      f.pc = s0.readReg64 (.gpr 30#5) ∧
      f.sp = s0.sp ∧
      f.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) ∧
      (∀ p, ¬Within outAddr.toNat 8 p → f.mem.read8 p = s0.mem.read8 p) ∧
      (∀ p, f.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
      (∀ ev ∈ evs, ev.low = s0.sp) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses,
        (acc.write = false ∧ acc.address = valAddr ∧ acc.bytes = 1) ∨
        (acc.write = true ∧ acc.address = outAddr ∧ acc.bytes = 8)) ∧
      evs.length = 6 ∧
      evs.filterMap Event.target = [] ∧
      (∀ keep, keepBytes keep false evs = [valAddr].filter keep ∧
        keepBytes keep true evs = (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep) := by
  let prog := Arm64.Program.ofWords c3Base c3Words.toList
  have hfetch (idx : Nat) (hi : idx < 6) (m : Arm64.Memory) (hl : prog.CodeLoaded m) :
      prog.fetchMem m (c3Base + BitVec.ofNat 64 (4 * idx)) = decode c3Words[idx] :=
    fetch_word_at c3Base c3Words m hl ⟨idx, hi⟩
  -- 0: ldr w2, [x0, #0]
  have hf0 : prog.fetchMem s0.mem s0.pc = some c3_0 := by
    have h := hfetch 0 (by omega) s0.mem hLoad
    rw [show c3Base + BitVec.ofNat 64 (4 * 0) = c3Base from by bv_omega] at h
    rw [hPc]; exact h.trans dec_c3_0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = prog.evalInst c3_0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_run, hs1_pc, hs1_sp, hs1_mem, _, _, hs1_reg⟩ :=
    step_ldr_offset_gpr hs1 (by rw [hx0, BitVec.add_zero]; exact hCr)
  have hs1_run' : s1.status = .Running := hs1_run.trans hRun
  have hs1_pc' : s1.pc = c3Base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc, hPc]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = outAddr := (hs1_reg 1#5 (by decide)).trans hx1
  have hs1_x29 : s1.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) := hs1_reg 29#5 (by decide)
  have hs1_x30 : s1.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := hs1_reg 30#5 (by decide)
  -- 1: subs wzr, w2, #2
  have hf1 : prog.fetchMem s1.mem s1.pc = some c3_1 := by
    rw [hs1_pc', hs1_mem]; exact (hfetch 1 (by omega) s0.mem hLoad).trans dec_c3_1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = prog.evalInst c3_1 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_run, hs2_pc, hs2_sp, hs2_mem, hs2_reg⟩ := step_subsImm_xzr hs2
  have hs2_run' : s2.status = .Running := hs2_run.trans hs1_run'
  have hs2_pc' : s2.pc = c3Base + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc, hs1_pc']; bv_omega
  have hs2_mem' : s2.mem = s0.mem := hs2_mem.trans hs1_mem
  have hs2_sp' : s2.sp = s0.sp := hs2_sp.trans hs1_sp
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = outAddr := (hs2_reg 1#5).trans hs1_x1
  have hs2_x29 : s2.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) := (hs2_reg 29#5).trans hs1_x29
  have hs2_x30 : s2.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := (hs2_reg 30#5).trans hs1_x30
  -- 2: csinc x3, xzr, xzr, ne
  have hf2 : prog.fetchMem s2.mem s2.pc = some c3_2 := by
    rw [hs2_pc', hs2_mem']; exact (hfetch 2 (by omega) s0.mem hLoad).trans dec_c3_2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = prog.evalInst c3_2 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_run, hs3_pc, hs3_sp, hs3_mem, _, _, hs3_reg⟩ := step_condSelect_gpr hs3
  have hs3_run' : s3.status = .Running := hs3_run.trans hs2_run'
  have hs3_pc' : s3.pc = c3Base + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc, hs2_pc']; bv_omega
  have hs3_mem' : s3.mem = s0.mem := hs3_mem.trans hs2_mem'
  have hs3_sp' : s3.sp = s0.sp := hs3_sp.trans hs2_sp'
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = outAddr := (hs3_reg 1#5 (by decide)).trans hs2_x1
  have hs3_x29 : s3.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) :=
    (hs3_reg 29#5 (by decide)).trans hs2_x29
  have hs3_x30 : s3.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) :=
    (hs3_reg 30#5 (by decide)).trans hs2_x30
  -- 3: str x3, [x1, #0]
  have hf3 : prog.fetchMem s3.mem s3.pc = some c3_3 := by
    rw [hs3_pc', hs3_mem']; exact (hfetch 3 (by omega) s0.mem hLoad).trans dec_c3_3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = prog.evalInst c3_3 s3 := ⟨_, rfl⟩
  obtain ⟨hs4_run, hs4_pc, hs4_sp, hs4_mem, _, hs4_reg⟩ :=
    step_str_offset_gpr hs4 (by rw [hs3_mem', hs3_x1, BitVec.add_zero]; exact hCw)
  have hs4_mem' : s4.mem = s0.mem.write64 outAddr (s3.readReg64 (.gpr 3#5)) := by
    rw [hs3_mem', hs3_x1, BitVec.add_zero] at hs4_mem; exact hs4_mem
  have hs4_run' : s4.status = .Running := hs4_run.trans hs3_run'
  have hs4_pc' : s4.pc = c3Base + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc, hs3_pc']; bv_omega
  have hs4_sp' : s4.sp = s0.sp := hs4_sp.trans hs3_sp'
  have hs4_x29 : s4.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) :=
    (hs4_reg 29#5).trans hs3_x29
  have hs4_x30 : s4.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) :=
    (hs4_reg 30#5).trans hs3_x30
  have hs4_unch : ∀ p, ¬Within outAddr.toNat 8 p → s4.mem.read8 p = s0.mem.read8 p := by
    intro p hnw; rw [hs4_mem']
    refine read8_write64_ne_of_forall s0.mem outAddr _ p fun k hk heq => hnw ?_
    unfold Within; unfold Fits at hOutFit
    rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have hs4_perm : ∀ p, s4.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s4.mem.isLazyFree p = false) := by
    intro p; rw [hs4_mem']
    exact ⟨perm_write64 s0.mem outAddr p _, fun hp => isLazyFree_write64_false s0.mem outAddr p _ hp⟩
  have hs4_load : prog.CodeLoaded s4.mem := by
    refine codeLoaded_of_mem_eq hLoad (fun j hj => ?_) (fun p => (hs4_perm p).1)
      (fun p hp => (hs4_perm p).2 hp)
    have hlen : prog.code.length = 24 := ofWords_code_length c3Base c3Words.toList
    exact hs4_unch _ (hDisjOut j (by omega))
  -- 4: movz x0, #0
  have hf4 : prog.fetchMem s4.mem s4.pc = some c3_4 := by
    rw [hs4_pc']; exact (hfetch 4 (by omega) s4.mem hs4_load).trans dec_c3_4
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = prog.evalInst c3_4 s4 := ⟨_, rfl⟩
  obtain ⟨hs5_run, hs5_pc, hs5_sp, hs5_mem, _, _, hs5_reg⟩ := step_moveWide_gpr hs5
  have hs5_run' : s5.status = .Running := hs5_run.trans hs4_run'
  have hs5_pc' : s5.pc = c3Base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc, hs4_pc']; bv_omega
  have hs5_sp' : s5.sp = s0.sp := hs5_sp.trans hs4_sp'
  have hs5_x29 : s5.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) :=
    (hs5_reg 29#5 (by decide)).trans hs4_x29
  have hs5_x30 : s5.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) :=
    (hs5_reg 30#5 (by decide)).trans hs4_x30
  -- 5: ret x30
  have hf5 : prog.fetchMem s5.mem s5.pc = some c3_5 := by
    rw [hs5_pc', hs5_mem]; exact (hfetch 5 (by omega) s4.mem hs4_load).trans dec_c3_5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = prog.evalInst c3_5 s5 := ⟨_, rfl⟩
  obtain ⟨hs6_run, hs6_pc, hs6_sp, hs6_mem, _, hs6_reg⟩ := step_ret hs6
  have hs6_run' : s6.status = .Running := hs6_run.trans hs5_run'
  have hs6_pc' : s6.pc = s0.readReg64 (.gpr 30#5) := hs6_pc.trans hs5_x30
  have hs6_sp' : s6.sp = s0.sp := hs6_sp.trans hs5_sp'
  have hs6_x29 : s6.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) :=
    (hs6_reg 29#5).trans hs5_x29
  have hs6_unch : ∀ p, ¬Within outAddr.toNat 8 p → s6.mem.read8 p = s0.mem.read8 p := by
    intro p hnw; rw [hs6_mem, hs5_mem]; exact hs4_unch p hnw
  have hs6_perm : ∀ p, s6.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s6.mem.isLazyFree p = false) := by
    intro p; rw [hs6_mem, hs5_mem]; exact hs4_perm p
  let evs : List Event :=
    [mkEvent c3_0 s0, mkEvent c3_1 s1, mkEvent c3_2 s2,
     mkEvent c3_3 s3, mkEvent c3_4 s4, mkEvent c3_5 s5]
  have hDw : DWalk prog mkEvent 0 s0 s6 evs :=
    .step hRun hf0 (by simp [c3_0, isReturn]) <| by
      rw [depthAfter_flat 0 (by simp [c3_0, isReturn]) (by simp [c3_0, isCall]), ← hs1]
      exact .step hs1_run' hf1 (by simp [c3_1, isReturn]) <| by
        rw [depthAfter_flat 0 (by simp [c3_1, isReturn]) (by simp [c3_1, isCall]), ← hs2]
        exact .step hs2_run' hf2 (by simp [c3_2, isReturn]) <| by
          rw [depthAfter_flat 0 (by simp [c3_2, isReturn]) (by simp [c3_2, isCall]), ← hs3]
          exact .step hs3_run' hf3 (by simp [c3_3, isReturn]) <| by
            rw [depthAfter_flat 0 (by simp [c3_3, isReturn]) (by simp [c3_3, isCall]), ← hs4]
            exact .step hs4_run' hf4 (by simp [c3_4, isReturn]) <| by
              rw [depthAfter_flat 0 (by simp [c3_4, isReturn]) (by simp [c3_4, isCall]), ← hs5]
              rw [hs6]
              exact .last hs5_run' hf5 (by simp [c3_5, isReturn]) (by rw [← hs6]; exact hs6_run')
  refine ⟨s6, evs, hDw, hs6_run', hs6_pc', hs6_sp', hs6_x29, hs6_unch, hs6_perm, ?_, ?_, rfl, ?_, ?_⟩
  · intro ev hev; dsimp only [evs] at hev
    rcases List.mem_cons.mp hev with rfl | hev; · rfl
    rcases List.mem_cons.mp hev with rfl | hev; · exact hs1_sp
    rcases List.mem_cons.mp hev with rfl | hev; · exact hs2_sp'
    rcases List.mem_cons.mp hev with rfl | hev; · exact hs3_sp'
    rcases List.mem_cons.mp hev with rfl | hev; · exact hs4_sp'
    rcases List.mem_cons.mp hev with rfl | hev; · exact hs5_sp'
    · cases hev
  · intro ev hev acc hacc; dsimp only [evs] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · simp only [mkEvent, c3_0, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
      left; subst hacc; exact ⟨rfl, by rw [hx0, BitVec.add_zero], rfl⟩
    rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, c3_1, dataAccesses] at hacc
    rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, c3_2, dataAccesses] at hacc
    rcases List.mem_cons.mp hev with rfl | hev
    · simp only [mkEvent, c3_3, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
      right; subst hacc; exact ⟨rfl, by rw [hs3_x1, BitVec.add_zero], rfl⟩
    rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, c3_4, dataAccesses] at hacc
    rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, c3_5, dataAccesses] at hacc
    · cases hev
  · simp [evs, mkEvent, c3_0, c3_1, c3_2, c3_3, c3_4, c3_5]
  · intro keep
    have he0 : (mkEvent c3_0 s0).accesses = [{ write := false, address := valAddr, bytes := 1 }] := by
      simp [mkEvent, c3_0, dataAccesses, evalAddrMode, MemWidth.bytes, hx0]
    have he1 : (mkEvent c3_1 s1).accesses = [] := by simp [mkEvent, c3_1, dataAccesses]
    have he2 : (mkEvent c3_2 s2).accesses = [] := by simp [mkEvent, c3_2, dataAccesses]
    have he3 : (mkEvent c3_3 s3).accesses = [{ write := true, address := outAddr, bytes := 8 }] := by
      simp [mkEvent, c3_3, dataAccesses, evalAddrMode, MemWidth.bytes, hs3_x1]
    have he4 : (mkEvent c3_4 s4).accesses = [] := by simp [mkEvent, c3_4, dataAccesses]
    have he5 : (mkEvent c3_5 s5).accesses = [] := by simp [mkEvent, c3_5, dataAccesses]
    refine ⟨?_, ?_⟩
    · dsimp only [evs]
      rw [keepBytes_cons_one _ _ _ _ _ he0 rfl, keepBytes_cons_empty _ _ _ _ he1,
        keepBytes_cons_empty _ _ _ _ he2, keepBytes_cons_one_other _ _ _ _ _ he3 Bool.false_ne_true.symm,
        keepBytes_cons_empty _ _ _ _ he4, keepBytes_cons_empty _ _ _ _ he5, keepBytes_nil]
      simp [DataAccess.addresses]
    · dsimp only [evs]
      rw [keepBytes_cons_one_other _ _ _ _ _ he0 Bool.false_ne_true, keepBytes_cons_empty _ _ _ _ he1,
        keepBytes_cons_empty _ _ _ _ he2, keepBytes_cons_one _ _ _ _ _ he3 rfl,
        keepBytes_cons_empty _ _ _ _ he4, keepBytes_cons_empty _ _ _ _ he5, keepBytes_nil,
        List.append_nil]

private theorem c2_dwalk {c2Base c3Base : BitVec 64} {s0 : Arm64.State}
    {valAddr outAddr : BitVec 64}
    (hRun : s0.status = .Running)
    (hPc : s0.pc = c2Base)
    (hReach3 : CallReach (c2Base + 12#64) c3Base)
    (hLoad2 : (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded s0.mem)
    (hLoad3 : (Arm64.Program.ofWords c3Base c3Words.toList).CodeLoaded s0.mem)
    (hx0 : s0.readReg64 (.gpr 0#5) = valAddr)
    (hx1 : s0.readReg64 (.gpr 1#5) = outAddr)
    (hOutFit : Fits outAddr.toNat 8)
    (hSpMod : s0.sp.toNat % 16 = 0)
    (hSpRoom : 16 ≤ s0.sp.toNat)
    (hStackPerm : ∀ j < 16,
      s0.mem.canRead (s0.sp - 16#64 + BitVec.ofNat 64 j) 1 = true ∧
      s0.mem.canWrite (s0.sp - 16#64 + BitVec.ofNat 64 j) 1 = true)
    (hCr : s0.mem.canRead (valAddr + 48#64) 1 = true)
    (hCw : s0.mem.canWrite outAddr 8 = true)
    (hDisjStack2 : ∀ j < 24, ¬Within (s0.sp.toNat - 16) 16 (c2Base + BitVec.ofNat 64 j))
    (hDisjStack3 : ∀ j < 24, ¬Within (s0.sp.toNat - 16) 16 (c3Base + BitVec.ofNat 64 j))
    (hDisjOutStack : ∀ p, Within (s0.sp.toNat - 16) 16 p → ¬Within outAddr.toNat 8 p)
    (hDisjOutCode2 : ∀ j < 24, ¬Within outAddr.toNat 8 (c2Base + BitVec.ofNat 64 j))
    (hDisjOutCode3 : ∀ j < 24, ¬Within outAddr.toNat 8 (c3Base + BitVec.ofNat 64 j)) :
    ∃ f evs,
      DWalk (Arm64.Program.ofWords c2Base
        (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base))
        mkEvent 0 s0 f evs ∧
      f.status = .Running ∧
      f.pc = s0.readReg64 (.gpr 30#5) ∧
      f.sp = s0.sp ∧
      f.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) ∧
      (∀ p, ¬Within outAddr.toNat 8 p → ¬Within (s0.sp.toNat - 16) 16 p → f.mem.read8 p = s0.mem.read8 p) ∧
      (∀ p, f.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
      (∀ ev ∈ evs, (s0.sp - ev.low).toNat ≤ 16) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses,
        Within (s0.sp.toNat - 16) 16 acc.address ∨
        (acc.write = false ∧ acc.address = valAddr + 48#64 ∧ acc.bytes = 1) ∨
        (acc.write = true ∧ acc.address = outAddr ∧ acc.bytes = 8)) ∧
      evs.length = 12 ∧
      evs.filterMap Event.target = [c3Base] ∧
      (∀ keep, (∀ p, Within (s0.sp.toNat - 16) 16 p → keep p = false) →
        keepBytes keep false evs = [valAddr + 48#64].filter keep ∧
        keepBytes keep true evs = (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep) := by
  let w2 := Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base
  let prog := Arm64.Program.ofWords c2Base w2
  let arr2 : Array (BitVec 32) :=
    #[c2Words[0], c2Words[1], c2Words[2], blWord (callImm (c2Base + 12#64) c3Base), c2Words[4], c2Words[5]]
  have hw2 : w2 = arr2.toList := rfl
  have hfetch (idx : Nat) (hi : idx < 6) (m : Arm64.Memory) (hl : prog.CodeLoaded m) :
      prog.fetchMem m (c2Base + BitVec.ofNat 64 (4 * idx)) = decode arr2[idx] := by
    have hl' : (Arm64.Program.ofWords c2Base arr2.toList).CodeLoaded m := by rw [← hw2]; exact hl
    have hf := fetch_word_at c2Base arr2 m hl' ⟨idx, hi⟩
    rw [← hw2] at hf; exact hf
  have hSpA : s0.spAligned = true := spAligned_of_mod16 s0.sp hSpMod
  have hcwA : s0.mem.canWrite (s0.sp - 16#64) 8 = true :=
    canWrite8_of_stack0 hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hcwB : s0.mem.canWrite (s0.sp - 16#64 + 8#64) 8 = true :=
    canWrite8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hsp16_eq : s0.sp + (-16#64 : BitVec 64) = s0.sp - 16#64 := bv_add_neg s0.sp 16 (by decide)
  -- 0: stp x29, x30, [sp, #-16]!
  have hf0 : prog.fetchMem s0.mem s0.pc = some c2_0 := by
    have h := hfetch 0 (by omega) s0.mem hLoad2
    rw [show c2Base + BitVec.ofNat 64 (4 * 0) = c2Base from BitVec.add_zero _] at h
    rw [hPc]; exact h.trans dec_c2_0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = prog.evalInst c2_0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_run, hs1_pc, hs1_sp, hs1_mem, _, hs1_reg⟩ :=
    step_stp_pre_sp hs1 hSpA (by rw [hsp16_eq]; exact hcwA) (by rw [hsp16_eq]; exact hcwB)
  have hs1_run' : s1.status = .Running := hs1_run.trans hRun
  have hs1_pc' : s1.pc = c2Base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc, hPc]
  have hs1_sp' : s1.sp = s0.sp - 16#64 := hs1_sp.trans hsp16_eq
  have hs1_mem' : s1.mem = (s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (.gpr 29#5))).write64
      (s0.sp - 8#64) (s0.readReg64 (.gpr 30#5)) := by
    rw [hsp16_eq, bv_sub_add_eq s0.sp 16 8 8 rfl] at hs1_mem
    exact hs1_mem
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false) := by
    intro p; rw [hs1_mem']
    exact ⟨(perm_write64 _ _ p _).trans (perm_write64 _ _ p _),
      fun hp => isLazyFree_write64_false _ _ p _ (isLazyFree_write64_false _ _ p _ hp)⟩
  have hs1_unch : ∀ p, ¬Within (s0.sp.toNat - 16) 16 p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hns; rw [hs1_mem']
    have h1 := read8_write64_ne_of_forall (s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (.gpr 29#5)))
      (s0.sp - 8#64) (s0.readReg64 (.gpr 30#5)) p fun k hk heq =>
      False.elim (bv_not_within_sub s0.sp p 8 8 16 k hns (by omega) (by omega) hk hSpRoom heq)
    rw [h1]
    exact read8_write64_ne_of_forall s0.mem (s0.sp - 16#64) (s0.readReg64 (.gpr 29#5)) p fun k hk heq =>
      False.elim (bv_not_within_sub s0.sp p 16 8 16 k hns (by omega) (by omega) hk hSpRoom heq)
  have hs1_load2 : prog.CodeLoaded s1.mem := by
    refine codeLoaded_of_mem_eq hLoad2 (fun j hj => ?_) (fun p => (hs1_perm p).1)
      (fun p hp => (hs1_perm p).2 hp)
    have hlen : prog.code.length = 24 := by
      dsimp only [prog]; rw [hw2]; exact ofWords_code_length c2Base arr2.toList
    exact hs1_unch _ (hDisjStack2 j (by omega))
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = valAddr := (hs1_reg 0#5).trans hx0
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = outAddr := (hs1_reg 1#5).trans hx1
  -- 1: add x29, sp, #0
  have hf1 : prog.fetchMem s1.mem s1.pc = some c2_1 := by
    rw [hs1_pc']; exact (hfetch 1 (by omega) s1.mem hs1_load2).trans dec_c2_1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = prog.evalInst c2_1 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_run, hs2_pc, hs2_sp, hs2_mem, _, _, hs2_reg⟩ := step_add_sp_gpr hs2
  have hs2_run' : s2.status = .Running := hs2_run.trans hs1_run'
  have hs2_pc' : s2.pc = c2Base + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc, hs1_pc', bv_pc_step]
  have hs2_sp' : s2.sp = s0.sp - 16#64 := hs2_sp.trans hs1_sp'
  have hs2_mem' : s2.mem = s1.mem := hs2_mem
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = valAddr := (hs2_reg 0#5 (by decide)).trans hs1_x0
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = outAddr := (hs2_reg 1#5 (by decide)).trans hs1_x1
  -- 2: add x0, x0, #48
  have hf2 : prog.fetchMem s2.mem s2.pc = some c2_2 := by
    rw [hs2_pc', hs2_mem']; exact (hfetch 2 (by omega) s1.mem hs1_load2).trans dec_c2_2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = prog.evalInst c2_2 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_run, hs3_pc, hs3_sp, hs3_mem, _, hs3_x0', hs3_reg⟩ := step_add_gpr_gpr hs3
  have hs3_run' : s3.status = .Running := hs3_run.trans hs2_run'
  have hs3_pc' : s3.pc = c2Base + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc, hs2_pc', bv_pc_step]
  have hs3_sp' : s3.sp = s0.sp - 16#64 := hs3_sp.trans hs2_sp'
  have hs3_mem' : s3.mem = s1.mem := hs3_mem.trans hs2_mem'
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = valAddr + 48#64 := by
    have h := hs3_x0' (by decide); rw [hs2_x0] at h; exact h
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = outAddr := (hs3_reg 1#5 (by decide)).trans hs2_x1
  -- 3: bl c3Base
  let c2_3 := Arm64.Instr.bl ((callImm (c2Base + 12#64) c3Base).signExtend 64 <<< 2)
  have hf3 : prog.fetchMem s3.mem s3.pc = some c2_3 := by
    rw [hs3_pc', hs3_mem']; exact (hfetch 3 (by omega) s1.mem hs1_load2).trans (decode_blWord _)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = prog.evalInst c2_3 s3 := ⟨_, rfl⟩
  obtain ⟨hs4_run, hs4_pc, hs4_sp, hs4_mem, _, hs4_x30, hs4_reg⟩ := step_bl hs4
  have hs4_run' : s4.status = .Running := hs4_run.trans hs3_run'
  have hs4_pc' : s4.pc = c3Base := by
    rw [hs4_pc, hs3_pc']; exact call_target_of_reach (c2Base + 12#64) c3Base hReach3
  have hs4_sp' : s4.sp = s0.sp - 16#64 := hs4_sp.trans hs3_sp'
  have hs4_mem' : s4.mem = s1.mem := hs4_mem.trans hs3_mem'
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = valAddr + 48#64 := (hs4_reg 0#5 (by decide)).trans hs3_x0
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = outAddr := (hs4_reg 1#5 (by decide)).trans hs3_x1
  have hs4_x30' : s4.readReg64 (.gpr 30#5) = c2Base + BitVec.ofNat 64 (4 * 4) := by
    rw [hs4_x30, hs3_pc', bv_pc_step]
  have hs4_load3 : (Arm64.Program.ofWords c3Base c3Words.toList).CodeLoaded s4.mem := by
    rw [hs4_mem']
    refine codeLoaded_of_mem_eq hLoad3 (fun j hj => ?_) (fun p => (hs1_perm p).1)
      (fun p hp => (hs1_perm p).2 hp)
    have hlen : (Arm64.Program.ofWords c3Base c3Words.toList).code.length = 24 :=
      ofWords_code_length c3Base c3Words.toList
    exact hs1_unch _ (hDisjStack3 j (by omega))
  have hs4_cr : s4.mem.canRead (valAddr + 48#64) 1 = true := by
    rw [hs4_mem']
    exact canRead_of_perm_mono (fun p => (hs1_perm p).1) (fun p hp => (hs1_perm p).2 hp) _ _ hCr
  have hs4_cw : s4.mem.canWrite outAddr 8 = true := by
    rw [hs4_mem', canWrite_of_perm_eq (fun p => (hs1_perm p).1)]; exact hCw
  obtain ⟨f3, evs3, hDw3, hf3_run, hf3_pc, hf3_sp, _, hf3_unch, hf3_perm, hf3_low, hf3_acc, hf3_len, hf3_tgt, hf3_kb⟩ :=
    c3_dwalk hs4_run' hs4_pc' hs4_load3 hs4_x0 hs4_x1 hOutFit hs4_cr hs4_cw hDisjOutCode3
  have hf3_pc' : f3.pc = c2Base + BitVec.ofNat 64 (4 * 4) := hf3_pc.trans hs4_x30'
  have hf3_sp' : f3.sp = s0.sp - 16#64 := hf3_sp.trans hs4_sp'
  have hf3_perm0 : ∀ p, f3.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → f3.mem.isLazyFree p = false) := by
    intro p
    refine ⟨(hf3_perm p).1.trans (hs4_mem' ▸ (hs1_perm p).1),
      fun hp => (hf3_perm p).2 (hs4_mem' ▸ (hs1_perm p).2 hp)⟩
  have hf3_unch_s1 : ∀ p, ¬Within outAddr.toNat 8 p → f3.mem.read8 p = s1.mem.read8 p := by
    intro p hnw; exact (hf3_unch p hnw).trans (by rw [hs4_mem'])
  have hf3_load2 : prog.CodeLoaded f3.mem := by
    refine codeLoaded_of_mem_eq hs1_load2 (fun j hj => ?_)
      (fun p => (hf3_perm p).1.trans (by rw [hs4_mem']))
      (fun p hp => (hf3_perm p).2 (by rw [hs4_mem']; exact hp))
    have hlen : prog.code.length = 24 := by
      dsimp only [prog]; rw [hw2]; exact ofWords_code_length c2Base arr2.toList
    exact hf3_unch_s1 _ (hDisjOutCode2 j (by omega))
  -- 4: ldp x29, x30, [sp], #16
  have hf3_spA : f3.spAligned = true := by
    unfold State.spAligned; rw [hf3_sp']
    exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 16 hSpMod (by decide) hSpRoom)
  have hf3_cr1 : f3.mem.canRead f3.sp 8 = true := by
    rw [hf3_sp']
    exact canRead_of_perm_mono (fun p => (hf3_perm0 p).1) (fun p hp => (hf3_perm0 p).2 hp) _ _
      (canRead8_of_stack0 hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
  have hf3_cr2 : f3.mem.canRead (f3.sp + 8#64) 8 = true := by
    rw [hf3_sp']
    exact canRead_of_perm_mono (fun p => (hf3_perm0 p).1) (fun p hp => (hf3_perm0 p).2 hp) _ _
      (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
  have hf4 : prog.fetchMem f3.mem f3.pc = some c2_4 := by
    rw [hf3_pc']; exact (hfetch 4 (by omega) f3.mem hf3_load2).trans dec_c2_4
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = prog.evalInst c2_4 f3 := ⟨_, rfl⟩
  obtain ⟨hs5_run, hs5_pc, hs5_sp, hs5_mem, _, hs5_x29', hs5_x30', _⟩ :=
    step_ldp_post_sp hs5 hf3_spA hf3_cr1 hf3_cr2 (by decide)
  have hs5_run' : s5.status = .Running := hs5_run.trans hf3_run
  have hs5_pc' : s5.pc = c2Base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc, hf3_pc', bv_pc_step]
  have hs5_sp' : s5.sp = s0.sp := by rw [hs5_sp, hf3_sp', bv_sub_add_cancel]
  have hs5_mem' : s5.mem = f3.mem := hs5_mem
  have hs5_x29 : s5.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) := by
    rw [hs5_x29' (by decide), hf3_sp']
    have h64 : f3.mem.read64 (s0.sp - 16#64) = s1.mem.read64 (s0.sp - 16#64) :=
      read64_eq_of_read8_eq fun j hj => hf3_unch_s1 _ (hDisjOutStack _ (bv_within_sub_off s0.sp 16 j hSpRoom (by omega)))
    rw [h64, hs1_mem']
    have h8 : ((s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (.gpr 29#5))).write64
        (s0.sp - 8#64) (s0.readReg64 (.gpr 30#5))).read64 (s0.sp - 16#64) =
        (s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (.gpr 29#5))).read64 (s0.sp - 16#64) :=
      read64_eq_of_read8_eq fun j hj => read8_write64_ne_of_forall _ _ _ _ fun k hk =>
        bv_disj_sub_slots s0.sp 16 8 hSpRoom (by decide) (by decide) j k hj hk
    rw [h8, read64_write64]
  have hs5_x30 : s5.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := by
    rw [hs5_x30' (by decide), hf3_sp', bv_sub_add_eq s0.sp 16 8 8 rfl]
    have h64 : f3.mem.read64 (s0.sp - 8#64) = s1.mem.read64 (s0.sp - 8#64) :=
      read64_eq_of_read8_eq fun j hj => hf3_unch_s1 _ (hDisjOutStack _
        (bv_within_sub_add_off s0.sp 8 j 16 hSpRoom (by omega) (by omega) (by omega)))
    rw [h64, hs1_mem', read64_write64]
  -- 5: ret x30
  have hf5 : prog.fetchMem s5.mem s5.pc = some c2_5 := by
    rw [hs5_pc', hs5_mem']; exact (hfetch 5 (by omega) f3.mem hf3_load2).trans dec_c2_5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = prog.evalInst c2_5 s5 := ⟨_, rfl⟩
  obtain ⟨hs6_run, hs6_pc, hs6_sp, hs6_mem, _, hs6_reg⟩ := step_ret hs6
  have hs6_run' : s6.status = .Running := hs6_run.trans hs5_run'
  have hs6_pc' : s6.pc = s0.readReg64 (.gpr 30#5) := hs6_pc.trans hs5_x30
  have hs6_sp' : s6.sp = s0.sp := hs6_sp.trans hs5_sp'
  have hs6_x29 : s6.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) := (hs6_reg 29#5).trans hs5_x29
  have hs6_mem' : s6.mem = f3.mem := hs6_mem.trans hs5_mem'
  have hs6_unch : ∀ p, ¬Within outAddr.toNat 8 p → ¬Within (s0.sp.toNat - 16) 16 p →
      s6.mem.read8 p = s0.mem.read8 p := by
    intro p hnw hns; rw [hs6_mem']; exact (hf3_unch_s1 p hnw).trans (hs1_unch p hns)
  have hs6_perm : ∀ p, s6.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s6.mem.isLazyFree p = false) := by
    intro p; rw [hs6_mem']; exact hf3_perm0 p
  let evsPost : List Event := [mkEvent c2_4 f3, mkEvent c2_5 s5]
  have dw5 : DWalk prog mkEvent 0 s5 s6 [mkEvent c2_5 s5] := dwalk_last hs5_run' hf5 rfl hs6 hs6_run'
  have hDwPost : DWalk prog mkEvent 0 f3 s6 evsPost := dwalk_flat hf3_run hf4 rfl rfl hs5 dw5
  have hDwCall : DWalk prog mkEvent 1 s4 s6 (evs3 ++ evsPost) :=
    dwalk_compose_call (k := 1) (Nat.le_refl 1) hDw3 hDwPost
  let evs : List Event := [mkEvent c2_0 s0, mkEvent c2_1 s1, mkEvent c2_2 s2, mkEvent c2_3 s3] ++ (evs3 ++ evsPost)
  have dw3 := dwalk_call_step hs3_run' hf3 (by simp [c2_3, isReturn]) (by simp [c2_3, isCall]) hs4 hDwCall
  have dw2 := dwalk_flat hs2_run' hf2 rfl rfl hs3 dw3
  have dw1 := dwalk_flat hs1_run' hf1 rfl rfl hs2 dw2
  have hDw : DWalk prog mkEvent 0 s0 s6 evs := dwalk_flat hRun hf0 rfl rfl hs1 dw1
  have hLow : ∀ ev ∈ evs, (s0.sp - ev.low).toNat ≤ 16 := by
    intro ev hev; dsimp only [evs, evsPost] at hev
    rcases List.mem_append.mp hev with hevPre | hevRest
    · rcases List.mem_cons.mp hevPre with rfl | hevPre
      · dsimp only [mkEvent]; rw [BitVec.sub_self]; simp
      rcases List.mem_cons.mp hevPre with rfl | hevPre
      · exact bv_sub_low_le s0.sp _ 16 16 hs1_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre
      · exact bv_sub_low_le s0.sp _ 16 16 hs2_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre
      · exact bv_sub_low_le s0.sp _ 16 16 hs3_sp' (by omega) (by decide)
      cases hevPre
    · rcases List.mem_append.mp hevRest with hev3 | hevP
      · exact bv_sub_low_le s0.sp _ 16 16 ((hf3_low ev hev3).trans hs4_sp') (by omega) (by decide)
      · rcases List.mem_cons.mp hevP with rfl | hevP
        · exact bv_sub_low_le s0.sp _ 16 16 hf3_sp' (by omega) (by decide)
        · rcases List.mem_cons.mp hevP with rfl | hevP
          · dsimp only [mkEvent]; rw [hs5_sp', BitVec.sub_self]; simp
          · cases hevP
  have hAcc : ∀ ev ∈ evs, ∀ acc ∈ ev.accesses,
      Within (s0.sp.toNat - 16) 16 acc.address ∨
      (acc.write = false ∧ acc.address = valAddr + 48#64 ∧ acc.bytes = 1) ∨
      (acc.write = true ∧ acc.address = outAddr ∧ acc.bytes = 8) := by
    intro ev hev acc hacc; dsimp only [evs, evsPost] at hev
    rcases List.mem_append.mp hev with hevPre | hevRest
    · rcases List.mem_cons.mp hevPre with rfl | hevPre
      · simp only [mkEvent, c2_0, dataAccesses, evalAddrMode, MemWidth.bytes,
          List.mem_cons, List.not_mem_nil, or_false] at hacc
        left; rcases hacc with rfl | rfl <;> (dsimp only [State.readReg64])
        · rw [hsp16_eq]; exact bv_within_sub_direct s0.sp 16 16 hSpRoom (by omega) (by omega)
        · rw [hsp16_eq, bv_sub_add_eq s0.sp 16 8 8 rfl]; exact bv_within_sub_direct s0.sp 16 8 hSpRoom (by omega) (by omega)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · simp [mkEvent, c2_1, dataAccesses] at hacc
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · simp [mkEvent, c2_2, dataAccesses] at hacc
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · simp [mkEvent, c2_3, dataAccesses] at hacc
      cases hevPre
    · rcases List.mem_append.mp hevRest with hev3 | hevP
      · rcases hf3_acc ev hev3 acc hacc with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rcases List.mem_cons.mp hevP with rfl | hevP
        · simp only [mkEvent, c2_4, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hacc
          left; rcases hacc with rfl | rfl <;> (dsimp only [State.readReg64]; rw [hf3_sp'])
          · exact bv_within_sub_direct s0.sp 16 16 hSpRoom (by omega) (by omega)
          · rw [bv_sub_add_eq s0.sp 16 8 8 rfl]; exact bv_within_sub_direct s0.sp 16 8 hSpRoom (by omega) (by omega)
        · rcases List.mem_cons.mp hevP with rfl | hevP
          · simp only [mkEvent, c2_5, dataAccesses, List.not_mem_nil] at hacc
          · cases hevP
  have hLen : evs.length = 12 := by
    dsimp only [evs, evsPost]; simp [hf3_len]
  have hTgt : evs.filterMap Event.target = [c3Base] := by
    dsimp only [evs, evsPost]
    rw [List.filterMap_append, List.filterMap_append]
    have ht0 : (mkEvent c2_0 s0).target = none := by simp [mkEvent, c2_0]
    have ht1 : (mkEvent c2_1 s1).target = none := by simp [mkEvent, c2_1]
    have ht2 : (mkEvent c2_2 s2).target = none := by simp [mkEvent, c2_2]
    have ht3 : (mkEvent c2_3 s3).target = some c3Base := by
      simp only [mkEvent, c2_3]
      rw [hs3_pc', show c2Base + BitVec.ofNat 64 (4 * 3) = c2Base + 12#64 from by bv_omega]
      exact congrArg some (call_target_of_reach _ _ hReach3)
    have ht4 : (mkEvent c2_4 f3).target = none := by simp [mkEvent, c2_4]
    have ht5 : (mkEvent c2_5 s5).target = none := by simp [mkEvent, c2_5]
    simp [ht0, ht1, ht2, ht3, ht4, ht5, hf3_tgt]
  have hKb : ∀ keep, (∀ p, Within (s0.sp.toNat - 16) 16 p → keep p = false) →
      keepBytes keep false evs = [valAddr + 48#64].filter keep ∧
      keepBytes keep true evs = (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep := by
    intro keep hkeep
    have hpre : ∀ w, keepBytes keep w [mkEvent c2_0 s0, mkEvent c2_1 s1, mkEvent c2_2 s2, mkEvent c2_3 s3] = [] := by
      intro w
      rw [keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
            simp only [mkEvent, c2_0, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_cons, List.not_mem_nil, or_false] at hacc
            rcases hacc with rfl | rfl
            · exact filter_stack_drop (n := 16) (a := 16) hkeep hSpRoom (by omega) (by omega) hsp16_eq rfl
            · exact filter_stack_drop (n := 16) (a := 8) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hsp16_eq, bv_sub_add_eq s0.sp 16 8 8 rfl]) rfl),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, c2_1, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, c2_2, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, c2_3, dataAccesses]),
          keepBytes_nil]
    have hpost : ∀ w, keepBytes keep w evsPost = [] := by
      intro w; dsimp only [evsPost]
      rw [keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
            simp only [mkEvent, c2_4, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false] at hacc
            rcases hacc with rfl | rfl
            · exact filter_stack_drop (n := 16) (a := 16) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hf3_sp']) rfl
            · exact filter_stack_drop (n := 16) (a := 8) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hf3_sp', bv_sub_add_eq s0.sp 16 8 8 rfl]) rfl),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, c2_5, dataAccesses]),
          keepBytes_nil]
    refine ⟨?_, ?_⟩
    · dsimp only [evs]
      rw [keepBytes_append, keepBytes_append, hpre false, hpost false, (hf3_kb keep).1]
      simp
    · dsimp only [evs]
      rw [keepBytes_append, keepBytes_append, hpre true, hpost true, (hf3_kb keep).2]
      simp
  exact ⟨s6, evs, hDw, hs6_run', hs6_pc', hs6_sp', hs6_x29, hs6_unch, hs6_perm, hLow, hAcc, hLen, hTgt, hKb⟩

private theorem gmb_dwalk {gmbBase c2Base c3Base : BitVec 64} {s0 : Arm64.State}
    {valAddr outAddr : BitVec 64}
    (hRun : s0.status = .Running)
    (hPc : s0.pc = gmbBase)
    (hReach2 : CallReach (gmbBase + 16#64) c2Base)
    (hReach3 : CallReach (c2Base + 12#64) c3Base)
    (hLoadG : (Arm64.Program.ofWords gmbBase
      (Lantern.Proofs.ARM64.lantern_get_max_effective_balance.linkedWords gmbBase c2Base)).CodeLoaded s0.mem)
    (hLoad2 : (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded s0.mem)
    (hLoad3 : (Arm64.Program.ofWords c3Base c3Words.toList).CodeLoaded s0.mem)
    (hx0 : s0.readReg64 (.gpr 0#5) = valAddr)
    (hx1 : s0.readReg64 (.gpr 1#5) = outAddr)
    (hOutFit : Fits outAddr.toNat 8)
    (hSpMod : s0.sp.toNat % 16 = 0)
    (hSpRoom : 48 ≤ s0.sp.toNat)
    (hStackPerm : ∀ j < 48,
      s0.mem.canRead (s0.sp - 48#64 + BitVec.ofNat 64 j) 1 = true ∧
      s0.mem.canWrite (s0.sp - 48#64 + BitVec.ofNat 64 j) 1 = true)
    (hCr : s0.mem.canRead (valAddr + 48#64) 1 = true)
    (hCw : s0.mem.canWrite outAddr 8 = true)
    (hDisjStackG : ∀ j < 76, ¬Within (s0.sp.toNat - 48) 48 (gmbBase + BitVec.ofNat 64 j))
    (hDisjStack2 : ∀ j < 24, ¬Within (s0.sp.toNat - 48) 48 (c2Base + BitVec.ofNat 64 j))
    (hDisjStack3 : ∀ j < 24, ¬Within (s0.sp.toNat - 48) 48 (c3Base + BitVec.ofNat 64 j))
    (hDisjOutStack : ∀ p, Within (s0.sp.toNat - 48) 48 p → ¬Within outAddr.toNat 8 p)
    (hDisjOutCodeG : ∀ j < 76, ¬Within outAddr.toNat 8 (gmbBase + BitVec.ofNat 64 j))
    (_hDisjOutCode2 : ∀ j < 24, ¬Within outAddr.toNat 8 (c2Base + BitVec.ofNat 64 j))
    (_hDisjOutCode3 : ∀ j < 24, ¬Within outAddr.toNat 8 (c3Base + BitVec.ofNat 64 j)) :
    ∃ f evs,
      DWalk (Arm64.Program.ofWords gmbBase
        (Lantern.Proofs.ARM64.lantern_get_max_effective_balance.linkedWords gmbBase c2Base))
        mkEvent 0 s0 f evs ∧
      f.status = .Running ∧
      f.pc = s0.readReg64 (.gpr 30#5) ∧
      f.sp = s0.sp ∧
      f.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) ∧
      (∀ p, f.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
      (∀ ev ∈ evs, (s0.sp - ev.low).toNat ≤ 48) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses,
        Within (s0.sp.toNat - 48) 48 acc.address ∨
        (acc.write = false ∧ acc.address = valAddr + 48#64 ∧ acc.bytes = 1) ∨
        (acc.write = true ∧ acc.address = outAddr ∧ acc.bytes = 8)) ∧
      evs.length = 31 ∧
      evs.filterMap Event.target = [c2Base, c3Base] ∧
      (∀ keep, (∀ p, Within (s0.sp.toNat - 48) 48 p → keep p = false) →
        keepBytes keep false evs = [valAddr + 48#64].filter keep ∧
        keepBytes keep true evs = (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep) := by
  let wG := Lantern.Proofs.ARM64.lantern_get_max_effective_balance.linkedWords gmbBase c2Base
  let prog := Arm64.Program.ofWords gmbBase wG
  let arrG : Array (BitVec 32) :=
    #[gmbWords[0], gmbWords[1], gmbWords[2], gmbWords[3], blWord (callImm (gmbBase + 16#64) c2Base),
      gmbWords[5], gmbWords[6], gmbWords[7], gmbWords[8], gmbWords[9], gmbWords[10], gmbWords[11],
      gmbWords[12], gmbWords[13], gmbWords[14], gmbWords[15], gmbWords[16], gmbWords[17], gmbWords[18]]
  have hwG : wG = arrG.toList := rfl
  have hfetch (idx : Nat) (hi : idx < 19) (m : Arm64.Memory) (hl : prog.CodeLoaded m) :
      prog.fetchMem m (gmbBase + BitVec.ofNat 64 (4 * idx)) = decode arrG[idx] := by
    have hl' : (Arm64.Program.ofWords gmbBase arrG.toList).CodeLoaded m := by rw [← hwG]; exact hl
    have hf := fetch_word_at gmbBase arrG m hl' ⟨idx, hi⟩
    rw [← hwG] at hf; exact hf
  have hSpA : s0.spAligned = true := spAligned_of_mod16 s0.sp hSpMod
  have hsp32_eq : s0.sp + (-32#64 : BitVec 64) = s0.sp - 32#64 := bv_add_neg s0.sp 32 (by decide)
  have hcwA : s0.mem.canWrite (s0.sp - 32#64) 8 = true := by
    rw [← bv_sub_add_eq s0.sp 48 16 32 rfl]
    exact canWrite8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hcwB : s0.mem.canWrite (s0.sp - 32#64 + 8#64) 8 = true := by
    rw [bv_sub_add_eq s0.sp 32 8 24 rfl, ← bv_sub_add_eq s0.sp 48 24 24 rfl]
    exact canWrite8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  -- 0: stp x29, x30, [sp, #-32]!
  have hf0 : prog.fetchMem s0.mem s0.pc = some gmb_0 := by
    have h := hfetch 0 (by omega) s0.mem hLoadG
    rw [show gmbBase + BitVec.ofNat 64 (4 * 0) = gmbBase from BitVec.add_zero _] at h
    rw [hPc]; exact h.trans dec_gmb_0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = prog.evalInst gmb_0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_run, hs1_pc, hs1_sp, hs1_mem, _, hs1_reg⟩ :=
    step_stp_pre_sp hs1 hSpA (by rw [hsp32_eq]; exact hcwA) (by rw [hsp32_eq]; exact hcwB)
  have hs1_run' : s1.status = .Running := hs1_run.trans hRun
  have hs1_pc' : s1.pc = gmbBase + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc, hPc]
  have hs1_sp' : s1.sp = s0.sp - 32#64 := hs1_sp.trans hsp32_eq
  have hs1_mem' : s1.mem = (s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (.gpr 29#5))).write64
      (s0.sp - 24#64) (s0.readReg64 (.gpr 30#5)) := by
    rw [hsp32_eq, bv_sub_add_eq s0.sp 32 8 24 rfl] at hs1_mem
    exact hs1_mem
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false) := by
    intro p; rw [hs1_mem']
    exact ⟨(perm_write64 _ _ p _).trans (perm_write64 _ _ p _),
      fun hp => isLazyFree_write64_false _ _ p _ (isLazyFree_write64_false _ _ p _ hp)⟩
  have hs1_unch48 : ∀ p, ¬Within (s0.sp.toNat - 48) 48 p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hns; rw [hs1_mem']
    have h1 := read8_write64_ne_of_forall (s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (.gpr 29#5)))
      (s0.sp - 24#64) (s0.readReg64 (.gpr 30#5)) p fun k hk heq =>
      False.elim (bv_not_within_sub s0.sp p 24 8 48 k hns (by omega) (by omega) hk hSpRoom heq)
    rw [h1]
    exact read8_write64_ne_of_forall s0.mem (s0.sp - 32#64) (s0.readReg64 (.gpr 29#5)) p fun k hk heq =>
      False.elim (bv_not_within_sub s0.sp p 32 8 48 k hns (by omega) (by omega) hk hSpRoom heq)
  have hs1_loadG : prog.CodeLoaded s1.mem := by
    refine codeLoaded_of_mem_eq hLoadG (fun j hj => ?_) (fun p => (hs1_perm p).1)
      (fun p hp => (hs1_perm p).2 hp)
    have hlen : prog.code.length = 76 := by
      dsimp only [prog]; rw [hwG]; exact ofWords_code_length gmbBase arrG.toList
    exact hs1_unch48 _ (hDisjStackG j (by omega))
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = valAddr := (hs1_reg 0#5).trans hx0
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = outAddr := (hs1_reg 1#5).trans hx1
  -- 1: add x29, sp, #0
  have hf1 : prog.fetchMem s1.mem s1.pc = some gmb_1 := by
    rw [hs1_pc']; exact (hfetch 1 (by omega) s1.mem hs1_loadG).trans dec_gmb_1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = prog.evalInst gmb_1 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_run, hs2_pc, hs2_sp, hs2_mem, _, _, hs2_reg⟩ := step_add_sp_gpr hs2
  have hs2_run' : s2.status = .Running := hs2_run.trans hs1_run'
  have hs2_pc' : s2.pc = gmbBase + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc, hs1_pc', bv_pc_step]
  have hs2_sp' : s2.sp = s0.sp - 32#64 := hs2_sp.trans hs1_sp'
  have hs2_mem' : s2.mem = s1.mem := hs2_mem
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = valAddr := (hs2_reg 0#5 (by decide)).trans hs1_x0
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = outAddr := (hs2_reg 1#5 (by decide)).trans hs1_x1
  -- 2: str x1, [sp, #16]
  have hs2_spA : s2.spAligned = true := by
    unfold State.spAligned; rw [hs2_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 32 hSpMod (by decide) (by omega))
  have hs2_cw16 : s2.mem.canWrite (s2.sp + 16#64) 8 = true := by
    rw [hs2_sp', hs2_mem', canWrite_of_perm_eq (fun p => (hs1_perm p).1),
      bv_sub_add_eq s0.sp 32 16 16 rfl, ← bv_sub_add_eq s0.sp 48 32 16 rfl]
    exact canWrite8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hf2 : prog.fetchMem s2.mem s2.pc = some gmb_2 := by
    rw [hs2_pc', hs2_mem']; exact (hfetch 2 (by omega) s1.mem hs1_loadG).trans dec_gmb_2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = prog.evalInst gmb_2 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_run, hs3_pc, hs3_sp, hs3_mem, _, hs3_reg⟩ := step_str_offset_sp hs3 hs2_spA hs2_cw16
  have hs3_run' : s3.status = .Running := hs3_run.trans hs2_run'
  have hs3_pc' : s3.pc = gmbBase + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc, hs2_pc', bv_pc_step]
  have hs3_sp' : s3.sp = s0.sp - 32#64 := hs3_sp.trans hs2_sp'
  have hs3_mem' : s3.mem = s1.mem.write64 (s0.sp - 16#64) outAddr := by
    rw [hs2_sp', hs2_mem', bv_sub_add_eq s0.sp 32 16 16 rfl, hs2_x1] at hs3_mem; exact hs3_mem
  have hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false) := by
    intro p; rw [hs3_mem']
    exact ⟨(perm_write64 _ _ p _).trans (hs1_perm p).1,
      fun hp => isLazyFree_write64_false _ _ p _ ((hs1_perm p).2 hp)⟩
  have hs3_unch_s1 : ∀ p, ¬Within (s0.sp.toNat - 16) 8 p → s3.mem.read8 p = s1.mem.read8 p := by
    intro p hns; rw [hs3_mem']
    exact read8_write64_ne_of_forall s1.mem (s0.sp - 16#64) outAddr p fun k hk heq =>
      hns (bv_within_sub_8 s0.sp p 16 48 k hSpRoom (by omega) (by omega) hk heq)
  have hs3_unch48 : ∀ p, ¬Within (s0.sp.toNat - 48) 48 p → s3.mem.read8 p = s0.mem.read8 p := by
    intro p hns
    exact (hs3_unch_s1 p (fun h16 => hns (by unfold Within at h16 ⊢; omega))).trans (hs1_unch48 p hns)
  have hs3_loadG : prog.CodeLoaded s3.mem := by
    refine codeLoaded_of_mem_eq hLoadG (fun j hj => ?_) (fun p => (hs3_perm p).1)
      (fun p hp => (hs3_perm p).2 hp)
    have hlen : prog.code.length = 76 := by
      dsimp only [prog]; rw [hwG]; exact ofWords_code_length gmbBase arrG.toList
    exact hs3_unch48 _ (hDisjStackG j (by omega))
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = valAddr := (hs3_reg 0#5).trans hs2_x0
  -- 3: add x1, sp, #24
  have hf3 : prog.fetchMem s3.mem s3.pc = some gmb_3 := by
    rw [hs3_pc']; exact (hfetch 3 (by omega) s3.mem hs3_loadG).trans dec_gmb_3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = prog.evalInst gmb_3 s3 := ⟨_, rfl⟩
  obtain ⟨hs4_run, hs4_pc, hs4_sp, hs4_mem, _, hs4_x1', hs4_reg⟩ := step_add_sp_gpr hs4
  have hs4_run' : s4.status = .Running := hs4_run.trans hs3_run'
  have hs4_pc' : s4.pc = gmbBase + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc, hs3_pc', bv_pc_step]
  have hs4_sp' : s4.sp = s0.sp - 32#64 := hs4_sp.trans hs3_sp'
  have hs4_mem' : s4.mem = s3.mem := hs4_mem
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = valAddr := (hs4_reg 0#5 (by decide)).trans hs3_x0
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = s0.sp - 8#64 := by
    have h := hs4_x1' (by decide)
    have heq : BitVec.zeroExtend 64 24#12 = BitVec.ofNat 64 24 := rfl
    rw [hs3_sp', heq, bv_sub_add_eq s0.sp 32 24 8 rfl] at h
    exact h
  -- 4: bl c2Base
  let gmb_4 := Arm64.Instr.bl ((callImm (gmbBase + 16#64) c2Base).signExtend 64 <<< 2)
  have hf4 : prog.fetchMem s4.mem s4.pc = some gmb_4 := by
    rw [hs4_pc', hs4_mem']; exact (hfetch 4 (by omega) s3.mem hs3_loadG).trans (decode_blWord _)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = prog.evalInst gmb_4 s4 := ⟨_, rfl⟩
  obtain ⟨hs5_run, hs5_pc, hs5_sp, hs5_mem, _, hs5_x30, hs5_reg⟩ := step_bl hs5
  have hs5_run' : s5.status = .Running := hs5_run.trans hs4_run'
  have hs5_pc' : s5.pc = c2Base := by
    rw [hs5_pc, hs4_pc']; exact call_target_of_reach (gmbBase + 16#64) c2Base hReach2
  have hs5_sp' : s5.sp = s0.sp - 32#64 := hs5_sp.trans hs4_sp'
  have hs5_mem' : s5.mem = s3.mem := hs5_mem.trans hs4_mem'
  have hs5_x0 : s5.readReg64 (.gpr 0#5) = valAddr := (hs5_reg 0#5 (by decide)).trans hs4_x0
  have hs5_x1 : s5.readReg64 (.gpr 1#5) = s0.sp - 8#64 := (hs5_reg 1#5 (by decide)).trans hs4_x1
  have hs5_x30' : s5.readReg64 (.gpr 30#5) = gmbBase + BitVec.ofNat 64 (4 * 5) := by
    rw [hs5_x30, hs4_pc', bv_pc_step]
  -- Call c2_dwalk at s5 with outAddr := s0.sp - 8#64
  have hs5_load2 : (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded s5.mem := by
    rw [hs5_mem']
    refine codeLoaded_of_mem_eq hLoad2 (fun j hj => ?_) (fun p => (hs3_perm p).1)
      (fun p hp => (hs3_perm p).2 hp)
    have hlen : (Arm64.Program.ofWords c2Base
        (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).code.length = 24 :=
      ofWords_code_length c2Base _
    exact hs3_unch48 _ (hDisjStack2 j (by omega))
  have hs5_load3 : (Arm64.Program.ofWords c3Base c3Words.toList).CodeLoaded s5.mem := by
    rw [hs5_mem']
    refine codeLoaded_of_mem_eq hLoad3 (fun j hj => ?_) (fun p => (hs3_perm p).1)
      (fun p hp => (hs3_perm p).2 hp)
    have hlen : (Arm64.Program.ofWords c3Base c3Words.toList).code.length = 24 :=
      ofWords_code_length c3Base c3Words.toList
    exact hs3_unch48 _ (hDisjStack3 j (by omega))
  have hs5_spMod : s5.sp.toNat % 16 = 0 := by
    rw [hs5_sp']; exact bv_sp_mod16 s0.sp 32 hSpMod (by decide) (by omega)
  have hs5_spRoom : 16 ≤ s5.sp.toNat := by
    rw [hs5_sp']; exact bv_sub_ge s0.sp 32 16 hSpRoom
  have hs5_stackPerm : ∀ j < 16,
      s5.mem.canRead (s5.sp - 16#64 + BitVec.ofNat 64 j) 1 = true ∧
      s5.mem.canWrite (s5.sp - 16#64 + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    rw [hs5_sp', hs5_mem', bv_sub_sub_eq s0.sp 32 16]
    refine ⟨canRead_of_perm_mono (fun p => (hs3_perm p).1) (fun p hp => (hs3_perm p).2 hp) _ _ (hStackPerm j (by omega)).1, ?_⟩
    rw [canWrite_of_perm_eq (fun p => (hs3_perm p).1)]
    exact (hStackPerm j (by omega)).2
  have hs5_cr : s5.mem.canRead (valAddr + 48#64) 1 = true := by
    rw [hs5_mem']; exact canRead_of_perm_mono (fun p => (hs3_perm p).1) (fun p hp => (hs3_perm p).2 hp) _ _ hCr
  have hs5_cw : s5.mem.canWrite (s0.sp - 8#64) 8 = true := by
    rw [hs5_mem', canWrite_of_perm_eq (fun p => (hs3_perm p).1), ← bv_sub_add_eq s0.sp 48 40 8 rfl]
    exact canWrite8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hs5_disjS2 : ∀ j < 24, ¬Within (s5.sp.toNat - 16) 16 (c2Base + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hDisjStack2 j hj; rw [hs5_sp'] at hw
    exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hw (by omega)
  have hs5_disjS3 : ∀ j < 24, ¬Within (s5.sp.toNat - 16) 16 (c3Base + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hDisjStack3 j hj; rw [hs5_sp'] at hw
    exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hw (by omega)
  have hs5_disjOS : ∀ p, Within (s5.sp.toNat - 16) 16 p → ¬Within (s0.sp - 8#64).toNat 8 p := by
    intro p hp hw; rw [hs5_sp'] at hp
    have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64)] at hp
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)] at hw
    have h1 : (2 ^ 64 - 32 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 32 := by omega
    have h2 : (2 ^ 64 - 8 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 8 := by omega
    rw [h1] at hp; rw [h2] at hw
    unfold Within at hp hw; omega
  have hs5_disjOC2 : ∀ j < 24, ¬Within (s0.sp - 8#64).toNat 8 (c2Base + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hDisjStack2 j hj
    have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)] at hw
    have h2 : (2 ^ 64 - 8 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 8 := by omega
    rw [h2] at hw; unfold Within at hw ⊢; omega
  have hs5_disjOC3 : ∀ j < 24, ¬Within (s0.sp - 8#64).toNat 8 (c3Base + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hDisjStack3 j hj
    have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)] at hw
    have h2 : (2 ^ 64 - 8 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 8 := by omega
    rw [h2] at hw; unfold Within at hw ⊢; omega
  have hs5_outFit : Fits (s0.sp - 8#64).toNat 8 := by
    unfold Fits; have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)]
    have h2 : (2 ^ 64 - 8 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 8 := by omega
    rw [h2]; omega
  obtain ⟨f2, evs2, hDw2, hf2_run, hf2_pc, hf2_sp, _, hf2_unch, hf2_perm, hf2_low, hf2_acc, hf2_len, hf2_tgt, hf2_kb⟩ :=
    c2_dwalk hs5_run' hs5_pc' hReach3 hs5_load2 hs5_load3 hs5_x0 hs5_x1 hs5_outFit
      hs5_spMod hs5_spRoom hs5_stackPerm hs5_cr hs5_cw hs5_disjS2 hs5_disjS3 hs5_disjOS
      hs5_disjOC2 hs5_disjOC3
  have hf2_pc' : f2.pc = gmbBase + BitVec.ofNat 64 (4 * 5) := hf2_pc.trans hs5_x30'
  have hf2_sp' : f2.sp = s0.sp - 32#64 := hf2_sp.trans hs5_sp'
  have hf2_perm0 : ∀ p, f2.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → f2.mem.isLazyFree p = false) := by
    intro p
    refine ⟨(hf2_perm p).1.trans (hs5_mem' ▸ (hs3_perm p).1),
      fun hp => (hf2_perm p).2 (hs5_mem' ▸ (hs3_perm p).2 hp)⟩
  have hf2_unch_s3 : ∀ p, ¬Within (s0.sp - 8#64).toNat 8 p → ¬Within (s0.sp.toNat - 48) 16 p →
      f2.mem.read8 p = s3.mem.read8 p := by
    intro p hnw hns
    have hns' : ¬Within (s5.sp.toNat - 16) 16 p := by
      rw [hs5_sp']; have hlt := s0.sp.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64)]
      have h1 : (2 ^ 64 - 32 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 32 := by omega
      rw [h1]; unfold Within at hns ⊢; omega
    exact (hf2_unch p hnw hns').trans (hs5_mem' ▸ rfl)
  have hf2_unch48 : ∀ p, ¬Within (s0.sp.toNat - 48) 48 p → f2.mem.read8 p = s0.mem.read8 p := by
    intro p hns
    have hlt := s0.sp.isLt
    have hnw : ¬Within (s0.sp - 8#64).toNat 8 p := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)]
      have h2 : (2 ^ 64 - 8 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 8 := by omega
      rw [h2]; unfold Within at hns ⊢; omega
    have hns16 : ¬Within (s0.sp.toNat - 48) 16 p := by unfold Within at hns ⊢; omega
    exact (hf2_unch_s3 p hnw hns16).trans (hs3_unch48 p hns)
  have hf2_loadG : prog.CodeLoaded f2.mem := by
    refine codeLoaded_of_mem_eq hs3_loadG (fun j hj => ?_)
      (fun p => (hf2_perm p).1.trans (hs5_mem' ▸ rfl))
      (fun p hp => (hf2_perm p).2 (hs5_mem' ▸ hp))
    have hlen : prog.code.length = 76 := by
      dsimp only [prog]; rw [hwG]; exact ofWords_code_length gmbBase arrG.toList
    exact (hf2_unch48 _ (hDisjStackG j (by omega))).trans (hs3_unch48 _ (hDisjStackG j (by omega))).symm
  -- 5..14: straight-line gmb_5..gmb_14
  have hf2_spA : f2.spAligned = true := by
    unfold State.spAligned; rw [hf2_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 32 hSpMod (by decide) (by omega))
  have hf2_cr24 : f2.mem.canRead (f2.sp + 24#64) 8 = true := by
    rw [hf2_sp', bv_sub_add_eq s0.sp 32 24 8 rfl, ← bv_sub_add_eq s0.sp 48 40 8 rfl]
    exact canRead_of_perm_mono (fun p => (hf2_perm0 p).1) (fun p hp => (hf2_perm0 p).2 hp) _ _
      (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
  have hf5 : prog.fetchMem f2.mem f2.pc = some gmb_5 := by
    rw [hf2_pc']; exact (hfetch 5 (by omega) f2.mem hf2_loadG).trans dec_gmb_5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = prog.evalInst gmb_5 f2 := ⟨_, rfl⟩
  obtain ⟨hs6_run, hs6_pc, hs6_sp, hs6_mem, _, _, _⟩ := step_ldr_offset_sp hs6 hf2_spA hf2_cr24
  have hs6_run' : s6.status = .Running := hs6_run.trans hf2_run
  have hs6_pc' : s6.pc = gmbBase + BitVec.ofNat 64 (4 * 6) := by rw [hs6_pc, hf2_pc', bv_pc_step]
  -- 6..11: movz/movk x3, x4
  have hf6 : prog.fetchMem s6.mem s6.pc = some gmb_6 := by
    rw [hs6_pc', hs6_mem]; exact (hfetch 6 (by omega) f2.mem hf2_loadG).trans dec_gmb_6
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = prog.evalInst gmb_6 s6 := ⟨_, rfl⟩
  obtain ⟨hs7_run, hs7_pc, hs7_sp, hs7_mem, _, _, _⟩ := step_moveWide_gpr hs7
  have hs7_run' : s7.status = .Running := hs7_run.trans hs6_run'
  have hs7_pc' : s7.pc = gmbBase + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc, hs6_pc', bv_pc_step]
  have hf7 : prog.fetchMem s7.mem s7.pc = some gmb_7 := by
    rw [hs7_pc', hs7_mem, hs6_mem]; exact (hfetch 7 (by omega) f2.mem hf2_loadG).trans dec_gmb_7
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = prog.evalInst gmb_7 s7 := ⟨_, rfl⟩
  obtain ⟨hs8_run, hs8_pc, hs8_sp, hs8_mem, _, _, _⟩ := step_moveWide_gpr hs8
  have hs8_run' : s8.status = .Running := hs8_run.trans hs7_run'
  have hs8_pc' : s8.pc = gmbBase + BitVec.ofNat 64 (4 * 8) := by rw [hs8_pc, hs7_pc', bv_pc_step]
  have hf8 : prog.fetchMem s8.mem s8.pc = some gmb_8 := by
    rw [hs8_pc', hs8_mem, hs7_mem, hs6_mem]; exact (hfetch 8 (by omega) f2.mem hf2_loadG).trans dec_gmb_8
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = prog.evalInst gmb_8 s8 := ⟨_, rfl⟩
  obtain ⟨hs9_run, hs9_pc, hs9_sp, hs9_mem, _, _, _⟩ := step_moveWide_gpr hs9
  have hs9_run' : s9.status = .Running := hs9_run.trans hs8_run'
  have hs9_pc' : s9.pc = gmbBase + BitVec.ofNat 64 (4 * 9) := by rw [hs9_pc, hs8_pc', bv_pc_step]
  have hf9 : prog.fetchMem s9.mem s9.pc = some gmb_9 := by
    rw [hs9_pc', hs9_mem, hs8_mem, hs7_mem, hs6_mem]; exact (hfetch 9 (by omega) f2.mem hf2_loadG).trans dec_gmb_9
  obtain ⟨s10, hs10⟩ : ∃ s10, s10 = prog.evalInst gmb_9 s9 := ⟨_, rfl⟩
  obtain ⟨hs10_run, hs10_pc, hs10_sp, hs10_mem, _, _, _⟩ := step_moveWide_gpr hs10
  have hs10_run' : s10.status = .Running := hs10_run.trans hs9_run'
  have hs10_pc' : s10.pc = gmbBase + BitVec.ofNat 64 (4 * 10) := by rw [hs10_pc, hs9_pc', bv_pc_step]
  have hf10 : prog.fetchMem s10.mem s10.pc = some gmb_10 := by
    rw [hs10_pc', hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem]
    exact (hfetch 10 (by omega) f2.mem hf2_loadG).trans dec_gmb_10
  obtain ⟨s11, hs11⟩ : ∃ s11, s11 = prog.evalInst gmb_10 s10 := ⟨_, rfl⟩
  obtain ⟨hs11_run, hs11_pc, hs11_sp, hs11_mem, _, _, _⟩ := step_moveWide_gpr hs11
  have hs11_run' : s11.status = .Running := hs11_run.trans hs10_run'
  have hs11_pc' : s11.pc = gmbBase + BitVec.ofNat 64 (4 * 11) := by rw [hs11_pc, hs10_pc', bv_pc_step]
  have hf11 : prog.fetchMem s11.mem s11.pc = some gmb_11 := by
    rw [hs11_pc', hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem]
    exact (hfetch 11 (by omega) f2.mem hf2_loadG).trans dec_gmb_11
  obtain ⟨s12, hs12⟩ : ∃ s12, s12 = prog.evalInst gmb_11 s11 := ⟨_, rfl⟩
  obtain ⟨hs12_run, hs12_pc, hs12_sp, hs12_mem, _, _, _⟩ := step_moveWide_gpr hs12
  have hs12_run' : s12.status = .Running := hs12_run.trans hs11_run'
  have hs12_pc' : s12.pc = gmbBase + BitVec.ofNat 64 (4 * 12) := by rw [hs12_pc, hs11_pc', bv_pc_step]
  -- 12: subs xzr, x2, #0
  have hf12 : prog.fetchMem s12.mem s12.pc = some gmb_12 := by
    rw [hs12_pc', hs12_mem, hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem]
    exact (hfetch 12 (by omega) f2.mem hf2_loadG).trans dec_gmb_12
  obtain ⟨s13, hs13⟩ : ∃ s13, s13 = prog.evalInst gmb_12 s12 := ⟨_, rfl⟩
  obtain ⟨hs13_run, hs13_pc, hs13_sp, hs13_mem, _⟩ := step_subsImm_xzr hs13
  have hs13_run' : s13.status = .Running := hs13_run.trans hs12_run'
  have hs13_pc' : s13.pc = gmbBase + BitVec.ofNat 64 (4 * 13) := by rw [hs13_pc, hs12_pc', bv_pc_step]
  -- 13: csel x3, x3, x4, ne
  have hf13 : prog.fetchMem s13.mem s13.pc = some gmb_13 := by
    rw [hs13_pc', hs13_mem, hs12_mem, hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem]
    exact (hfetch 13 (by omega) f2.mem hf2_loadG).trans dec_gmb_13
  obtain ⟨s14, hs14⟩ : ∃ s14, s14 = prog.evalInst gmb_13 s13 := ⟨_, rfl⟩
  obtain ⟨hs14_run, hs14_pc, hs14_sp, hs14_mem, _, _, _⟩ := step_condSelect_gpr hs14
  have hs14_run' : s14.status = .Running := hs14_run.trans hs13_run'
  have hs14_pc' : s14.pc = gmbBase + BitVec.ofNat 64 (4 * 14) := by rw [hs14_pc, hs13_pc', bv_pc_step]
  have hs14_sp' : s14.sp = s0.sp - 32#64 := by
    rw [hs14_sp, hs13_sp, hs12_sp, hs11_sp, hs10_sp, hs9_sp, hs8_sp, hs7_sp, hs6_sp, hf2_sp']
  have hs14_mem' : s14.mem = f2.mem := by
    rw [hs14_mem, hs13_mem, hs12_mem, hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem]
  -- 14: ldr x1, [sp, #16]
  have hs14_spA : s14.spAligned = true := by
    unfold State.spAligned; rw [hs14_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 32 hSpMod (by decide) (by omega))
  have hs14_cr16 : s14.mem.canRead (s14.sp + 16#64) 8 = true := by
    rw [hs14_sp', hs14_mem', bv_sub_add_eq s0.sp 32 16 16 rfl, ← bv_sub_add_eq s0.sp 48 32 16 rfl]
    exact canRead_of_perm_mono (fun p => (hf2_perm0 p).1) (fun p hp => (hf2_perm0 p).2 hp) _ _
      (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
  have hf14 : prog.fetchMem s14.mem s14.pc = some gmb_14 := by
    rw [hs14_pc', hs14_mem']; exact (hfetch 14 (by omega) f2.mem hf2_loadG).trans dec_gmb_14
  obtain ⟨s15, hs15⟩ : ∃ s15, s15 = prog.evalInst gmb_14 s14 := ⟨_, rfl⟩
  obtain ⟨hs15_run, hs15_pc, hs15_sp, hs15_mem, _, hs15_x1', _⟩ := step_ldr_offset_sp hs15 hs14_spA hs14_cr16
  have hs15_run' : s15.status = .Running := hs15_run.trans hs14_run'
  have hs15_pc' : s15.pc = gmbBase + BitVec.ofNat 64 (4 * 15) := by rw [hs15_pc, hs14_pc', bv_pc_step]
  have hs15_sp' : s15.sp = s0.sp - 32#64 := hs15_sp.trans hs14_sp'
  have hs15_mem' : s15.mem = f2.mem := hs15_mem.trans hs14_mem'
  have hs15_x1 : s15.readReg64 (.gpr 1#5) = outAddr := by
    rw [hs15_x1' (by decide), hs14_sp', hs14_mem', bv_sub_add_eq s0.sp 32 16 16 rfl]
    have h64 : f2.mem.read64 (s0.sp - 16#64) = s3.mem.read64 (s0.sp - 16#64) :=
      read64_eq_of_read8_eq fun j hj => by
        have hlt := s0.sp.isLt
        refine hf2_unch_s3 _ ?_ ?_
        · intro hw
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)] at hw
          have h2 : (2 ^ 64 - 8 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 8 := by omega
          rw [h2] at hw
          have := bv_within_sub_8 s0.sp (s0.sp - 16#64 + BitVec.ofNat 64 j) 16 48 j hSpRoom (by omega) (by omega) hj rfl
          unfold Within at hw this; omega
        · intro hw
          have := bv_within_sub_8 s0.sp (s0.sp - 16#64 + BitVec.ofNat 64 j) 16 48 j hSpRoom (by omega) (by omega) hj rfl
          unfold Within at hw this; omega
    rw [h64, hs3_mem', read64_write64]
  -- 15: str x3, [x1, #0]
  have hs15_cw : s15.mem.canWrite (s15.readReg64 (.gpr 1#5) + 0#64) 8 = true := by
    rw [hs15_x1, BitVec.add_zero, hs15_mem', canWrite_of_perm_eq (fun p => (hf2_perm0 p).1)]; exact hCw
  have hf15 : prog.fetchMem s15.mem s15.pc = some gmb_15 := by
    rw [hs15_pc', hs15_mem']; exact (hfetch 15 (by omega) f2.mem hf2_loadG).trans dec_gmb_15
  obtain ⟨s16, hs16⟩ : ∃ s16, s16 = prog.evalInst gmb_15 s15 := ⟨_, rfl⟩
  obtain ⟨hs16_run, hs16_pc, hs16_sp, hs16_mem, _, _⟩ := step_str_offset_gpr hs16 hs15_cw
  have hs16_run' : s16.status = .Running := hs16_run.trans hs15_run'
  have hs16_pc' : s16.pc = gmbBase + BitVec.ofNat 64 (4 * 16) := by rw [hs16_pc, hs15_pc', bv_pc_step]
  have hs16_sp' : s16.sp = s0.sp - 32#64 := hs16_sp.trans hs15_sp'
  have hs16_mem' : s16.mem = f2.mem.write64 outAddr (s15.readReg64 (.gpr 3#5)) := by
    rw [hs15_mem', hs15_x1, BitVec.add_zero] at hs16_mem; exact hs16_mem
  have hs16_perm0 : ∀ p, s16.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s16.mem.isLazyFree p = false) := by
    intro p; rw [hs16_mem']
    exact ⟨(perm_write64 _ _ p _).trans (hf2_perm0 p).1,
      fun hp => isLazyFree_write64_false _ _ p _ ((hf2_perm0 p).2 hp)⟩
  have hs16_unch_f2 : ∀ p, ¬Within outAddr.toNat 8 p → s16.mem.read8 p = f2.mem.read8 p := by
    intro p hnw; rw [hs16_mem']
    refine read8_write64_ne_of_forall f2.mem outAddr _ p fun k hk heq => hnw ?_
    unfold Within; unfold Fits at hOutFit
    rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have hs16_loadG : prog.CodeLoaded s16.mem := by
    refine codeLoaded_of_mem_eq hf2_loadG (fun j hj => ?_)
      (fun p => (hs16_perm0 p).1.trans (hf2_perm0 p).1.symm)
      (fun p hp => by rw [hs16_mem']; exact isLazyFree_write64_false _ _ _ _ hp)
    have hlen : prog.code.length = 76 := by
      dsimp only [prog]; rw [hwG]; exact ofWords_code_length gmbBase arrG.toList
    exact hs16_unch_f2 _ (hDisjOutCodeG j (by omega))
  -- 16: movz x0, #0
  have hf16 : prog.fetchMem s16.mem s16.pc = some gmb_16 := by
    rw [hs16_pc']; exact (hfetch 16 (by omega) s16.mem hs16_loadG).trans dec_gmb_16
  obtain ⟨s17, hs17⟩ : ∃ s17, s17 = prog.evalInst gmb_16 s16 := ⟨_, rfl⟩
  obtain ⟨hs17_run, hs17_pc, hs17_sp, hs17_mem, _, _, _⟩ := step_moveWide_gpr hs17
  have hs17_run' : s17.status = .Running := hs17_run.trans hs16_run'
  have hs17_pc' : s17.pc = gmbBase + BitVec.ofNat 64 (4 * 17) := by rw [hs17_pc, hs16_pc', bv_pc_step]
  have hs17_sp' : s17.sp = s0.sp - 32#64 := hs17_sp.trans hs16_sp'
  have hs17_mem' : s17.mem = s16.mem := hs17_mem
  -- 17: ldp x29, x30, [sp], #32
  have hs17_spA : s17.spAligned = true := by
    unfold State.spAligned; rw [hs17_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 32 hSpMod (by decide) (by omega))
  have hs17_cr1 : s17.mem.canRead s17.sp 8 = true := by
    rw [hs17_sp', hs17_mem', ← bv_sub_add_eq s0.sp 48 16 32 rfl]
    exact canRead_of_perm_mono (fun p => (hs16_perm0 p).1) (fun p hp => (hs16_perm0 p).2 hp) _ _
      (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
  have hs17_cr2 : s17.mem.canRead (s17.sp + 8#64) 8 = true := by
    rw [hs17_sp', hs17_mem', bv_sub_add_eq s0.sp 32 8 24 rfl, ← bv_sub_add_eq s0.sp 48 24 24 rfl]
    exact canRead_of_perm_mono (fun p => (hs16_perm0 p).1) (fun p hp => (hs16_perm0 p).2 hp) _ _
      (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
  have hf17 : prog.fetchMem s17.mem s17.pc = some gmb_17 := by
    rw [hs17_pc', hs17_mem']; exact (hfetch 17 (by omega) s16.mem hs16_loadG).trans dec_gmb_17
  obtain ⟨s18, hs18⟩ : ∃ s18, s18 = prog.evalInst gmb_17 s17 := ⟨_, rfl⟩
  obtain ⟨hs18_run, hs18_pc, hs18_sp, hs18_mem, _, hs18_x29', hs18_x30', _⟩ :=
    step_ldp_post_sp hs18 hs17_spA hs17_cr1 hs17_cr2 (by decide)
  have hs18_run' : s18.status = .Running := hs18_run.trans hs17_run'
  have hs18_pc' : s18.pc = gmbBase + BitVec.ofNat 64 (4 * 18) := by rw [hs18_pc, hs17_pc', bv_pc_step]
  have hs18_sp' : s18.sp = s0.sp := by rw [hs18_sp, hs17_sp', bv_sub_add_cancel]
  have hs18_mem' : s18.mem = s16.mem := hs18_mem.trans hs17_mem'
  have hs18_read_slot : ∀ a, Within (s0.sp.toNat - 32) 16 a →
      s16.mem.read8 a = s1.mem.read8 a := by
    intro a ha
    have hlt := s0.sp.isLt
    have h1 := hs16_unch_f2 a (hDisjOutStack a (by unfold Within at ha ⊢; omega))
    have h2 : f2.mem.read8 a = s3.mem.read8 a := hf2_unch_s3 a (by
      intro hw
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)] at hw
      have h2' : (2 ^ 64 - 8 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 8 := by omega
      rw [h2'] at hw; unfold Within at ha hw; omega)
      (by unfold Within at ha ⊢; omega)
    have h3 : s3.mem.read8 a = s1.mem.read8 a := hs3_unch_s1 a (by unfold Within at ha ⊢; omega)
    exact h1.trans (h2.trans h3)
  have hs18_x29 : s18.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) := by
    rw [hs18_x29' (by decide), hs17_sp', hs17_mem']
    have h64 : s16.mem.read64 (s0.sp - 32#64) = s1.mem.read64 (s0.sp - 32#64) :=
      read64_eq_of_read8_eq fun j hj => hs18_read_slot _ (by
        have := bv_within_sub_8 s0.sp (s0.sp - 32#64 + BitVec.ofNat 64 j) 32 48 j hSpRoom (by omega) (by omega) hj rfl
        unfold Within at this ⊢; omega)
    rw [h64, hs1_mem']
    have h8 : ((s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (.gpr 29#5))).write64
        (s0.sp - 24#64) (s0.readReg64 (.gpr 30#5))).read64 (s0.sp - 32#64) =
        (s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (.gpr 29#5))).read64 (s0.sp - 32#64) :=
      read64_eq_of_read8_eq fun j hj => read8_write64_ne_of_forall _ _ _ _ fun k hk =>
        bv_disj_sub_slots s0.sp 32 24 (by omega) (by decide) (by decide) j k hj hk
    rw [h8, read64_write64]
  have hs18_x30 : s18.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := by
    rw [hs18_x30' (by decide), hs17_sp', hs17_mem', bv_sub_add_eq s0.sp 32 8 24 rfl]
    have h64 : s16.mem.read64 (s0.sp - 24#64) = s1.mem.read64 (s0.sp - 24#64) :=
      read64_eq_of_read8_eq fun j hj => hs18_read_slot _ (by
        have := bv_within_sub_8 s0.sp (s0.sp - 24#64 + BitVec.ofNat 64 j) 24 48 j hSpRoom (by omega) (by omega) hj rfl
        unfold Within at this ⊢; omega)
    rw [h64, hs1_mem', read64_write64]
  -- 18: ret x30
  have hf18 : prog.fetchMem s18.mem s18.pc = some gmb_18 := by
    rw [hs18_pc', hs18_mem']; exact (hfetch 18 (by omega) s16.mem hs16_loadG).trans dec_gmb_18
  obtain ⟨s19, hs19⟩ : ∃ s19, s19 = prog.evalInst gmb_18 s18 := ⟨_, rfl⟩
  obtain ⟨hs19_run, hs19_pc, hs19_sp, hs19_mem, _, hs19_reg⟩ := step_ret hs19
  have hs19_run' : s19.status = .Running := hs19_run.trans hs18_run'
  have hs19_pc' : s19.pc = s0.readReg64 (.gpr 30#5) := hs19_pc.trans hs18_x30
  have hs19_sp' : s19.sp = s0.sp := hs19_sp.trans hs18_sp'
  have hs19_x29 : s19.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) := (hs19_reg 29#5).trans hs18_x29
  have hs19_perm : ∀ p, s19.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s19.mem.isLazyFree p = false) := by
    intro p; rw [hs19_mem, hs18_mem']; exact hs16_perm0 p
  let evsPost : List Event :=
    [mkEvent gmb_5 f2, mkEvent gmb_6 s6, mkEvent gmb_7 s7, mkEvent gmb_8 s8, mkEvent gmb_9 s9,
     mkEvent gmb_10 s10, mkEvent gmb_11 s11, mkEvent gmb_12 s12, mkEvent gmb_13 s13, mkEvent gmb_14 s14,
     mkEvent gmb_15 s15, mkEvent gmb_16 s16, mkEvent gmb_17 s17, mkEvent gmb_18 s18]
  have dw18 : DWalk prog mkEvent 0 s18 s19 [mkEvent gmb_18 s18] := dwalk_last hs18_run' hf18 rfl hs19 hs19_run'
  have dw17 := dwalk_flat hs17_run' hf17 rfl rfl hs18 dw18
  have dw16 := dwalk_flat hs16_run' hf16 rfl rfl hs17 dw17
  have dw15 := dwalk_flat hs15_run' hf15 rfl rfl hs16 dw16
  have dw14 := dwalk_flat hs14_run' hf14 rfl rfl hs15 dw15
  have dw13 := dwalk_flat hs13_run' hf13 rfl rfl hs14 dw14
  have dw12 := dwalk_flat hs12_run' hf12 rfl rfl hs13 dw13
  have dw11 := dwalk_flat hs11_run' hf11 rfl rfl hs12 dw12
  have dw10 := dwalk_flat hs10_run' hf10 rfl rfl hs11 dw11
  have dw9  := dwalk_flat hs9_run'  hf9  rfl rfl hs10 dw10
  have dw8  := dwalk_flat hs8_run'  hf8  rfl rfl hs9  dw9
  have dw7  := dwalk_flat hs7_run'  hf7  rfl rfl hs8  dw8
  have dw6  := dwalk_flat hs6_run'  hf6  rfl rfl hs7  dw7
  have hDwPost : DWalk prog mkEvent 0 f2 s19 evsPost :=
    dwalk_flat hf2_run hf5 rfl rfl hs6 dw6
  have hDwCall : DWalk prog mkEvent 1 s5 s19 (evs2 ++ evsPost) :=
    dwalk_compose_call (k := 1) (Nat.le_refl 1) hDw2 hDwPost
  let evs : List Event := [mkEvent gmb_0 s0, mkEvent gmb_1 s1, mkEvent gmb_2 s2, mkEvent gmb_3 s3, mkEvent gmb_4 s4] ++ (evs2 ++ evsPost)
  have dw4 := dwalk_call_step hs4_run' hf4 (by simp [gmb_4, isReturn]) (by simp [gmb_4, isCall]) hs5 hDwCall
  have dw3 := dwalk_flat hs3_run' hf3 rfl rfl hs4 dw4
  have dw2 := dwalk_flat hs2_run' hf2 rfl rfl hs3 dw3
  have dw1 := dwalk_flat hs1_run' hf1 rfl rfl hs2 dw2
  have hDw : DWalk prog mkEvent 0 s0 s19 evs :=
    dwalk_flat hRun hf0 rfl rfl hs1 dw1
  have hLow : ∀ ev ∈ evs, (s0.sp - ev.low).toNat ≤ 48 := by
    intro ev hev; dsimp only [evs, evsPost] at hev
    rcases List.mem_append.mp hev with hevPre | hevRest
    · rcases List.mem_cons.mp hevPre with rfl | hevPre
      · dsimp only [mkEvent]; rw [BitVec.sub_self]; simp
      rcases List.mem_cons.mp hevPre with rfl | hevPre
      · exact bv_sub_low_le s0.sp _ 32 48 hs1_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre
      · exact bv_sub_low_le s0.sp _ 32 48 hs2_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre
      · exact bv_sub_low_le s0.sp _ 32 48 hs3_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre
      · exact bv_sub_low_le s0.sp _ 32 48 hs4_sp' (by omega) (by decide)
      cases hevPre
    · rcases List.mem_append.mp hevRest with hev2 | hevP
      · have h2 := hf2_low ev hev2; rw [hs5_sp'] at h2
        exact bv_sub_frame_le s0.sp ev.low 32 16 48 h2 hSpRoom (by omega)
      · rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 32 48 hf2_sp' (by omega) (by decide)
        rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 32 48 (hs6_sp.trans hf2_sp') (by omega) (by decide)
        rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 32 48 (hs7_sp.trans (hs6_sp.trans hf2_sp')) (by omega) (by decide)
        rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 32 48 (hs8_sp.trans (hs7_sp.trans (hs6_sp.trans hf2_sp'))) (by omega) (by decide)
        rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 32 48 (hs9_sp.trans (hs8_sp.trans (hs7_sp.trans (hs6_sp.trans hf2_sp')))) (by omega) (by decide)
        rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 32 48 (hs10_sp.trans (hs9_sp.trans (hs8_sp.trans (hs7_sp.trans (hs6_sp.trans hf2_sp'))))) (by omega) (by decide)
        rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 32 48 (hs11_sp.trans (hs10_sp.trans (hs9_sp.trans (hs8_sp.trans (hs7_sp.trans (hs6_sp.trans hf2_sp')))))) (by omega) (by decide)
        rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 32 48 (hs12_sp.trans (hs11_sp.trans (hs10_sp.trans (hs9_sp.trans (hs8_sp.trans (hs7_sp.trans (hs6_sp.trans hf2_sp'))))))) (by omega) (by decide)
        rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 32 48 (hs13_sp.trans (hs12_sp.trans (hs11_sp.trans (hs10_sp.trans (hs9_sp.trans (hs8_sp.trans (hs7_sp.trans (hs6_sp.trans hf2_sp')))))))) (by omega) (by decide)
        rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 32 48 hs14_sp' (by omega) (by decide)
        rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 32 48 hs15_sp' (by omega) (by decide)
        rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 32 48 hs16_sp' (by omega) (by decide)
        rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 32 48 hs17_sp' (by omega) (by decide)
        rcases List.mem_cons.mp hevP with rfl | hevP; · dsimp only [mkEvent]; rw [hs18_sp', BitVec.sub_self]; simp
        cases hevP
  have hAcc : ∀ ev ∈ evs, ∀ acc ∈ ev.accesses,
      Within (s0.sp.toNat - 48) 48 acc.address ∨
      (acc.write = false ∧ acc.address = valAddr + 48#64 ∧ acc.bytes = 1) ∨
      (acc.write = true ∧ acc.address = outAddr ∧ acc.bytes = 8) := by
    intro ev hev acc hacc; dsimp only [evs, evsPost] at hev
    rcases List.mem_append.mp hev with hevPre | hevRest
    · rcases List.mem_cons.mp hevPre with rfl | hevPre
      · simp only [mkEvent, gmb_0, dataAccesses, evalAddrMode, MemWidth.bytes,
          List.mem_cons, List.not_mem_nil, or_false] at hacc
        left; rcases hacc with rfl | rfl <;> (dsimp only [State.readReg64])
        · rw [hsp32_eq]; exact bv_within_sub_direct s0.sp 48 32 hSpRoom (by omega) (by omega)
        · rw [hsp32_eq, bv_sub_add_eq s0.sp 32 8 24 rfl]; exact bv_within_sub_direct s0.sp 48 24 hSpRoom (by omega) (by omega)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · simp [mkEvent, gmb_1, dataAccesses] at hacc
      rcases List.mem_cons.mp hevPre with rfl | hevPre
      · simp only [mkEvent, gmb_2, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
        left; subst hacc; dsimp only [State.readReg64]; rw [hs2_sp', bv_sub_add_eq s0.sp 32 16 16 rfl]
        exact bv_within_sub_direct s0.sp 48 16 hSpRoom (by omega) (by omega)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · simp [mkEvent, gmb_3, dataAccesses] at hacc
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · simp [mkEvent, gmb_4, dataAccesses] at hacc
      cases hevPre
    · rcases List.mem_append.mp hevRest with hev2 | hevP
      · rcases hf2_acc ev hev2 acc hacc with hw16 | hval | hout
        · left; rw [hs5_sp'] at hw16
          exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hw16 (by omega)
        · exact Or.inr (Or.inl hval)
        · left; rw [hout.2.1]; exact bv_within_sub_direct s0.sp 48 8 hSpRoom (by omega) (by omega)
      · rcases List.mem_cons.mp hevP with rfl | hevP
        · simp only [mkEvent, gmb_5, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
          left; subst hacc; dsimp only [State.readReg64]; rw [hf2_sp', bv_sub_add_eq s0.sp 32 24 8 rfl]
          exact bv_within_sub_direct s0.sp 48 8 hSpRoom (by omega) (by omega)
        rcases List.mem_cons.mp hevP with rfl | hevP; · simp [mkEvent, gmb_6, dataAccesses] at hacc
        rcases List.mem_cons.mp hevP with rfl | hevP; · simp [mkEvent, gmb_7, dataAccesses] at hacc
        rcases List.mem_cons.mp hevP with rfl | hevP; · simp [mkEvent, gmb_8, dataAccesses] at hacc
        rcases List.mem_cons.mp hevP with rfl | hevP; · simp [mkEvent, gmb_9, dataAccesses] at hacc
        rcases List.mem_cons.mp hevP with rfl | hevP; · simp [mkEvent, gmb_10, dataAccesses] at hacc
        rcases List.mem_cons.mp hevP with rfl | hevP; · simp [mkEvent, gmb_11, dataAccesses] at hacc
        rcases List.mem_cons.mp hevP with rfl | hevP; · simp [mkEvent, gmb_12, dataAccesses] at hacc
        rcases List.mem_cons.mp hevP with rfl | hevP; · simp [mkEvent, gmb_13, dataAccesses] at hacc
        rcases List.mem_cons.mp hevP with rfl | hevP
        · simp only [mkEvent, gmb_14, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
          left; subst hacc; dsimp only [State.readReg64]; rw [hs14_sp', bv_sub_add_eq s0.sp 32 16 16 rfl]
          exact bv_within_sub_direct s0.sp 48 16 hSpRoom (by omega) (by omega)
        rcases List.mem_cons.mp hevP with rfl | hevP
        · simp only [mkEvent, gmb_15, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
          right; right; subst hacc; exact ⟨rfl, by rw [hs15_x1, BitVec.add_zero], rfl⟩
        rcases List.mem_cons.mp hevP with rfl | hevP; · simp [mkEvent, gmb_16, dataAccesses] at hacc
        rcases List.mem_cons.mp hevP with rfl | hevP
        · simp only [mkEvent, gmb_17, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hacc
          left; rcases hacc with rfl | rfl <;> (dsimp only [State.readReg64]; rw [hs17_sp'])
          · exact bv_within_sub_direct s0.sp 48 32 hSpRoom (by omega) (by omega)
          · rw [bv_sub_add_eq s0.sp 32 8 24 rfl]; exact bv_within_sub_direct s0.sp 48 24 hSpRoom (by omega) (by omega)
        rcases List.mem_cons.mp hevP with rfl | hevP
        · simp only [mkEvent, gmb_18, dataAccesses, List.not_mem_nil] at hacc
        cases hevP
  have hLen : evs.length = 31 := by
    dsimp only [evs, evsPost]; simp [hf2_len]
  have hTgt : evs.filterMap Event.target = [c2Base, c3Base] := by
    dsimp only [evs, evsPost]
    rw [List.filterMap_append, List.filterMap_append]
    have ht0 : (mkEvent gmb_0 s0).target = none := by simp [mkEvent, gmb_0]
    have ht1 : (mkEvent gmb_1 s1).target = none := by simp [mkEvent, gmb_1]
    have ht2 : (mkEvent gmb_2 s2).target = none := by simp [mkEvent, gmb_2]
    have ht3 : (mkEvent gmb_3 s3).target = none := by simp [mkEvent, gmb_3]
    have ht4 : (mkEvent gmb_4 s4).target = some c2Base := by
      simp only [mkEvent, gmb_4]
      rw [hs4_pc', show gmbBase + BitVec.ofNat 64 (4 * 4) = gmbBase + 16#64 from by bv_omega]
      exact congrArg some (call_target_of_reach _ _ hReach2)
    have hnonePost : ∀ ev ∈ evsPost, ev.target = none := by
      intro ev hev; dsimp only [evsPost] at hev
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_5]
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_6]
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_7]
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_8]
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_9]
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_10]
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_11]
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_12]
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_13]
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_14]
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_15]
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_16]
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_17]
      rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, gmb_18]
      cases hev
    rw [filterMap_target_nil_of_none evsPost hnonePost]
    simp [ht0, ht1, ht2, ht3, ht4, hf2_tgt]
  have hKb : ∀ keep, (∀ p, Within (s0.sp.toNat - 48) 48 p → keep p = false) →
      keepBytes keep false evs = [valAddr + 48#64].filter keep ∧
      keepBytes keep true evs = (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep := by
    intro keep hkeep
    have hpre : ∀ w, keepBytes keep w [mkEvent gmb_0 s0, mkEvent gmb_1 s1, mkEvent gmb_2 s2, mkEvent gmb_3 s3, mkEvent gmb_4 s4] = [] := by
      intro w
      rw [keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
            simp only [mkEvent, gmb_0, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_cons, List.not_mem_nil, or_false] at hacc
            rcases hacc with rfl | rfl
            · exact filter_stack_drop (n := 48) (a := 32) hkeep hSpRoom (by omega) (by omega) hsp32_eq rfl
            · exact filter_stack_drop (n := 48) (a := 24) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hsp32_eq, bv_sub_add_eq s0.sp 32 8 24 rfl]) rfl),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_1, dataAccesses]),
          keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
            simp only [mkEvent, gmb_2, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
            subst hacc; exact filter_stack_drop (n := 48) (a := 16) hkeep hSpRoom (by omega) (by omega)
              (by dsimp only [State.readReg64]; rw [hs2_sp', bv_sub_add_eq s0.sp 32 16 16 rfl]) rfl),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_3, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_4, dataAccesses]),
          keepBytes_nil]
    have hkeep2 : ∀ p, Within (s5.sp.toNat - 16) 16 p → keep p = false := by
      intro p hp; apply hkeep; rw [hs5_sp'] at hp
      exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hp (by omega)
    have h2 := hf2_kb keep hkeep2
    have hdrop8 : keepBytes keep true evs2 = [] := by
      rw [h2.2]; rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      rw [hkeep _ (bv_within_sub_add_off s0.sp 8 j 48 hSpRoom (by omega) (by omega) (by omega))]; decide
    have hpostF : keepBytes keep false evsPost = [] := by
      dsimp only [evsPost]
      rw [keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
            simp only [mkEvent, gmb_5, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
            subst hacc; exact filter_stack_drop (n := 48) (a := 8) hkeep hSpRoom (by omega) (by omega)
              (by dsimp only [State.readReg64]; rw [hf2_sp', bv_sub_add_eq s0.sp 32 24 8 rfl]) rfl),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_6, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_7, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_8, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_9, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_10, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_11, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_12, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_13, dataAccesses]),
          keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
            simp only [mkEvent, gmb_14, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
            subst hacc; exact filter_stack_drop (n := 48) (a := 16) hkeep hSpRoom (by omega) (by omega)
              (by dsimp only [State.readReg64]; rw [hs14_sp', bv_sub_add_eq s0.sp 32 16 16 rfl]) rfl),
          keepBytes_cons_write_ne _ _ _ _ (by simp [mkEvent, gmb_15, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_16, dataAccesses]),
          keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
            simp only [mkEvent, gmb_17, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false] at hacc
            rcases hacc with rfl | rfl
            · exact filter_stack_drop (n := 48) (a := 32) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hs17_sp']) rfl
            · exact filter_stack_drop (n := 48) (a := 24) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hs17_sp', bv_sub_add_eq s0.sp 32 8 24 rfl]) rfl),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_18, dataAccesses]),
          keepBytes_nil]
    have hpostT : keepBytes keep true evsPost = (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep := by
      dsimp only [evsPost]
      rw [keepBytes_cons_write_ne _ _ _ _ (by simp [mkEvent, gmb_5, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_6, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_7, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_8, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_9, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_10, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_11, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_12, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_13, dataAccesses]),
          keepBytes_cons_write_ne _ _ _ _ (by simp [mkEvent, gmb_14, dataAccesses]),
          keepBytes_cons_one _ _ _ _ ⟨true, outAddr, 8⟩ (by simp [mkEvent, gmb_15, dataAccesses, evalAddrMode, MemWidth.bytes, hs15_x1]) rfl,
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_16, dataAccesses]),
          keepBytes_cons_skip _ _ _ _ (fun acc hacc hw => by
            simp only [mkEvent, gmb_17, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false] at hacc
            rcases hacc with rfl | rfl <;> exact absurd hw Bool.false_ne_true),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, gmb_18, dataAccesses]),
          keepBytes_nil, List.append_nil]
    refine ⟨?_, ?_⟩
    · dsimp only [evs]
      rw [keepBytes_append, keepBytes_append, hpre false, h2.1, hpostF]
      simp
    · dsimp only [evs]
      rw [keepBytes_append, keepBytes_append, hpre true, hdrop8, hpostT]
      simp
  exact ⟨s19, evs, hDw, hs19_run', hs19_pc', hs19_sp', hs19_x29, hs19_perm, hLow, hAcc, hLen, hTgt, hKb⟩


private theorem c2_linkedWords_length (c2Base c3Base : BitVec 64) :
    (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).code.length = 24 := by
  let arr2 : Array (BitVec 32) :=
    #[c2Words[0], c2Words[1], c2Words[2], blWord (callImm (c2Base + 12#64) c3Base), c2Words[4], c2Words[5]]
  have hw2 : Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base = arr2.toList := rfl
  rw [hw2]; exact ofWords_code_length c2Base arr2.toList

private theorem exec_dwalk {execBase c1Base c2Base c3Base : BitVec 64} {s0 : Arm64.State}
    {valAddr outAddr : BitVec 64}
    (hRun : s0.status = .Running)
    (hPc : s0.pc = execBase)
    (hReach1 : CallReach (execBase + 16#64) c1Base)
    (hReach2 : CallReach (execBase + 32#64) c2Base)
    (hReach3 : CallReach (c2Base + 12#64) c3Base)
    (hLoadE : (Arm64.Program.ofWords execBase
      (Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.linkedWords execBase c1Base c2Base)).CodeLoaded s0.mem)
    (hLoad1 : (Arm64.Program.ofWords c1Base c1Words.toList).CodeLoaded s0.mem)
    (hLoad2 : (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded s0.mem)
    (hLoad3 : (Arm64.Program.ofWords c3Base c3Words.toList).CodeLoaded s0.mem)
    (hx0 : s0.readReg64 (.gpr 0#5) = valAddr)
    (hx1 : s0.readReg64 (.gpr 1#5) = outAddr)
    (hOutFit : Fits outAddr.toNat 8)
    (hSpMod : s0.sp.toNat % 16 = 0)
    (hSpRoom : 64 ≤ s0.sp.toNat)
    (hStackPerm : ∀ j < 64,
      s0.mem.canRead (s0.sp - 64#64 + BitVec.ofNat 64 j) 1 = true ∧
      s0.mem.canWrite (s0.sp - 64#64 + BitVec.ofNat 64 j) 1 = true)
    (hCr : s0.mem.canRead (valAddr + 48#64) 1 = true)
    (hCw : s0.mem.canWrite outAddr 8 = true)
    (hDisjValStack : ¬Within (s0.sp.toNat - 64) 64 (valAddr + 48#64))
    (hDisjStackE : ∀ j < 64, ¬Within (s0.sp.toNat - 64) 64 (execBase + BitVec.ofNat 64 j))
    (hDisjStack1 : ∀ j < 24, ¬Within (s0.sp.toNat - 64) 64 (c1Base + BitVec.ofNat 64 j))
    (hDisjStack2 : ∀ j < 24, ¬Within (s0.sp.toNat - 64) 64 (c2Base + BitVec.ofNat 64 j))
    (hDisjStack3 : ∀ j < 24, ¬Within (s0.sp.toNat - 64) 64 (c3Base + BitVec.ofNat 64 j))
    (hDisjOutStack : ∀ p, Within (s0.sp.toNat - 64) 64 p → ¬Within outAddr.toNat 8 p)
    (hDisjOutCodeE : ∀ j < 64, ¬Within outAddr.toNat 8 (execBase + BitVec.ofNat 64 j))
    (_hDisjOutCode1 : ∀ j < 24, ¬Within outAddr.toNat 8 (c1Base + BitVec.ofNat 64 j))
    (hDisjOutCode2 : ∀ j < 24, ¬Within outAddr.toNat 8 (c2Base + BitVec.ofNat 64 j))
    (hDisjOutCode3 : ∀ j < 24, ¬Within outAddr.toNat 8 (c3Base + BitVec.ofNat 64 j)) :
    ∃ f evs,
      DWalk (Arm64.Program.ofWords execBase
        (Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.linkedWords execBase c1Base c2Base))
        mkEvent 0 s0 f evs ∧
      f.status = .Running ∧
      f.pc = s0.readReg64 (.gpr 30#5) ∧
      f.sp = s0.sp ∧
      f.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) ∧
      (∀ p, ¬Within outAddr.toNat 8 p → ¬Within (s0.sp.toNat - 64) 64 p → f.mem.read8 p = s0.mem.read8 p) ∧
      (∀ p, f.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
      (∀ ev ∈ evs, (s0.sp - ev.low).toNat ≤ 64) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses,
        Within (s0.sp.toNat - 64) 64 acc.address ∨
        (acc.write = false ∧ acc.address = valAddr + 48#64 ∧ acc.bytes = 1) ∨
        (acc.write = true ∧ acc.address = outAddr ∧ acc.bytes = 8)) ∧
      evs.length = (if s0.mem.read8 (valAddr + 48#64) == 1#8 then 18 else 29) ∧
      evs.filterMap Event.target =
        (if s0.mem.read8 (valAddr + 48#64) == 1#8 then [c1Base] else [c1Base, c2Base, c3Base]) ∧
      (∀ keep, (∀ p, Within (s0.sp.toNat - 64) 64 p → keep p = false) →
        keepBytes keep false evs =
          (if s0.mem.read8 (valAddr + 48#64) == 1#8 then [valAddr + 48#64]
           else [valAddr + 48#64, valAddr + 48#64]).filter keep ∧
        keepBytes keep true evs =
          (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep) := by
  let wE := Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.linkedWords execBase c1Base c2Base
  let prog := Arm64.Program.ofWords execBase wE
  let arrE : Array (BitVec 32) :=
    #[execWords[0], execWords[1], execWords[2], execWords[3],
      blWord (callImm (execBase + 16#64) c1Base),
      execWords[5], execWords[6], execWords[7],
      blWord (callImm (execBase + 32#64) c2Base),
      execWords[9], execWords[10], execWords[11], execWords[12], execWords[13], execWords[14], execWords[15]]
  have hwE : wE = arrE.toList := rfl
  have hfetch (idx : Nat) (hi : idx < 16) (m : Arm64.Memory) (hl : prog.CodeLoaded m) :
      prog.fetchMem m (execBase + BitVec.ofNat 64 (4 * idx)) = decode arrE[idx] := by
    have hl' : (Arm64.Program.ofWords execBase arrE.toList).CodeLoaded m := by rw [← hwE]; exact hl
    have hf := fetch_word_at execBase arrE m hl' ⟨idx, hi⟩
    rw [← hwE] at hf; exact hf
  have hSpA : s0.spAligned = true := spAligned_of_mod16 s0.sp hSpMod
  have hsp48_eq : s0.sp + (-48#64 : BitVec 64) = s0.sp - 48#64 := bv_add_neg s0.sp 48 (by decide)
  have hcwA : s0.mem.canWrite (s0.sp - 48#64) 8 = true := by
    rw [← bv_sub_add_eq s0.sp 64 16 48 rfl]
    exact canWrite8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hcwB : s0.mem.canWrite (s0.sp - 48#64 + 8#64) 8 = true := by
    rw [bv_sub_add_eq s0.sp 48 8 40 rfl, ← bv_sub_add_eq s0.sp 64 24 40 rfl]
    exact canWrite8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  -- 0: stp x29, x30, [sp, #-48]!
  have hf0 : prog.fetchMem s0.mem s0.pc = some ex_0 := by
    have h := hfetch 0 (by omega) s0.mem hLoadE
    rw [show (4 * 0 : Nat) = 0 from rfl, BitVec.add_zero] at h
    rw [hPc]; exact h.trans dec_ex_0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = prog.evalInst ex_0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_run, hs1_pc, hs1_sp, hs1_mem, _, hs1_reg⟩ :=
    step_stp_pre_sp hs1 hSpA (by rw [hsp48_eq]; exact hcwA) (by rw [hsp48_eq]; exact hcwB)
  have hs1_run' : s1.status = .Running := hs1_run.trans hRun
  have hs1_pc' : s1.pc = execBase + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc, hPc]
  have hs1_sp' : s1.sp = s0.sp - 48#64 := hs1_sp.trans hsp48_eq
  have hs1_mem' : s1.mem = (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (.gpr 29#5))).write64
      (s0.sp - 40#64) (s0.readReg64 (.gpr 30#5)) := by
    rw [hsp48_eq, bv_sub_add_eq s0.sp 48 8 40 rfl] at hs1_mem; exact hs1_mem
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false) := by
    intro p; rw [hs1_mem']
    exact ⟨(perm_write64 _ _ p _).trans (perm_write64 _ _ p _),
      fun hp => isLazyFree_write64_false _ _ p _ (isLazyFree_write64_false _ _ p _ hp)⟩
  have hs1_unch64 : ∀ p, ¬Within (s0.sp.toNat - 64) 64 p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hns; rw [hs1_mem']
    refine (read8_write64_ne_of_forall _ (s0.sp - 40#64) _ p fun k hk heq => ?_).trans
      (read8_write64_ne_of_forall _ (s0.sp - 48#64) _ p fun k hk heq => ?_)
    · exact bv_not_within_sub s0.sp p 40 8 64 k hns (by omega) (by omega) hk hSpRoom heq
    · exact bv_not_within_sub s0.sp p 48 8 64 k hns (by omega) (by omega) hk hSpRoom heq
  have hs1_loadE : prog.CodeLoaded s1.mem := by
    have hlen : prog.code.length = 64 := by dsimp only [prog]; rw [hwE]; exact ofWords_code_length execBase arrE.toList
    exact codeLoaded_of_mem_eq hLoadE (fun j hj => hs1_unch64 _ (hDisjStackE j (by omega)))
      (fun p => (hs1_perm p).1) (fun p hp => (hs1_perm p).2 hp)
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = valAddr := (hs1_reg 0#5).trans hx0
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = outAddr := (hs1_reg 1#5).trans hx1
  -- 1: mov x29, sp
  have hf1 : prog.fetchMem s1.mem s1.pc = some ex_1 := by
    rw [hs1_pc']; exact (hfetch 1 (by omega) s1.mem hs1_loadE).trans dec_ex_1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = prog.evalInst ex_1 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_run, hs2_pc, hs2_sp, hs2_mem, _, _, hs2_reg⟩ := step_add_sp_gpr hs2
  have hs2_run' : s2.status = .Running := hs2_run.trans hs1_run'
  have hs2_pc' : s2.pc = execBase + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc, hs1_pc', bv_pc_step]
  have hs2_sp' : s2.sp = s0.sp - 48#64 := hs2_sp.trans hs1_sp'
  have hs2_mem' : s2.mem = s1.mem := hs2_mem
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = valAddr := (hs2_reg 0#5 (by decide)).trans hs1_x0
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = outAddr := (hs2_reg 1#5 (by decide)).trans hs1_x1
  -- 2: stp x0, x1, [sp, #16]
  have hs2_spA : s2.spAligned = true := by
    unfold State.spAligned; rw [hs2_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 48 hSpMod (by decide) (by omega))
  have hs2_cw16 : s2.mem.canWrite (s2.sp + 16#64) 8 = true := by
    rw [hs2_sp', hs2_mem', canWrite_of_perm_eq (fun p => (hs1_perm p).1),
      bv_sub_add_eq s0.sp 48 16 32 rfl, ← bv_sub_add_eq s0.sp 64 32 32 rfl]
    exact canWrite8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hs2_cw24 : s2.mem.canWrite (s2.sp + 16#64 + 8#64) 8 = true := by
    rw [hs2_sp', hs2_mem', canWrite_of_perm_eq (fun p => (hs1_perm p).1),
      bv_sub_add_eq s0.sp 48 16 32 rfl, bv_sub_add_eq s0.sp 32 8 24 rfl, ← bv_sub_add_eq s0.sp 64 40 24 rfl]
    exact canWrite8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hf2 : prog.fetchMem s2.mem s2.pc = some ex_2 := by
    rw [hs2_pc', hs2_mem']; exact (hfetch 2 (by omega) s1.mem hs1_loadE).trans dec_ex_2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = prog.evalInst ex_2 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_run, hs3_pc, hs3_sp, hs3_mem, _, hs3_reg⟩ :=
    step_stp_offset_sp hs3 hs2_spA hs2_cw16 hs2_cw24
  have hs3_run' : s3.status = .Running := hs3_run.trans hs2_run'
  have hs3_pc' : s3.pc = execBase + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc, hs2_pc', bv_pc_step]
  have hs3_sp' : s3.sp = s0.sp - 48#64 := hs3_sp.trans hs2_sp'
  have hs3_mem' : s3.mem = (s1.mem.write64 (s0.sp - 32#64) valAddr).write64 (s0.sp - 24#64) outAddr := by
    rw [hs2_sp', hs2_mem', hs2_x0, hs2_x1, bv_sub_add_eq s0.sp 48 16 32 rfl,
      bv_sub_add_eq s0.sp 32 8 24 rfl] at hs3_mem
    exact hs3_mem
  have hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false) := by
    intro p; rw [hs3_mem']
    exact ⟨((perm_write64 _ _ p _).trans (perm_write64 _ _ p _)).trans (hs1_perm p).1,
      fun hp => isLazyFree_write64_false _ _ p _ (isLazyFree_write64_false _ _ p _ ((hs1_perm p).2 hp))⟩
  have hs3_unch_s1 : ∀ p, ¬Within (s0.sp.toNat - 32) 16 p → s3.mem.read8 p = s1.mem.read8 p := by
    intro p hns; rw [hs3_mem']
    refine (read8_write64_ne_of_forall _ (s0.sp - 24#64) _ p fun k hk heq => ?_).trans
      (read8_write64_ne_of_forall _ (s0.sp - 32#64) _ p fun k hk heq => ?_)
    · exact bv_not_within_sub_sub s0.sp p 24 8 16 32 k hns (by omega) (by omega) (by omega) hk (by omega) heq
    · exact bv_not_within_sub_sub s0.sp p 32 8 16 32 k hns (by omega) (by omega) (by omega) hk (by omega) heq
  have hs3_unch64 : ∀ p, ¬Within (s0.sp.toNat - 64) 64 p → s3.mem.read8 p = s0.mem.read8 p := by
    intro p hns
    have hnw : ¬Within (s0.sp.toNat - 32) 16 p := by
      intro hw; apply hns; unfold Within at hw ⊢; omega
    exact (hs3_unch_s1 p hnw).trans (hs1_unch64 p hns)
  have hs3_loadE : prog.CodeLoaded s3.mem := by
    have hlen : prog.code.length = 64 := by dsimp only [prog]; rw [hwE]; exact ofWords_code_length execBase arrE.toList
    exact codeLoaded_of_mem_eq hLoadE (fun j hj => hs3_unch64 _ (hDisjStackE j (by omega)))
      (fun p => (hs3_perm p).1) (fun p hp => (hs3_perm p).2 hp)
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = valAddr := (hs3_reg 0#5).trans hs2_x0
  -- 3: add x1, sp, #32
  have hf3 : prog.fetchMem s3.mem s3.pc = some ex_3 := by
    rw [hs3_pc']; exact (hfetch 3 (by omega) s3.mem hs3_loadE).trans dec_ex_3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = prog.evalInst ex_3 s3 := ⟨_, rfl⟩
  obtain ⟨hs4_run, hs4_pc, hs4_sp, hs4_mem, _, hs4_x1', hs4_reg⟩ := step_add_sp_gpr hs4
  have hs4_run' : s4.status = .Running := hs4_run.trans hs3_run'
  have hs4_pc' : s4.pc = execBase + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc, hs3_pc', bv_pc_step]
  have hs4_sp' : s4.sp = s0.sp - 48#64 := hs4_sp.trans hs3_sp'
  have hs4_mem' : s4.mem = s3.mem := hs4_mem
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = valAddr := (hs4_reg 0#5 (by decide)).trans hs3_x0
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = s0.sp - 16#64 := by
    rw [hs4_x1' (by decide), hs3_sp', show BitVec.zeroExtend 64 (32#12) = 32#64 from rfl]
    exact bv_sub_add_eq s0.sp 48 32 16 rfl
  -- 4: bl c1Base
  let ex_4 : Arm64.Instr := .bl ((callImm (execBase + 16#64) c1Base).signExtend 64 <<< 2)
  have hf4 : prog.fetchMem s4.mem s4.pc = some ex_4 := by
    rw [hs4_pc', hs4_mem']
    exact (hfetch 4 (by omega) s3.mem hs3_loadE).trans (decode_blWord _)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = prog.evalInst ex_4 s4 := ⟨_, rfl⟩
  obtain ⟨hs5_run, hs5_pc, hs5_sp, hs5_mem, _, hs5_x30, hs5_reg⟩ := step_bl hs5
  have hs5_run' : s5.status = .Running := hs5_run.trans hs4_run'
  have hs5_pc' : s5.pc = c1Base := by
    rw [hs5_pc, hs4_pc', show execBase + BitVec.ofNat 64 (4 * 4) = execBase + 16#64 from rfl]
    exact call_target_of_reach _ _ hReach1
  have hs5_sp' : s5.sp = s0.sp - 48#64 := hs5_sp.trans hs4_sp'
  have hs5_mem' : s5.mem = s3.mem := hs5_mem.trans hs4_mem'
  have hs5_x0 : s5.readReg64 (.gpr 0#5) = valAddr := (hs5_reg 0#5 (by decide)).trans hs4_x0
  have hs5_x1 : s5.readReg64 (.gpr 1#5) = s0.sp - 16#64 := (hs5_reg 1#5 (by decide)).trans hs4_x1
  have hs5_x30' : s5.readReg64 (.gpr 30#5) = execBase + BitVec.ofNat 64 (4 * 5) := by
    rw [hs5_x30, hs4_pc', bv_pc_step]
  have hs5_load1 : (Arm64.Program.ofWords c1Base c1Words.toList).CodeLoaded s5.mem := by
    rw [hs5_mem']
    have hlen1 : (Arm64.Program.ofWords c1Base c1Words.toList).code.length = 24 := ofWords_code_length c1Base c1Words.toList
    exact codeLoaded_of_mem_eq hLoad1 (fun j hj => hs3_unch64 _ (hDisjStack1 j (by omega)))
      (fun p => (hs3_perm p).1) (fun p hp => (hs3_perm p).2 hp)
  have hs5_cr : s5.mem.canRead (valAddr + 48#64) 1 = true := by
    rw [hs5_mem']; exact canRead_of_perm_mono (fun p => (hs3_perm p).1) (fun p hp => (hs3_perm p).2 hp) _ _ hCr
  have hs5_cw : s5.mem.canWrite (s0.sp - 16#64) 8 = true := by
    rw [hs5_mem', canWrite_of_perm_eq (fun p => (hs3_perm p).1), ← bv_sub_add_eq s0.sp 64 48 16 rfl]
    exact canWrite8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hs5_outFit : Fits (s0.sp - 16#64).toNat 8 := by
    unfold Fits; have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
    have h1 : (2 ^ 64 - 16 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 16 := by omega
    rw [h1]; omega
  have hs5_disjO1 : ∀ j < 24, ¬Within (s0.sp - 16#64).toNat 8 (c1Base + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hDisjStack1 j hj
    have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)] at hw
    have h1 : (2 ^ 64 - 16 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 16 := by omega
    rw [h1] at hw; unfold Within at hw ⊢; omega
  obtain ⟨f1, evs1, _, hDw1, hf1_run, hf1_pc, hf1_sp, _, hf1_out, hf1_unch, hf1_perm, hf1_low, hf1_acc,
      hf1_len, hf1_tgt, hf1_kb⟩ :=
    c1_dwalk hs5_run' hs5_pc' hs5_load1 hs5_x0 hs5_x1 hs5_outFit hs5_cr hs5_cw hs5_disjO1
  have hs5_val48 : s5.mem.read8 (valAddr + 48#64) = s0.mem.read8 (valAddr + 48#64) := by
    rw [hs5_mem']; exact hs3_unch64 _ hDisjValStack
  have hf1_out' : f1.mem.read64 (s0.sp - 16#64) =
      if s0.mem.read8 (valAddr + 48#64) == 1#8 then 1#64 else 0#64 := by
    rw [hf1_out, hs5_val48]
  have hf1_pc' : f1.pc = execBase + BitVec.ofNat 64 (4 * 5) := hf1_pc.trans hs5_x30'
  have hf1_sp' : f1.sp = s0.sp - 48#64 := hf1_sp.trans hs5_sp'
  have hf1_perm0 : ∀ p, f1.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → f1.mem.isLazyFree p = false) := by
    intro p; have hp1 := hf1_perm p; rw [hs5_mem'] at hp1
    exact ⟨hp1.1.trans (hs3_perm p).1, fun hp => hp1.2 ((hs3_perm p).2 hp)⟩
  have hf1_disj8_to_64 : ∀ p, Within (s0.sp - 16#64).toNat 8 p → Within (s0.sp.toNat - 64) 64 p := by
    intro p hw; have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)] at hw
    have h1 : (2 ^ 64 - 16 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 16 := by omega
    rw [h1] at hw; unfold Within at hw ⊢; omega
  have hf1_unch_s3 : ∀ p, ¬Within (s0.sp - 16#64).toNat 8 p → f1.mem.read8 p = s3.mem.read8 p := by
    intro p hnw; rw [← hs5_mem']; exact hf1_unch p hnw
  have hf1_unch64 : ∀ p, ¬Within (s0.sp.toNat - 64) 64 p → f1.mem.read8 p = s0.mem.read8 p := by
    intro p hns
    exact (hf1_unch_s3 p (fun hw => hns (hf1_disj8_to_64 p hw))).trans (hs3_unch64 p hns)
  have hf1_loadE : prog.CodeLoaded f1.mem := by
    have hlen : prog.code.length = 64 := by dsimp only [prog]; rw [hwE]; exact ofWords_code_length execBase arrE.toList
    exact codeLoaded_of_mem_eq hLoadE (fun j hj => hf1_unch64 _ (hDisjStackE j (by omega)))
      (fun p => (hf1_perm0 p).1) (fun p hp => (hf1_perm0 p).2 hp)
  have hf1_spA : f1.spAligned = true := by
    unfold State.spAligned; rw [hf1_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 48 hSpMod (by decide) (by omega))
  have hf1_cr32 : f1.mem.canRead (f1.sp + 32#64) 8 = true := by
    rw [hf1_sp', bv_sub_add_eq s0.sp 48 32 16 rfl, ← bv_sub_add_eq s0.sp 64 48 16 rfl]
    exact canRead_of_perm_mono (fun p => (hf1_perm0 p).1) (fun p hp => (hf1_perm0 p).2 hp) _ _
      (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
  -- 5: ldr x9, [sp, #32]
  have hf5 : prog.fetchMem f1.mem f1.pc = some ex_5 := by
    rw [hf1_pc']; exact (hfetch 5 (by omega) f1.mem hf1_loadE).trans dec_ex_5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = prog.evalInst ex_5 f1 := ⟨_, rfl⟩
  obtain ⟨hs6_run, hs6_pc, hs6_sp, hs6_mem, _, hs6_x9', hs6_reg⟩ :=
    step_ldr_offset_sp hs6 hf1_spA hf1_cr32
  have hs6_run' : s6.status = .Running := hs6_run.trans hf1_run
  have hs6_pc' : s6.pc = execBase + BitVec.ofNat 64 (4 * 6) := by rw [hs6_pc, hf1_pc', bv_pc_step]
  have hs6_sp' : s6.sp = s0.sp - 48#64 := hs6_sp.trans hf1_sp'
  have hs6_mem' : s6.mem = f1.mem := hs6_mem
  have hs6_x9 : s6.readReg64 (.gpr 9#5) =
      if s0.mem.read8 (valAddr + 48#64) == 1#8 then 1#64 else 0#64 := by
    rw [hs6_x9' (by decide), hf1_sp', bv_sub_add_eq s0.sp 48 32 16 rfl, hf1_out']
  -- 6: cbnz x9, +20
  have hf6 : prog.fetchMem s6.mem s6.pc = some ex_6 := by
    rw [hs6_pc', hs6_mem']; exact (hfetch 6 (by omega) f1.mem hf1_loadE).trans dec_ex_6
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = prog.evalInst ex_6 s6 := ⟨_, rfl⟩
  obtain ⟨hs7_run, hs7_pc, hs7_sp, hs7_mem, _, hs7_reg⟩ := step_cbnz hs7
  have hs7_run' : s7.status = .Running := hs7_run.trans hs6_run'
  have hs7_sp' : s7.sp = s0.sp - 48#64 := hs7_sp.trans hs6_sp'
  have hs7_mem' : s7.mem = f1.mem := hs7_mem.trans hs6_mem'
  have hs7_x9 : s7.readReg64 (.gpr 9#5) = s6.readReg64 (.gpr 9#5) := hs7_reg 9#5
  have hdisj_16_stack : ∀ p, Within (s0.sp.toNat - 48) 32 p → ¬Within (s0.sp - 16#64).toNat 8 p := by
    intro p hw1 hw2; have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)] at hw2
    have h1 : (2 ^ 64 - 16 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 16 := by omega
    rw [h1] at hw2; unfold Within at hw1 hw2; omega
  have hf1_read_48 : ∀ a, Within (s0.sp.toNat - 48) 16 a → f1.mem.read8 a = s1.mem.read8 a := by
    intro a ha
    have ha32 : ¬Within (s0.sp.toNat - 32) 16 a := by unfold Within at ha ⊢; omega
    have ha16 : ¬Within (s0.sp - 16#64).toNat 8 a := hdisj_16_stack a (by unfold Within at ha ⊢; omega)
    exact (hf1_unch_s3 a ha16).trans (hs3_unch_s1 a ha32)
  have hs6_pre : [mkEvent ex_0 s0, mkEvent ex_1 s1, mkEvent ex_2 s2, mkEvent ex_3 s3, mkEvent ex_4 s4].length = 5 := rfl
  have hpre_low : ∀ ev ∈ [mkEvent ex_0 s0, mkEvent ex_1 s1, mkEvent ex_2 s2, mkEvent ex_3 s3, mkEvent ex_4 s4],
      (s0.sp - ev.low).toNat ≤ 64 := by
    intro ev hev
    rcases List.mem_cons.mp hev with rfl | hev; · dsimp only [mkEvent]; rw [BitVec.sub_self]; simp
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le s0.sp _ 48 64 hs1_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le s0.sp _ 48 64 hs2_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le s0.sp _ 48 64 hs3_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le s0.sp _ 48 64 hs4_sp' (by omega) (by decide)
    cases hev
  have hpre_acc : ∀ ev ∈ [mkEvent ex_0 s0, mkEvent ex_1 s1, mkEvent ex_2 s2, mkEvent ex_3 s3, mkEvent ex_4 s4],
      ∀ acc ∈ ev.accesses,
        Within (s0.sp.toNat - 64) 64 acc.address ∨
        (acc.write = false ∧ acc.address = valAddr + 48#64 ∧ acc.bytes = 1) ∨
        (acc.write = true ∧ acc.address = outAddr ∧ acc.bytes = 8) := by
    intro ev hev acc hacc
    rcases List.mem_cons.mp hev with rfl | hev
    · simp only [mkEvent, ex_0, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_cons, List.not_mem_nil, or_false] at hacc
      left; rcases hacc with rfl | rfl <;> (dsimp only [State.readReg64])
      · rw [hsp48_eq]; exact bv_within_sub_direct s0.sp 64 48 hSpRoom (by omega) (by omega)
      · rw [hsp48_eq, bv_sub_add_eq s0.sp 48 8 40 rfl]; exact bv_within_sub_direct s0.sp 64 40 hSpRoom (by omega) (by omega)
    rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, ex_1, dataAccesses] at hacc
    rcases List.mem_cons.mp hev with rfl | hev
    · simp only [mkEvent, ex_2, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_cons, List.not_mem_nil, or_false] at hacc
      left; rcases hacc with rfl | rfl <;> (dsimp only [State.readReg64]; rw [hs2_sp'])
      · rw [bv_sub_add_eq s0.sp 48 16 32 rfl]; exact bv_within_sub_direct s0.sp 64 32 hSpRoom (by omega) (by omega)
      · rw [bv_sub_add_eq s0.sp 48 16 32 rfl, bv_sub_add_eq s0.sp 32 8 24 rfl]
        exact bv_within_sub_direct s0.sp 64 24 hSpRoom (by omega) (by omega)
    rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, ex_3, dataAccesses] at hacc
    rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, ex_4, dataAccesses] at hacc
    cases hev
  have hpre_tgt : ([mkEvent ex_0 s0, mkEvent ex_1 s1, mkEvent ex_2 s2, mkEvent ex_3 s3, mkEvent ex_4 s4]).filterMap Event.target = [c1Base] := by
    have ht0 : (mkEvent ex_0 s0).target = none := by simp [mkEvent, ex_0]
    have ht1 : (mkEvent ex_1 s1).target = none := by simp [mkEvent, ex_1]
    have ht2 : (mkEvent ex_2 s2).target = none := by simp [mkEvent, ex_2]
    have ht3 : (mkEvent ex_3 s3).target = none := by simp [mkEvent, ex_3]
    have ht4 : (mkEvent ex_4 s4).target = some c1Base := by
      simp only [mkEvent, ex_4]
      rw [hs4_pc', show execBase + BitVec.ofNat 64 (4 * 4) = execBase + 16#64 from rfl]
      exact congrArg some (call_target_of_reach _ _ hReach1)
    simp [ht0, ht1, ht2, ht3, ht4]
  have hpre_kb : ∀ keep, (∀ p, Within (s0.sp.toNat - 64) 64 p → keep p = false) →
      ∀ w, keepBytes keep w [mkEvent ex_0 s0, mkEvent ex_1 s1, mkEvent ex_2 s2, mkEvent ex_3 s3, mkEvent ex_4 s4] = [] := by
    intro keep hkeep w
    rw [keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
          simp only [mkEvent, ex_0, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_cons, List.not_mem_nil, or_false] at hacc
          rcases hacc with rfl | rfl
          · exact filter_stack_drop (n := 64) (a := 48) hkeep hSpRoom (by omega) (by omega) hsp48_eq rfl
          · exact filter_stack_drop (n := 64) (a := 40) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hsp48_eq, bv_sub_add_eq s0.sp 48 8 40 rfl]) rfl),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ex_1, dataAccesses]),
        keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
          simp only [mkEvent, ex_2, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_cons, List.not_mem_nil, or_false] at hacc
          rcases hacc with rfl | rfl
          · exact filter_stack_drop (n := 64) (a := 32) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hs2_sp', bv_sub_add_eq s0.sp 48 16 32 rfl]) rfl
          · exact filter_stack_drop (n := 64) (a := 24) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hs2_sp', bv_sub_add_eq s0.sp 48 16 32 rfl, bv_sub_add_eq s0.sp 32 8 24 rfl]) rfl),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ex_3, dataAccesses]),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ex_4, dataAccesses]),
        keepBytes_nil]
  by_cases heth : (s0.mem.read8 (valAddr + 48#64) == 1#8) = true
  · -- Branch 1: hasEth1 = true -> x9 = 1#64 -> cbnz taken to word 11
    have hs7_pc' : s7.pc = execBase + BitVec.ofNat 64 (4 * 11) := by
      have hx9nz : (s6.readReg64 (.gpr 9#5) == 0#64) = false := by
        rw [hs6_x9, heth]; decide
      simp only [hs7_pc, hx9nz, ↓reduceIte, hs6_pc']; exact bv_pc_add_nat execBase (4 * 6) 20 (4 * 11) (by decide)
    -- 11: ldr x1, [sp, #24]
    have hs7_spA : s7.spAligned = true := by
      unfold State.spAligned; rw [hs7_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 48 hSpMod (by decide) (by omega))
    have hs7_cr24 : s7.mem.canRead (s7.sp + 24#64) 8 = true := by
      rw [hs7_sp', hs7_mem', bv_sub_add_eq s0.sp 48 24 24 rfl, ← bv_sub_add_eq s0.sp 64 40 24 rfl]
      exact canRead_of_perm_mono (fun p => (hf1_perm0 p).1) (fun p hp => (hf1_perm0 p).2 hp) _ _
        (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
    have hf11 : prog.fetchMem s7.mem s7.pc = some ex_11 := by
      rw [hs7_pc', hs7_mem']; exact (hfetch 11 (by omega) f1.mem hf1_loadE).trans dec_ex_11
    obtain ⟨s12, hs12⟩ : ∃ s12, s12 = prog.evalInst ex_11 s7 := ⟨_, rfl⟩
    obtain ⟨hs12_run, hs12_pc, hs12_sp, hs12_mem, _, hs12_x1', hs12_reg⟩ :=
      step_ldr_offset_sp hs12 hs7_spA hs7_cr24
    have hs12_run' : s12.status = .Running := hs12_run.trans hs7_run'
    have hs12_pc' : s12.pc = execBase + BitVec.ofNat 64 (4 * 12) := by rw [hs12_pc, hs7_pc', bv_pc_step]
    have hs12_sp' : s12.sp = s0.sp - 48#64 := hs12_sp.trans hs7_sp'
    have hs12_mem' : s12.mem = f1.mem := hs12_mem.trans hs7_mem'
    have hs12_x9 : s12.readReg64 (.gpr 9#5) = 1#64 := by
      rw [hs12_reg 9#5 (by decide), hs7_x9, hs6_x9, heth]; rfl
    have hs12_x1 : s12.readReg64 (.gpr 1#5) = outAddr := by
      rw [hs12_x1' (by decide), hs7_sp', hs7_mem', bv_sub_add_eq s0.sp 48 24 24 rfl]
      have h24 : f1.mem.read64 (s0.sp - 24#64) = s3.mem.read64 (s0.sp - 24#64) :=
        read64_eq_of_read8_eq fun j hj => hf1_unch_s3 _ (hdisj_16_stack _ (by
          exact bv_within_sub_add_off_sub s0.sp 24 j 32 48 (by omega) (by omega) (by omega) (by omega) (by omega)))
      rw [h24, hs3_mem', read64_write64]
    -- 12: str x9, [x1, #0]
    have hs12_cw : s12.mem.canWrite (s12.readReg64 (.gpr 1#5) + 0#64) 8 = true := by
      rw [hs12_x1, BitVec.add_zero, hs12_mem', canWrite_of_perm_eq (fun p => (hf1_perm0 p).1)]
      exact hCw
    have hf12 : prog.fetchMem s12.mem s12.pc = some ex_12 := by
      rw [hs12_pc', hs12_mem']; exact (hfetch 12 (by omega) f1.mem hf1_loadE).trans dec_ex_12
    obtain ⟨s13, hs13⟩ : ∃ s13, s13 = prog.evalInst ex_12 s12 := ⟨_, rfl⟩
    obtain ⟨hs13_run, hs13_pc, hs13_sp, hs13_mem, _, hs13_reg⟩ :=
      step_str_offset_gpr hs13 hs12_cw
    have hs13_run' : s13.status = .Running := hs13_run.trans hs12_run'
    have hs13_pc' : s13.pc = execBase + BitVec.ofNat 64 (4 * 13) := by rw [hs13_pc, hs12_pc', bv_pc_step]
    have hs13_sp' : s13.sp = s0.sp - 48#64 := hs13_sp.trans hs12_sp'
    have hs13_mem' : s13.mem = f1.mem.write64 outAddr 1#64 := by
      rw [hs12_mem', hs12_x1, BitVec.add_zero, hs12_x9] at hs13_mem; exact hs13_mem
    have hs13_perm0 : ∀ p, s13.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s13.mem.isLazyFree p = false) := by
      intro p; rw [hs13_mem']
      exact ⟨(perm_write64 _ _ p _).trans (hf1_perm0 p).1,
        fun hp => isLazyFree_write64_false _ _ p _ ((hf1_perm0 p).2 hp)⟩
    have hs13_unch_f1 : ∀ p, ¬Within outAddr.toNat 8 p → s13.mem.read8 p = f1.mem.read8 p := by
      intro p hnw; rw [hs13_mem']
      refine read8_write64_ne_of_forall f1.mem outAddr 1#64 p fun k hk heq => ?_
      apply hnw; unfold Within; unfold Fits at hOutFit
      rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]; omega
    have hs13_loadE : prog.CodeLoaded s13.mem := by
      have hlen : prog.code.length = 64 := by dsimp only [prog]; rw [hwE]; exact ofWords_code_length execBase arrE.toList
      exact codeLoaded_of_mem_eq hLoadE
        (fun j hj => (hs13_unch_f1 _ (hDisjOutCodeE j (by omega))).trans (hf1_unch64 _ (hDisjStackE j (by omega))))
        (fun p => (hs13_perm0 p).1) (fun p hp => (hs13_perm0 p).2 hp)
    -- 13: mov x0, #0
    have hf13 : prog.fetchMem s13.mem s13.pc = some ex_13 := by
      rw [hs13_pc']; exact (hfetch 13 (by omega) s13.mem hs13_loadE).trans dec_ex_13
    obtain ⟨s14, hs14⟩ : ∃ s14, s14 = prog.evalInst ex_13 s13 := ⟨_, rfl⟩
    obtain ⟨hs14_run, hs14_pc, hs14_sp, hs14_mem, _, _, hs14_reg⟩ := step_moveWide_gpr hs14
    have hs14_run' : s14.status = .Running := hs14_run.trans hs13_run'
    have hs14_pc' : s14.pc = execBase + BitVec.ofNat 64 (4 * 14) := by rw [hs14_pc, hs13_pc', bv_pc_step]
    have hs14_sp' : s14.sp = s0.sp - 48#64 := hs14_sp.trans hs13_sp'
    have hs14_mem' : s14.mem = s13.mem := hs14_mem
    -- 14: ldp x29, x30, [sp], #48
    have hs14_spA : s14.spAligned = true := by
      unfold State.spAligned; rw [hs14_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 48 hSpMod (by decide) (by omega))
    have hs14_cr1 : s14.mem.canRead s14.sp 8 = true := by
      rw [hs14_sp', hs14_mem', ← bv_sub_add_eq s0.sp 64 16 48 rfl]
      exact canRead_of_perm_mono (fun p => (hs13_perm0 p).1) (fun p hp => (hs13_perm0 p).2 hp) _ _
        (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
    have hs14_cr2 : s14.mem.canRead (s14.sp + 8#64) 8 = true := by
      rw [hs14_sp', hs14_mem', bv_sub_add_eq s0.sp 48 8 40 rfl, ← bv_sub_add_eq s0.sp 64 24 40 rfl]
      exact canRead_of_perm_mono (fun p => (hs13_perm0 p).1) (fun p hp => (hs13_perm0 p).2 hp) _ _
        (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
    have hf14 : prog.fetchMem s14.mem s14.pc = some ex_14 := by
      rw [hs14_pc', hs14_mem']; exact (hfetch 14 (by omega) s13.mem hs13_loadE).trans dec_ex_14
    obtain ⟨s15, hs15⟩ : ∃ s15, s15 = prog.evalInst ex_14 s14 := ⟨_, rfl⟩
    obtain ⟨hs15_run, hs15_pc, hs15_sp, hs15_mem, _, hs15_x29', hs15_x30', hs15_reg⟩ :=
      step_ldp_post_sp hs15 hs14_spA hs14_cr1 hs14_cr2 (by decide)
    have hs15_run' : s15.status = .Running := hs15_run.trans hs14_run'
    have hs15_pc' : s15.pc = execBase + BitVec.ofNat 64 (4 * 15) := by rw [hs15_pc, hs14_pc', bv_pc_step]
    have hs15_sp' : s15.sp = s0.sp := by rw [hs15_sp, hs14_sp', bv_sub_add_cancel]
    have hs15_mem' : s15.mem = s13.mem := hs15_mem.trans hs14_mem'
    have hs15_read_48 : ∀ a, Within (s0.sp.toNat - 48) 16 a → s13.mem.read8 a = s1.mem.read8 a := by
      intro a ha
      have hnw : ¬Within outAddr.toNat 8 a := hDisjOutStack a (by unfold Within at ha ⊢; omega)
      exact (hs13_unch_f1 a hnw).trans (hf1_read_48 a ha)
    have hs15_x29 : s15.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) := by
      rw [hs15_x29' (by decide), hs14_sp', hs14_mem']
      have h64 : s13.mem.read64 (s0.sp - 48#64) = s1.mem.read64 (s0.sp - 48#64) :=
        read64_eq_of_read8_eq fun j hj => hs15_read_48 _ (bv_within_sub_add_off_sub s0.sp 48 j 16 48 (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [h64, hs1_mem']
      have h8 : ((s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (.gpr 29#5))).write64 (s0.sp - 40#64)
          (s0.readReg64 (.gpr 30#5))).read64 (s0.sp - 48#64) =
          (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (.gpr 29#5))).read64 (s0.sp - 48#64) :=
        read64_eq_of_read8_eq fun j hj => read8_write64_ne_of_forall _ _ _ _ fun k hk =>
          bv_disj_sub_slots s0.sp 48 40 (by omega) (by decide) (by decide) j k hj hk
      rw [h8, read64_write64]
    have hs15_x30 : s15.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := by
      rw [hs15_x30' (by decide), hs14_sp', hs14_mem', bv_sub_add_eq s0.sp 48 8 40 rfl]
      have h64 : s13.mem.read64 (s0.sp - 40#64) = s1.mem.read64 (s0.sp - 40#64) :=
        read64_eq_of_read8_eq fun j hj => hs15_read_48 _ (bv_within_sub_add_off_sub s0.sp 40 j 16 48 (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [h64, hs1_mem', read64_write64]
    -- 15: ret x30
    have hf15 : prog.fetchMem s15.mem s15.pc = some ex_15 := by
      rw [hs15_pc', hs15_mem']; exact (hfetch 15 (by omega) s13.mem hs13_loadE).trans dec_ex_15
    obtain ⟨s16, hs16⟩ : ∃ s16, s16 = prog.evalInst ex_15 s15 := ⟨_, rfl⟩
    obtain ⟨hs16_run, hs16_pc, hs16_sp, hs16_mem, _, hs16_reg⟩ := step_ret hs16
    have hs16_run' : s16.status = .Running := hs16_run.trans hs15_run'
    have hs16_pc' : s16.pc = s0.readReg64 (.gpr 30#5) := hs16_pc.trans hs15_x30
    have hs16_sp' : s16.sp = s0.sp := hs16_sp.trans hs15_sp'
    have hs16_x29 : s16.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) := (hs16_reg 29#5).trans hs15_x29
    have hs16_unch64 : ∀ p, ¬Within outAddr.toNat 8 p → ¬Within (s0.sp.toNat - 64) 64 p → s16.mem.read8 p = s0.mem.read8 p := by
      intro p hnw hns; rw [hs16_mem, hs15_mem']
      exact (hs13_unch_f1 p hnw).trans (hf1_unch64 p hns)
    have hs16_perm : ∀ p, s16.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s16.mem.isLazyFree p = false) := by
      intro p; rw [hs16_mem, hs15_mem']; exact hs13_perm0 p
    let evsPost : List Event :=
      [mkEvent ex_5 f1, mkEvent ex_6 s6, mkEvent ex_11 s7, mkEvent ex_12 s12,
       mkEvent ex_13 s13, mkEvent ex_14 s14, mkEvent ex_15 s15]
    have dw15 : DWalk prog mkEvent 0 s15 s16 [mkEvent ex_15 s15] := dwalk_last hs15_run' hf15 rfl hs16 hs16_run'
    have dw14 := dwalk_flat hs14_run' hf14 rfl rfl hs15 dw15
    have dw13 := dwalk_flat hs13_run' hf13 rfl rfl hs14 dw14
    have dw12 := dwalk_flat hs12_run' hf12 rfl rfl hs13 dw13
    have dw11 := dwalk_flat hs7_run' hf11 rfl rfl hs12 dw12
    have dw6  := dwalk_flat hs6_run' hf6 rfl rfl hs7 dw11
    have hDwPost : DWalk prog mkEvent 0 f1 s16 evsPost := dwalk_flat hf1_run hf5 rfl rfl hs6 dw6
    have hDwCall : DWalk prog mkEvent 1 s5 s16 (evs1 ++ evsPost) :=
      dwalk_compose_call (k := 1) (Nat.le_refl 1) hDw1 hDwPost
    let evs : List Event :=
      [mkEvent ex_0 s0, mkEvent ex_1 s1, mkEvent ex_2 s2, mkEvent ex_3 s3, mkEvent ex_4 s4] ++ (evs1 ++ evsPost)
    have dw4 := dwalk_call_step hs4_run' hf4 (by simp [ex_4, isReturn]) (by simp [ex_4, isCall]) hs5 hDwCall
    have dw3 := dwalk_flat hs3_run' hf3 rfl rfl hs4 dw4
    have dw2 := dwalk_flat hs2_run' hf2 rfl rfl hs3 dw3
    have dw1 := dwalk_flat hs1_run' hf1 rfl rfl hs2 dw2
    have hDw : DWalk prog mkEvent 0 s0 s16 evs := dwalk_flat hRun hf0 rfl rfl hs1 dw1
    have hLow : ∀ ev ∈ evs, (s0.sp - ev.low).toNat ≤ 64 := by
      intro ev hev; dsimp only [evs, evsPost] at hev
      rcases List.mem_append.mp hev with hevPre | hevRest
      · exact hpre_low ev hevPre
      · rcases List.mem_append.mp hevRest with hev1 | hevP
        · have h1 := hf1_low ev hev1; rw [h1, hs5_sp']; exact bv_sub_low_le s0.sp _ 48 64 rfl (by omega) (by decide)
        · rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 48 64 hf1_sp' (by omega) (by decide)
          rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 48 64 hs6_sp' (by omega) (by decide)
          rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 48 64 hs7_sp' (by omega) (by decide)
          rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 48 64 hs12_sp' (by omega) (by decide)
          rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 48 64 hs13_sp' (by omega) (by decide)
          rcases List.mem_cons.mp hevP with rfl | hevP; · exact bv_sub_low_le s0.sp _ 48 64 hs14_sp' (by omega) (by decide)
          rcases List.mem_cons.mp hevP with rfl | hevP; · dsimp only [mkEvent]; rw [hs15_sp', BitVec.sub_self]; simp
          cases hevP
    have hAcc : ∀ ev ∈ evs, ∀ acc ∈ ev.accesses,
        Within (s0.sp.toNat - 64) 64 acc.address ∨
        (acc.write = false ∧ acc.address = valAddr + 48#64 ∧ acc.bytes = 1) ∨
        (acc.write = true ∧ acc.address = outAddr ∧ acc.bytes = 8) := by
      intro ev hev acc hacc; dsimp only [evs, evsPost] at hev
      rcases List.mem_append.mp hev with hevPre | hevRest
      · exact hpre_acc ev hevPre acc hacc
      · rcases List.mem_append.mp hevRest with hev1 | hevP
        · rcases hf1_acc ev hev1 acc hacc with hval | hout
          · exact Or.inr (Or.inl hval)
          · left; rw [hout.2.1]; exact bv_within_sub_direct s0.sp 64 16 hSpRoom (by omega) (by omega)
        · rcases List.mem_cons.mp hevP with rfl | hevP
          · simp only [mkEvent, ex_5, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
            left; subst hacc; dsimp only [State.readReg64]; rw [hf1_sp', bv_sub_add_eq s0.sp 48 32 16 rfl]
            exact bv_within_sub_direct s0.sp 64 16 hSpRoom (by omega) (by omega)
          rcases List.mem_cons.mp hevP with rfl | hevP; · simp [mkEvent, ex_6, dataAccesses] at hacc
          rcases List.mem_cons.mp hevP with rfl | hevP
          · simp only [mkEvent, ex_11, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
            left; subst hacc; dsimp only [State.readReg64]; rw [hs7_sp', bv_sub_add_eq s0.sp 48 24 24 rfl]
            exact bv_within_sub_direct s0.sp 64 24 hSpRoom (by omega) (by omega)
          rcases List.mem_cons.mp hevP with rfl | hevP
          · simp only [mkEvent, ex_12, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
            right; right; subst hacc; exact ⟨rfl, by rw [hs12_x1, BitVec.add_zero], rfl⟩
          rcases List.mem_cons.mp hevP with rfl | hevP; · simp [mkEvent, ex_13, dataAccesses] at hacc
          rcases List.mem_cons.mp hevP with rfl | hevP
          · simp only [mkEvent, ex_14, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false] at hacc
            left; rcases hacc with rfl | rfl <;> (dsimp only [State.readReg64]; rw [hs14_sp'])
            · exact bv_within_sub_direct s0.sp 64 48 hSpRoom (by omega) (by omega)
            · rw [bv_sub_add_eq s0.sp 48 8 40 rfl]; exact bv_within_sub_direct s0.sp 64 40 hSpRoom (by omega) (by omega)
          rcases List.mem_cons.mp hevP with rfl | hevP
          · simp only [mkEvent, ex_15, dataAccesses, List.not_mem_nil] at hacc
          cases hevP
    have hLen : evs.length = if s0.mem.read8 (valAddr + 48#64) == 1#8 then 18 else 29 := by
      dsimp only [evs, evsPost]; simp [hf1_len, heth]
    have hTgt : evs.filterMap Event.target =
        if s0.mem.read8 (valAddr + 48#64) == 1#8 then [c1Base] else [c1Base, c2Base, c3Base] := by
      dsimp only [evs, evsPost]; rw [List.filterMap_append, List.filterMap_append, hpre_tgt, hf1_tgt]
      have hnonePost : ∀ ev ∈ evsPost, ev.target = none := by
        intro ev hev; dsimp only [evsPost] at hev
        rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, ex_5]
        rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, ex_6]
        rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, ex_11]
        rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, ex_12]
        rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, ex_13]
        rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, ex_14]
        rcases List.mem_cons.mp hev with rfl | hev; · simp [mkEvent, ex_15]
        cases hev
      rw [filterMap_target_nil_of_none evsPost hnonePost, heth]; simp
    have hKb : ∀ keep, (∀ p, Within (s0.sp.toNat - 64) 64 p → keep p = false) →
        keepBytes keep false evs =
          (if s0.mem.read8 (valAddr + 48#64) == 1#8 then [valAddr + 48#64]
           else [valAddr + 48#64, valAddr + 48#64]).filter keep ∧
        keepBytes keep true evs = (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep := by
      intro keep hkeep
      have h1 := hf1_kb keep
      have hdrop16 : keepBytes keep true evs1 = [] := by
        rw [h1.2]; rw [List.filter_eq_nil_iff]
        intro p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        rw [hkeep _ (bv_within_sub_add_off s0.sp 16 j 64 hSpRoom (by omega) (by omega) (by omega))]; decide
      have hpostF : keepBytes keep false evsPost = [] := by
        dsimp only [evsPost]
        rw [keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
              simp only [mkEvent, ex_5, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
              subst hacc; exact filter_stack_drop (n := 64) (a := 16) hkeep hSpRoom (by omega) (by omega)
                (by dsimp only [State.readReg64]; rw [hf1_sp', bv_sub_add_eq s0.sp 48 32 16 rfl]) rfl),
            keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ex_6, dataAccesses]),
            keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
              simp only [mkEvent, ex_11, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
              subst hacc; exact filter_stack_drop (n := 64) (a := 24) hkeep hSpRoom (by omega) (by omega)
                (by dsimp only [State.readReg64]; rw [hs7_sp', bv_sub_add_eq s0.sp 48 24 24 rfl]) rfl),
            keepBytes_cons_write_ne _ _ _ _ (by simp [mkEvent, ex_12, dataAccesses]),
            keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ex_13, dataAccesses]),
            keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
              simp only [mkEvent, ex_14, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
                List.mem_cons, List.not_mem_nil, or_false] at hacc
              rcases hacc with rfl | rfl
              · exact filter_stack_drop (n := 64) (a := 48) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hs14_sp']) rfl
              · exact filter_stack_drop (n := 64) (a := 40) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hs14_sp', bv_sub_add_eq s0.sp 48 8 40 rfl]) rfl),
            keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ex_15, dataAccesses]),
            keepBytes_nil]
      have hpostT : keepBytes keep true evsPost = (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep := by
        dsimp only [evsPost]
        rw [keepBytes_cons_write_ne _ _ _ _ (by simp [mkEvent, ex_5, dataAccesses]),
            keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ex_6, dataAccesses]),
            keepBytes_cons_write_ne _ _ _ _ (by simp [mkEvent, ex_11, dataAccesses]),
            keepBytes_cons_one _ _ _ _ ⟨true, outAddr, 8⟩ (by simp [mkEvent, ex_12, dataAccesses, evalAddrMode, MemWidth.bytes, hs12_x1]) rfl,
            keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ex_13, dataAccesses]),
            keepBytes_cons_skip _ _ _ _ (fun acc hacc hw => by
              simp only [mkEvent, ex_14, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
                List.mem_cons, List.not_mem_nil, or_false] at hacc
              rcases hacc with rfl | rfl <;> exact absurd hw Bool.false_ne_true),
            keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ex_15, dataAccesses]),
            keepBytes_nil, List.append_nil]
      refine ⟨?_, ?_⟩
      · dsimp only [evs]
        rw [keepBytes_append, keepBytes_append, hpre_kb keep hkeep false, h1.1, hpostF, heth]
        simp
      · dsimp only [evs]
        rw [keepBytes_append, keepBytes_append, hpre_kb keep hkeep true, hdrop16, hpostT]
        simp
    exact ⟨s16, evs, hDw, hs16_run', hs16_pc', hs16_sp', hs16_x29, hs16_unch64, hs16_perm, hLow, hAcc, hLen, hTgt, hKb⟩
  · -- Branch 2: hasEth1 = false -> x9 = 0#64 -> cbnz not taken to word 7 -> calls c2
    have hethFalse : (s0.mem.read8 (valAddr + 48#64) == 1#8) = false :=
      Bool.eq_false_iff.mpr heth
    have hs7_pc' : s7.pc = execBase + BitVec.ofNat 64 (4 * 7) := by
      have hx9z : (s6.readReg64 (.gpr 9#5) == 0#64) = true := by
        rw [hs6_x9, hethFalse]; decide
      simp only [hs7_pc, hx9z, Bool.true_eq_false, ↓reduceIte, hs6_pc', bv_pc_step]
    -- 7: ldp x0, x1, [sp, #16]
    have hs7_spA : s7.spAligned = true := by
      unfold State.spAligned; rw [hs7_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 48 hSpMod (by decide) (by omega))
    have hs7_cr16 : s7.mem.canRead (s7.sp + 16#64) 8 = true := by
      rw [hs7_sp', hs7_mem', bv_sub_add_eq s0.sp 48 16 32 rfl, ← bv_sub_add_eq s0.sp 64 32 32 rfl]
      exact canRead_of_perm_mono (fun p => (hf1_perm0 p).1) (fun p hp => (hf1_perm0 p).2 hp) _ _
        (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
    have hs7_cr24 : s7.mem.canRead (s7.sp + 16#64 + 8#64) 8 = true := by
      rw [hs7_sp', hs7_mem', bv_sub_add_eq s0.sp 48 16 32 rfl, bv_sub_add_eq s0.sp 32 8 24 rfl, ← bv_sub_add_eq s0.sp 64 40 24 rfl]
      exact canRead_of_perm_mono (fun p => (hf1_perm0 p).1) (fun p hp => (hf1_perm0 p).2 hp) _ _
        (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
    have hf7 : prog.fetchMem s7.mem s7.pc = some ex_7 := by
      rw [hs7_pc', hs7_mem']; exact (hfetch 7 (by omega) f1.mem hf1_loadE).trans dec_ex_7
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = prog.evalInst ex_7 s7 := ⟨_, rfl⟩
    obtain ⟨hs8_run, hs8_pc, hs8_sp, hs8_mem, _, hs8_x0', hs8_x1', hs8_reg⟩ :=
      step_ldp_offset_sp hs8 hs7_spA hs7_cr16 hs7_cr24 (by decide)
    have hs8_run' : s8.status = .Running := hs8_run.trans hs7_run'
    have hs8_pc' : s8.pc = execBase + BitVec.ofNat 64 (4 * 8) := by rw [hs8_pc, hs7_pc', bv_pc_step]
    have hs8_sp' : s8.sp = s0.sp - 48#64 := hs8_sp.trans hs7_sp'
    have hs8_mem' : s8.mem = f1.mem := hs8_mem.trans hs7_mem'
    have hs8_x0 : s8.readReg64 (.gpr 0#5) = valAddr := by
      rw [hs8_x0' (by decide), hs7_sp', hs7_mem', bv_sub_add_eq s0.sp 48 16 32 rfl]
      have h32 : f1.mem.read64 (s0.sp - 32#64) = s3.mem.read64 (s0.sp - 32#64) :=
        read64_eq_of_read8_eq fun j hj => hf1_unch_s3 _ (hdisj_16_stack _ (by
          exact bv_within_sub_add_off_sub s0.sp 32 j 32 48 (by omega) (by omega) (by omega) (by omega) (by omega)))
      rw [h32, hs3_mem']
      have h8 : ((s1.mem.write64 (s0.sp - 32#64) valAddr).write64 (s0.sp - 24#64) outAddr).read64 (s0.sp - 32#64) =
          (s1.mem.write64 (s0.sp - 32#64) valAddr).read64 (s0.sp - 32#64) :=
        read64_eq_of_read8_eq fun j hj => read8_write64_ne_of_forall _ _ _ _ fun k hk =>
          bv_disj_sub_slots s0.sp 32 24 (by omega) (by decide) (by decide) j k hj hk
      rw [h8, read64_write64]
    have hs8_x1 : s8.readReg64 (.gpr 1#5) = outAddr := by
      rw [hs8_x1' (by decide), hs7_sp', hs7_mem', bv_sub_add_eq s0.sp 48 16 32 rfl, bv_sub_add_eq s0.sp 32 8 24 rfl]
      have h24 : f1.mem.read64 (s0.sp - 24#64) = s3.mem.read64 (s0.sp - 24#64) :=
        read64_eq_of_read8_eq fun j hj => hf1_unch_s3 _ (hdisj_16_stack _ (by
          exact bv_within_sub_add_off_sub s0.sp 24 j 32 48 (by omega) (by omega) (by omega) (by omega) (by omega)))
      rw [h24, hs3_mem', read64_write64]
    -- 8: bl c2Base
    let ex_8 : Arm64.Instr := .bl ((callImm (execBase + 32#64) c2Base).signExtend 64 <<< 2)
    have hf8 : prog.fetchMem s8.mem s8.pc = some ex_8 := by
      rw [hs8_pc', hs8_mem']; exact (hfetch 8 (by omega) f1.mem hf1_loadE).trans (decode_blWord _)
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = prog.evalInst ex_8 s8 := ⟨_, rfl⟩
    obtain ⟨hs9_run, hs9_pc, hs9_sp, hs9_mem, _, hs9_x30, hs9_reg⟩ := step_bl hs9
    have hs9_run' : s9.status = .Running := hs9_run.trans hs8_run'
    have hs9_pc' : s9.pc = c2Base := by
      rw [hs9_pc, hs8_pc', show execBase + BitVec.ofNat 64 (4 * 8) = execBase + 32#64 from rfl]
      exact call_target_of_reach _ _ hReach2
    have hs9_sp' : s9.sp = s0.sp - 48#64 := hs9_sp.trans hs8_sp'
    have hs9_mem' : s9.mem = f1.mem := hs9_mem.trans hs8_mem'
    have hs9_x0 : s9.readReg64 (.gpr 0#5) = valAddr := (hs9_reg 0#5 (by decide)).trans hs8_x0
    have hs9_x1 : s9.readReg64 (.gpr 1#5) = outAddr := (hs9_reg 1#5 (by decide)).trans hs8_x1
    have hs9_x30' : s9.readReg64 (.gpr 30#5) = execBase + BitVec.ofNat 64 (4 * 9) := by
      rw [hs9_x30, hs8_pc', bv_pc_step]
    have hs9_load2 : (Arm64.Program.ofWords c2Base
        (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded s9.mem := by
      rw [hs9_mem']
      have hlen2 := c2_linkedWords_length c2Base c3Base
      exact codeLoaded_of_mem_eq hLoad2 (fun j hj => hf1_unch64 _ (hDisjStack2 j (by omega)))
        (fun p => (hf1_perm0 p).1) (fun p hp => (hf1_perm0 p).2 hp)
    have hs9_load3 : (Arm64.Program.ofWords c3Base c3Words.toList).CodeLoaded s9.mem := by
      rw [hs9_mem']
      have hlen3 : (Arm64.Program.ofWords c3Base c3Words.toList).code.length = 24 := ofWords_code_length c3Base c3Words.toList
      exact codeLoaded_of_mem_eq hLoad3 (fun j hj => hf1_unch64 _ (hDisjStack3 j (by omega)))
        (fun p => (hf1_perm0 p).1) (fun p hp => (hf1_perm0 p).2 hp)
    have hs9_spMod : s9.sp.toNat % 16 = 0 := by
      rw [hs9_sp']; exact bv_sp_mod16 s0.sp 48 hSpMod (by decide) (by omega)
    have hs9_spRoom : 16 ≤ s9.sp.toNat := by
      rw [hs9_sp']; exact bv_sub_ge s0.sp 48 16 (by omega)
    have hs9_stackPerm : ∀ j < 16,
        s9.mem.canRead (s9.sp - 16#64 + BitVec.ofNat 64 j) 1 = true ∧
        s9.mem.canWrite (s9.sp - 16#64 + BitVec.ofNat 64 j) 1 = true := by
      intro j hj
      rw [hs9_sp', hs9_mem', bv_sub_sub_eq s0.sp 48 16]
      refine ⟨canRead_of_perm_mono (fun p => (hf1_perm0 p).1) (fun p hp => (hf1_perm0 p).2 hp) _ 1 (hStackPerm j (by omega)).1, ?_⟩
      rw [canWrite_of_perm_eq (fun p => (hf1_perm0 p).1)]
      exact (hStackPerm j (by omega)).2
    have hs9_cr : s9.mem.canRead (valAddr + 48#64) 1 = true := by
      rw [hs9_mem']; exact canRead_of_perm_mono (fun p => (hf1_perm0 p).1) (fun p hp => (hf1_perm0 p).2 hp) _ _ hCr
    have hs9_cw : s9.mem.canWrite outAddr 8 = true := by
      rw [hs9_mem', canWrite_of_perm_eq (fun p => (hf1_perm0 p).1)]; exact hCw
    have hs9_disjS2 : ∀ j < 24, ¬Within (s9.sp.toNat - 16) 16 (c2Base + BitVec.ofNat 64 j) := by
      intro j hj hw; apply hDisjStack2 j hj; rw [hs9_sp'] at hw
      exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) (by simpa using hw : Within ((s0.sp - 48#64).toNat - 16) 16 _) (by omega)
    have hs9_disjS3 : ∀ j < 24, ¬Within (s9.sp.toNat - 16) 16 (c3Base + BitVec.ofNat 64 j) := by
      intro j hj hw; apply hDisjStack3 j hj; rw [hs9_sp'] at hw
      exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) (by simpa using hw : Within ((s0.sp - 48#64).toNat - 16) 16 _) (by omega)
    have hs9_disjOS : ∀ p, Within (s9.sp.toNat - 16) 16 p → ¬Within outAddr.toNat 8 p := by
      intro p hp; apply hDisjOutStack p; rw [hs9_sp'] at hp
      exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) (by simpa using hp : Within ((s0.sp - 48#64).toNat - 16) 16 _) (by omega)
    obtain ⟨f2, evs2, hDw2, hf2_run, hf2_pc, hf2_sp, _, hf2_unch, hf2_perm, hf2_low, hf2_acc, hf2_len, hf2_tgt, hf2_kb⟩ :=
      c2_dwalk hs9_run' hs9_pc' hReach3 hs9_load2 hs9_load3 hs9_x0 hs9_x1 hOutFit
        hs9_spMod hs9_spRoom hs9_stackPerm hs9_cr hs9_cw hs9_disjS2 hs9_disjS3 hs9_disjOS
        hDisjOutCode2 hDisjOutCode3
    have hf2_pc' : f2.pc = execBase + BitVec.ofNat 64 (4 * 9) := hf2_pc.trans hs9_x30'
    have hf2_sp' : f2.sp = s0.sp - 48#64 := hf2_sp.trans hs9_sp'
    have hf2_perm0 : ∀ p, f2.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → f2.mem.isLazyFree p = false) := by
      intro p; have hp2 := hf2_perm p; rw [hs9_mem'] at hp2
      exact ⟨hp2.1.trans (hf1_perm0 p).1, fun hp => hp2.2 ((hf1_perm0 p).2 hp)⟩
    have hf2_unch_f1 : ∀ p, ¬Within outAddr.toNat 8 p → ¬Within (s0.sp.toNat - 64) 16 p → f2.mem.read8 p = f1.mem.read8 p := by
      intro p hnw hns
      rw [← hs9_mem']
      refine hf2_unch p hnw fun hw => hns ?_
      rw [hs9_sp'] at hw
      have hlt := s0.sp.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64)] at hw
      have h1 : (2 ^ 64 - 48 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 48 := by omega
      rw [h1] at hw; unfold Within at hw ⊢; omega
    have hf2_unch64 : ∀ p, ¬Within outAddr.toNat 8 p → ¬Within (s0.sp.toNat - 64) 64 p → f2.mem.read8 p = s0.mem.read8 p := by
      intro p hnw hns
      have h16 : ¬Within (s0.sp.toNat - 64) 16 p := fun hw => hns (by unfold Within at hw ⊢; omega)
      exact (hf2_unch_f1 p hnw h16).trans (hf1_unch64 p hns)
    have hf2_loadE : prog.CodeLoaded f2.mem := by
      have hlen : prog.code.length = 64 := by dsimp only [prog]; rw [hwE]; exact ofWords_code_length execBase arrE.toList
      exact codeLoaded_of_mem_eq hLoadE (fun j hj => hf2_unch64 _ (hDisjOutCodeE j (by omega)) (hDisjStackE j (by omega)))
        (fun p => (hf2_perm0 p).1) (fun p hp => (hf2_perm0 p).2 hp)
    -- 9: ldp x29, x30, [sp], #48
    have hf2_spA : f2.spAligned = true := by
      unfold State.spAligned; rw [hf2_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 48 hSpMod (by decide) (by omega))
    have hf2_cr1 : f2.mem.canRead f2.sp 8 = true := by
      rw [hf2_sp', ← bv_sub_add_eq s0.sp 64 16 48 rfl]
      exact canRead_of_perm_mono (fun p => (hf2_perm0 p).1) (fun p hp => (hf2_perm0 p).2 hp) _ _
        (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
    have hf2_cr2 : f2.mem.canRead (f2.sp + 8#64) 8 = true := by
      rw [hf2_sp', bv_sub_add_eq s0.sp 48 8 40 rfl, ← bv_sub_add_eq s0.sp 64 24 40 rfl]
      exact canRead_of_perm_mono (fun p => (hf2_perm0 p).1) (fun p hp => (hf2_perm0 p).2 hp) _ _
        (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
    have hf9 : prog.fetchMem f2.mem f2.pc = some ex_9 := by
      rw [hf2_pc']; exact (hfetch 9 (by omega) f2.mem hf2_loadE).trans dec_ex_9
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = prog.evalInst ex_9 f2 := ⟨_, rfl⟩
    obtain ⟨hs10_run, hs10_pc, hs10_sp, hs10_mem, _, hs10_x29', hs10_x30', hs10_reg⟩ :=
      step_ldp_post_sp hs10 hf2_spA hf2_cr1 hf2_cr2 (by decide)
    have hs10_run' : s10.status = .Running := hs10_run.trans hf2_run
    have hs10_pc' : s10.pc = execBase + BitVec.ofNat 64 (4 * 10) := by rw [hs10_pc, hf2_pc', bv_pc_step]
    have hs10_sp' : s10.sp = s0.sp := by rw [hs10_sp, hf2_sp', bv_sub_add_cancel]
    have hs10_mem' : s10.mem = f2.mem := hs10_mem
    have hs10_read_48 : ∀ a, Within (s0.sp.toNat - 48) 16 a → f2.mem.read8 a = s1.mem.read8 a := by
      intro a ha
      have hnw : ¬Within outAddr.toNat 8 a := hDisjOutStack a (by unfold Within at ha ⊢; omega)
      have hn16 : ¬Within (s0.sp.toNat - 64) 16 a := by unfold Within at ha ⊢; omega
      exact (hf2_unch_f1 a hnw hn16).trans (hf1_read_48 a ha)
    have hs10_x29 : s10.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) := by
      rw [hs10_x29' (by decide), hf2_sp']
      have h64 : f2.mem.read64 (s0.sp - 48#64) = s1.mem.read64 (s0.sp - 48#64) :=
        read64_eq_of_read8_eq fun j hj => hs10_read_48 _ (bv_within_sub_add_off_sub s0.sp 48 j 16 48 (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [h64, hs1_mem']
      have h8 : ((s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (.gpr 29#5))).write64 (s0.sp - 40#64)
          (s0.readReg64 (.gpr 30#5))).read64 (s0.sp - 48#64) =
          (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (.gpr 29#5))).read64 (s0.sp - 48#64) :=
        read64_eq_of_read8_eq fun j hj => read8_write64_ne_of_forall _ _ _ _ fun k hk =>
          bv_disj_sub_slots s0.sp 48 40 (by omega) (by decide) (by decide) j k hj hk
      rw [h8, read64_write64]
    have hs10_x30 : s10.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := by
      rw [hs10_x30' (by decide), hf2_sp', bv_sub_add_eq s0.sp 48 8 40 rfl]
      have h64 : f2.mem.read64 (s0.sp - 40#64) = s1.mem.read64 (s0.sp - 40#64) :=
        read64_eq_of_read8_eq fun j hj => hs10_read_48 _ (bv_within_sub_add_off_sub s0.sp 40 j 16 48 (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [h64, hs1_mem', read64_write64]
    -- 10: ret x30
    have hf10 : prog.fetchMem s10.mem s10.pc = some ex_10 := by
      rw [hs10_pc', hs10_mem']; exact (hfetch 10 (by omega) f2.mem hf2_loadE).trans dec_ex_10
    obtain ⟨s11, hs11⟩ : ∃ s11, s11 = prog.evalInst ex_10 s10 := ⟨_, rfl⟩
    obtain ⟨hs11_run, hs11_pc, hs11_sp, hs11_mem, _, hs11_reg⟩ := step_ret hs11
    have hs11_run' : s11.status = .Running := hs11_run.trans hs10_run'
    have hs11_pc' : s11.pc = s0.readReg64 (.gpr 30#5) := hs11_pc.trans hs10_x30
    have hs11_sp' : s11.sp = s0.sp := hs11_sp.trans hs10_sp'
    have hs11_x29 : s11.readReg64 (.gpr 29#5) = s0.readReg64 (.gpr 29#5) := (hs11_reg 29#5).trans hs10_x29
    have hs11_unch64 : ∀ p, ¬Within outAddr.toNat 8 p → ¬Within (s0.sp.toNat - 64) 64 p → s11.mem.read8 p = s0.mem.read8 p := by
      intro p hnw hns; rw [hs11_mem, hs10_mem']; exact hf2_unch64 p hnw hns
    have hs11_perm : ∀ p, s11.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s11.mem.isLazyFree p = false) := by
      intro p; rw [hs11_mem, hs10_mem']; exact hf2_perm0 p
    let evsMid : List Event := [mkEvent ex_5 f1, mkEvent ex_6 s6, mkEvent ex_7 s7, mkEvent ex_8 s8]
    let evsTail : List Event := [mkEvent ex_9 f2, mkEvent ex_10 s10]
    have dw10 : DWalk prog mkEvent 0 s10 s11 [mkEvent ex_10 s10] := dwalk_last hs10_run' hf10 rfl hs11 hs11_run'
    have hDwTail : DWalk prog mkEvent 0 f2 s11 evsTail := dwalk_flat hf2_run hf9 rfl rfl hs10 dw10
    have hDwCall2 : DWalk prog mkEvent 1 s9 s11 (evs2 ++ evsTail) :=
      dwalk_compose_call (k := 1) (Nat.le_refl 1) hDw2 hDwTail
    have dw8 := dwalk_call_step hs8_run' hf8 (by simp [ex_8, isReturn]) (by simp [ex_8, isCall]) hs9 hDwCall2
    have dw7 := dwalk_flat hs7_run' hf7 rfl rfl hs8 dw8
    have dw6 := dwalk_flat hs6_run' hf6 rfl rfl hs7 dw7
    have hDwPost : DWalk prog mkEvent 0 f1 s11 (evsMid ++ (evs2 ++ evsTail)) :=
      dwalk_flat hf1_run hf5 rfl rfl hs6 dw6
    have hDwCall1 : DWalk prog mkEvent 1 s5 s11 (evs1 ++ (evsMid ++ (evs2 ++ evsTail))) :=
      dwalk_compose_call (k := 1) (Nat.le_refl 1) hDw1 hDwPost
    let evs : List Event :=
      [mkEvent ex_0 s0, mkEvent ex_1 s1, mkEvent ex_2 s2, mkEvent ex_3 s3, mkEvent ex_4 s4] ++
        (evs1 ++ (evsMid ++ (evs2 ++ evsTail)))
    have dw4 := dwalk_call_step hs4_run' hf4 (by simp [ex_4, isReturn]) (by simp [ex_4, isCall]) hs5 hDwCall1
    have dw3 := dwalk_flat hs3_run' hf3 rfl rfl hs4 dw4
    have dw2 := dwalk_flat hs2_run' hf2 rfl rfl hs3 dw3
    have dw1 := dwalk_flat hs1_run' hf1 rfl rfl hs2 dw2
    have hDw : DWalk prog mkEvent 0 s0 s11 evs := dwalk_flat hRun hf0 rfl rfl hs1 dw1
    have hLow : ∀ ev ∈ evs, (s0.sp - ev.low).toNat ≤ 64 := by
      intro ev hev; dsimp only [evs, evsMid, evsTail] at hev
      rcases List.mem_append.mp hev with hevPre | hevRest
      · exact hpre_low ev hevPre
      · rcases List.mem_append.mp hevRest with hev1 | hevRest2
        · have h1 := hf1_low ev hev1; rw [h1, hs5_sp']; exact bv_sub_low_le s0.sp _ 48 64 rfl (by omega) (by decide)
        · rcases List.mem_append.mp hevRest2 with hevM | hevRest3
          · rcases List.mem_cons.mp hevM with rfl | hevM; · exact bv_sub_low_le s0.sp _ 48 64 hf1_sp' (by omega) (by decide)
            rcases List.mem_cons.mp hevM with rfl | hevM; · exact bv_sub_low_le s0.sp _ 48 64 hs6_sp' (by omega) (by decide)
            rcases List.mem_cons.mp hevM with rfl | hevM; · exact bv_sub_low_le s0.sp _ 48 64 hs7_sp' (by omega) (by decide)
            rcases List.mem_cons.mp hevM with rfl | hevM; · exact bv_sub_low_le s0.sp _ 48 64 hs8_sp' (by omega) (by decide)
            cases hevM
          · rcases List.mem_append.mp hevRest3 with hev2 | hevT
            · have h2 := hf2_low ev hev2; rw [hs9_sp'] at h2
              exact bv_sub_frame_le s0.sp ev.low 48 16 64 h2 hSpRoom (by omega)
            · rcases List.mem_cons.mp hevT with rfl | hevT; · exact bv_sub_low_le s0.sp _ 48 64 hf2_sp' (by omega) (by decide)
              rcases List.mem_cons.mp hevT with rfl | hevT; · dsimp only [mkEvent]; rw [hs10_sp', BitVec.sub_self]; simp
              cases hevT
    have hAcc : ∀ ev ∈ evs, ∀ acc ∈ ev.accesses,
        Within (s0.sp.toNat - 64) 64 acc.address ∨
        (acc.write = false ∧ acc.address = valAddr + 48#64 ∧ acc.bytes = 1) ∨
        (acc.write = true ∧ acc.address = outAddr ∧ acc.bytes = 8) := by
      intro ev hev acc hacc; dsimp only [evs, evsMid, evsTail] at hev
      rcases List.mem_append.mp hev with hevPre | hevRest
      · exact hpre_acc ev hevPre acc hacc
      · rcases List.mem_append.mp hevRest with hev1 | hevRest2
        · rcases hf1_acc ev hev1 acc hacc with hval | hout
          · exact Or.inr (Or.inl hval)
          · left; rw [hout.2.1]; exact bv_within_sub_direct s0.sp 64 16 hSpRoom (by omega) (by omega)
        · rcases List.mem_append.mp hevRest2 with hevM | hevRest3
          · rcases List.mem_cons.mp hevM with rfl | hevM
            · simp only [mkEvent, ex_5, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
              left; subst hacc; dsimp only [State.readReg64]; rw [hf1_sp', bv_sub_add_eq s0.sp 48 32 16 rfl]
              exact bv_within_sub_direct s0.sp 64 16 hSpRoom (by omega) (by omega)
            rcases List.mem_cons.mp hevM with rfl | hevM; · simp [mkEvent, ex_6, dataAccesses] at hacc
            rcases List.mem_cons.mp hevM with rfl | hevM
            · simp only [mkEvent, ex_7, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
                List.mem_cons, List.not_mem_nil, or_false] at hacc
              left; rcases hacc with rfl | rfl <;> (dsimp only [State.readReg64]; rw [hs7_sp'])
              · rw [bv_sub_add_eq s0.sp 48 16 32 rfl]; exact bv_within_sub_direct s0.sp 64 32 hSpRoom (by omega) (by omega)
              · rw [bv_sub_add_eq s0.sp 48 16 32 rfl, bv_sub_add_eq s0.sp 32 8 24 rfl]
                exact bv_within_sub_direct s0.sp 64 24 hSpRoom (by omega) (by omega)
            rcases List.mem_cons.mp hevM with rfl | hevM; · simp [mkEvent, ex_8, dataAccesses] at hacc
            cases hevM
          · rcases List.mem_append.mp hevRest3 with hev2 | hevT
            · rcases hf2_acc ev hev2 acc hacc with hw16 | hval | hout
              · left; rw [hs9_sp'] at hw16
                exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hw16 (by omega)
              · exact Or.inr (Or.inl hval)
              · exact Or.inr (Or.inr hout)
            · rcases List.mem_cons.mp hevT with rfl | hevT
              · simp only [mkEvent, ex_9, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
                  List.mem_cons, List.not_mem_nil, or_false] at hacc
                left; rcases hacc with rfl | rfl <;> (dsimp only [State.readReg64]; rw [hf2_sp'])
                · exact bv_within_sub_direct s0.sp 64 48 hSpRoom (by omega) (by omega)
                · rw [bv_sub_add_eq s0.sp 48 8 40 rfl]; exact bv_within_sub_direct s0.sp 64 40 hSpRoom (by omega) (by omega)
              rcases List.mem_cons.mp hevT with rfl | hevT
              · simp only [mkEvent, ex_10, dataAccesses, List.not_mem_nil] at hacc
              cases hevT
    have hLen : evs.length = if s0.mem.read8 (valAddr + 48#64) == 1#8 then 18 else 29 := by
      dsimp only [evs, evsMid, evsTail]; simp [hf1_len, hf2_len, hethFalse]
    have hTgt : evs.filterMap Event.target =
        if s0.mem.read8 (valAddr + 48#64) == 1#8 then [c1Base] else [c1Base, c2Base, c3Base] := by
      dsimp only [evs, evsMid, evsTail]
      rw [List.filterMap_append, List.filterMap_append, List.filterMap_append, List.filterMap_append,
        hpre_tgt, hf1_tgt, hf2_tgt]
      have hmid_tgt : evsMid.filterMap Event.target = [c2Base] := by
        dsimp only [evsMid]
        have ht5 : (mkEvent ex_5 f1).target = none := by simp [mkEvent, ex_5]
        have ht6 : (mkEvent ex_6 s6).target = none := by simp [mkEvent, ex_6]
        have ht7 : (mkEvent ex_7 s7).target = none := by simp [mkEvent, ex_7]
        have ht8 : (mkEvent ex_8 s8).target = some c2Base := by
          simp only [mkEvent, ex_8]
          rw [hs8_pc', show execBase + BitVec.ofNat 64 (4 * 8) = execBase + 32#64 from rfl]
          exact congrArg some (call_target_of_reach _ _ hReach2)
        simp [ht5, ht6, ht7, ht8]
      have htail_tgt : evsTail.filterMap Event.target = [] := by
        dsimp only [evsTail]
        have ht9 : (mkEvent ex_9 f2).target = none := by simp [mkEvent, ex_9]
        have ht10 : (mkEvent ex_10 s10).target = none := by simp [mkEvent, ex_10]
        simp [ht9, ht10]
      rw [hmid_tgt, htail_tgt, hethFalse]; simp
    have hKb : ∀ keep, (∀ p, Within (s0.sp.toNat - 64) 64 p → keep p = false) →
        keepBytes keep false evs =
          (if s0.mem.read8 (valAddr + 48#64) == 1#8 then [valAddr + 48#64]
           else [valAddr + 48#64, valAddr + 48#64]).filter keep ∧
        keepBytes keep true evs = (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep := by
      intro keep hkeep
      have h1 := hf1_kb keep
      have hdrop16 : keepBytes keep true evs1 = [] := by
        rw [h1.2]; rw [List.filter_eq_nil_iff]
        intro p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        rw [hkeep _ (bv_within_sub_add_off s0.sp 16 j 64 hSpRoom (by omega) (by omega) (by omega))]; decide
      have hkeep2 : ∀ p, Within (s9.sp.toNat - 16) 16 p → keep p = false := by
        intro p hp; apply hkeep; rw [hs9_sp'] at hp
        exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) (by simpa using hp : Within ((s0.sp - 48#64).toNat - 16) 16 _) (by omega)
      have h2 := hf2_kb keep hkeep2
      have hmid_kb : ∀ w, keepBytes keep w evsMid = [] := by
        intro w; dsimp only [evsMid]
        rw [keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
              simp only [mkEvent, ex_5, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
              subst hacc; exact filter_stack_drop (n := 64) (a := 16) hkeep hSpRoom (by omega) (by omega)
                (by dsimp only [State.readReg64]; rw [hf1_sp', bv_sub_add_eq s0.sp 48 32 16 rfl]) rfl),
            keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ex_6, dataAccesses]),
            keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
              simp only [mkEvent, ex_7, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
                List.mem_cons, List.not_mem_nil, or_false] at hacc
              rcases hacc with rfl | rfl
              · exact filter_stack_drop (n := 64) (a := 32) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hs7_sp', bv_sub_add_eq s0.sp 48 16 32 rfl]) rfl
              · exact filter_stack_drop (n := 64) (a := 24) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hs7_sp', bv_sub_add_eq s0.sp 48 16 32 rfl, bv_sub_add_eq s0.sp 32 8 24 rfl]) rfl),
            keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ex_8, dataAccesses]),
            keepBytes_nil]
      have htail_kb : ∀ w, keepBytes keep w evsTail = [] := by
        intro w; dsimp only [evsTail]
        rw [keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
              simp only [mkEvent, ex_9, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
                List.mem_cons, List.not_mem_nil, or_false] at hacc
              rcases hacc with rfl | rfl
              · exact filter_stack_drop (n := 64) (a := 48) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hf2_sp']) rfl
              · exact filter_stack_drop (n := 64) (a := 40) hkeep hSpRoom (by omega) (by omega) (by dsimp only [State.readReg64]; rw [hf2_sp', bv_sub_add_eq s0.sp 48 8 40 rfl]) rfl),
            keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ex_10, dataAccesses]),
            keepBytes_nil]
      refine ⟨?_, ?_⟩
      · dsimp only [evs]
        rw [keepBytes_append, keepBytes_append, keepBytes_append, keepBytes_append,
          hpre_kb keep hkeep false, h1.1, hmid_kb false, h2.1, htail_kb false, hethFalse]
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]; rw [← List.filter_append]; rfl
      · dsimp only [evs]
        rw [keepBytes_append, keepBytes_append, keepBytes_append, keepBytes_append,
          hpre_kb keep hkeep true, hdrop16, hmid_kb true, h2.2, htail_kb true]
        simp
    exact ⟨s11, evs, hDw, hs11_run', hs11_pc', hs11_sp', hs11_x29, hs11_unch64, hs11_perm, hLow, hAcc, hLen, hTgt, hKb⟩


/-! ### Callee Trace Info & Shared Tail -/

private theorem c1_trace_info {c1Base : BitVec 64} {s0 f : Arm64.State}
    {valAddr outAddr : BitVec 64} {evs : List Event}
    (hPc : s0.pc = c1Base)
    (hLoad : (Arm64.Program.ofWords c1Base c1Words.toList).CodeLoaded s0.mem)
    (hx0 : s0.readReg64 (.gpr 0#5) = valAddr)
    (hx1 : s0.readReg64 (.gpr 1#5) = outAddr)
    (hOutFit : Fits outAddr.toNat 8)
    (hCr : s0.mem.canRead (valAddr + 48#64) 1 = true)
    (hCw : s0.mem.canWrite outAddr 8 = true)
    (hDisjOut : ∀ j < 24, ¬Within outAddr.toNat 8 (c1Base + BitVec.ofNat 64 j))
    (hDw : DWalk (Arm64.Program.ofWords c1Base c1Words.toList)
      Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent 0 s0 f evs) :
    DWalk (Arm64.Program.ofWords c1Base c1Words.toList) mkEvent 0 s0 f evs ∧
    (∀ p, f.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
    (∀ ev ∈ evs, ev.low = s0.sp) ∧
    evs.length = 6 ∧
    evs.filterMap Event.target = [] ∧
    (∀ keep, keepBytes keep false evs = [valAddr + 48#64].filter keep ∧
      keepBytes keep true evs = (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep) := by
  have hRun : s0.status = .Running := by
    cases hDw with
    | last hr _ _ _ => exact hr
    | step hr _ _ _ => exact hr
  obtain ⟨f', evs', hDw1, hDw2, _, _, _, _, _, _, hPerm, hLow, _, hLen, hTgt, hKb⟩ :=
    c1_dwalk hRun hPc hLoad hx0 hx1 hOutFit hCr hCw hDisjOut
  obtain ⟨rfl, rfl⟩ := DWalk.unique hDw hDw1
  exact ⟨hDw2, hPerm, hLow, hLen, hTgt, hKb⟩

private theorem gmb_trace_info {gmbBase c2Base c3Base : BitVec 64} {s0 f : Arm64.State}
    {valAddr outAddr : BitVec 64} {evs : List Event}
    (hPc : s0.pc = gmbBase)
    (hReach2 : CallReach (gmbBase + 16#64) c2Base)
    (hReach3 : CallReach (c2Base + 12#64) c3Base)
    (hLoadG : (Arm64.Program.ofWords gmbBase
      (Lantern.Proofs.ARM64.lantern_get_max_effective_balance.linkedWords gmbBase c2Base)).CodeLoaded s0.mem)
    (hLoad2 : (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded s0.mem)
    (hLoad3 : (Arm64.Program.ofWords c3Base c3Words.toList).CodeLoaded s0.mem)
    (hx0 : s0.readReg64 (.gpr 0#5) = valAddr)
    (hx1 : s0.readReg64 (.gpr 1#5) = outAddr)
    (hOutFit : Fits outAddr.toNat 8)
    (hSpMod : s0.sp.toNat % 16 = 0)
    (hSpRoom : 48 ≤ s0.sp.toNat)
    (hStackPerm : ∀ j < 48,
      s0.mem.canRead (s0.sp - 48#64 + BitVec.ofNat 64 j) 1 = true ∧
      s0.mem.canWrite (s0.sp - 48#64 + BitVec.ofNat 64 j) 1 = true)
    (hCr : s0.mem.canRead (valAddr + 48#64) 1 = true)
    (hCw : s0.mem.canWrite outAddr 8 = true)
    (hDisjStackG : ∀ j < 76, ¬Within (s0.sp.toNat - 48) 48 (gmbBase + BitVec.ofNat 64 j))
    (hDisjStack2 : ∀ j < 24, ¬Within (s0.sp.toNat - 48) 48 (c2Base + BitVec.ofNat 64 j))
    (hDisjStack3 : ∀ j < 24, ¬Within (s0.sp.toNat - 48) 48 (c3Base + BitVec.ofNat 64 j))
    (hDisjOutStack : ∀ p, Within (s0.sp.toNat - 48) 48 p → ¬Within outAddr.toNat 8 p)
    (hDisjOutCodeG : ∀ j < 76, ¬Within outAddr.toNat 8 (gmbBase + BitVec.ofNat 64 j))
    (hDisjOutCode2 : ∀ j < 24, ¬Within outAddr.toNat 8 (c2Base + BitVec.ofNat 64 j))
    (hDisjOutCode3 : ∀ j < 24, ¬Within outAddr.toNat 8 (c3Base + BitVec.ofNat 64 j))
    (hDw : DWalk (Arm64.Program.ofWords gmbBase
      (Lantern.Proofs.ARM64.lantern_get_max_effective_balance.linkedWords gmbBase c2Base))
      mkEvent 0 s0 f evs) :
    (∀ p, f.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
    (∀ ev ∈ evs, (s0.sp - ev.low).toNat ≤ 48) ∧
    evs.length = 31 ∧
    evs.filterMap Event.target = [c2Base, c3Base] ∧
    (∀ keep, (∀ p, Within (s0.sp.toNat - 48) 48 p → keep p = false) →
      keepBytes keep false evs = [valAddr + 48#64].filter keep ∧
      keepBytes keep true evs = (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep) := by
  have hRun : s0.status = .Running := by
    cases hDw with
    | last hr _ _ _ => exact hr
    | step hr _ _ _ => exact hr
  obtain ⟨f', evs', hDw', _, _, _, _, hPerm, hLow, _, hLen, hTgt, hKb⟩ :=
    gmb_dwalk hRun hPc hReach2 hReach3 hLoadG hLoad2 hLoad3 hx0 hx1 hOutFit
      hSpMod hSpRoom hStackPerm hCr hCw hDisjStackG hDisjStack2 hDisjStack3
      hDisjOutStack hDisjOutCodeG hDisjOutCode2 hDisjOutCode3
  obtain ⟨rfl, rfl⟩ := DWalk.unique hDw hDw'
  exact ⟨hPerm, hLow, hLen, hTgt, hKb⟩

private theorem exec_trace_info {execBase c1Base c2Base c3Base : BitVec 64} {s0 f : Arm64.State}
    {valAddr outAddr : BitVec 64} {evs : List Event}
    (hPc : s0.pc = execBase)
    (hReach1 : CallReach (execBase + 16#64) c1Base)
    (hReach2 : CallReach (execBase + 32#64) c2Base)
    (hReach3 : CallReach (c2Base + 12#64) c3Base)
    (hLoadE : (Arm64.Program.ofWords execBase
      (Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.linkedWords execBase c1Base c2Base)).CodeLoaded s0.mem)
    (hLoad1 : (Arm64.Program.ofWords c1Base c1Words.toList).CodeLoaded s0.mem)
    (hLoad2 : (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded s0.mem)
    (hLoad3 : (Arm64.Program.ofWords c3Base c3Words.toList).CodeLoaded s0.mem)
    (hx0 : s0.readReg64 (.gpr 0#5) = valAddr)
    (hx1 : s0.readReg64 (.gpr 1#5) = outAddr)
    (hOutFit : Fits outAddr.toNat 8)
    (hSpMod : s0.sp.toNat % 16 = 0)
    (hSpRoom : 64 ≤ s0.sp.toNat)
    (hStackPerm : ∀ j < 64,
      s0.mem.canRead (s0.sp - 64#64 + BitVec.ofNat 64 j) 1 = true ∧
      s0.mem.canWrite (s0.sp - 64#64 + BitVec.ofNat 64 j) 1 = true)
    (hCr : s0.mem.canRead (valAddr + 48#64) 1 = true)
    (hCw : s0.mem.canWrite outAddr 8 = true)
    (hDisjValStack : ¬Within (s0.sp.toNat - 64) 64 (valAddr + 48#64))
    (hDisjStackE : ∀ j < 64, ¬Within (s0.sp.toNat - 64) 64 (execBase + BitVec.ofNat 64 j))
    (hDisjStack1 : ∀ j < 24, ¬Within (s0.sp.toNat - 64) 64 (c1Base + BitVec.ofNat 64 j))
    (hDisjStack2 : ∀ j < 24, ¬Within (s0.sp.toNat - 64) 64 (c2Base + BitVec.ofNat 64 j))
    (hDisjStack3 : ∀ j < 24, ¬Within (s0.sp.toNat - 64) 64 (c3Base + BitVec.ofNat 64 j))
    (hDisjOutStack : ∀ p, Within (s0.sp.toNat - 64) 64 p → ¬Within outAddr.toNat 8 p)
    (hDisjOutCodeE : ∀ j < 64, ¬Within outAddr.toNat 8 (execBase + BitVec.ofNat 64 j))
    (hDisjOutCode1 : ∀ j < 24, ¬Within outAddr.toNat 8 (c1Base + BitVec.ofNat 64 j))
    (hDisjOutCode2 : ∀ j < 24, ¬Within outAddr.toNat 8 (c2Base + BitVec.ofNat 64 j))
    (hDisjOutCode3 : ∀ j < 24, ¬Within outAddr.toNat 8 (c3Base + BitVec.ofNat 64 j))
    (hDw : DWalk (Arm64.Program.ofWords execBase
      (Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.linkedWords execBase c1Base c2Base))
      mkEvent 0 s0 f evs) :
    (∀ p, f.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
    (∀ ev ∈ evs, (s0.sp - ev.low).toNat ≤ 64) ∧
    evs.length = (if s0.mem.read8 (valAddr + 48#64) == 1#8 then 18 else 29) ∧
    evs.filterMap Event.target =
      (if s0.mem.read8 (valAddr + 48#64) == 1#8 then [c1Base] else [c1Base, c2Base, c3Base]) ∧
    (∀ keep, (∀ p, Within (s0.sp.toNat - 64) 64 p → keep p = false) →
      keepBytes keep false evs =
        (if s0.mem.read8 (valAddr + 48#64) == 1#8 then [valAddr + 48#64]
         else [valAddr + 48#64, valAddr + 48#64]).filter keep ∧
      keepBytes keep true evs = (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep) := by
  have hRun : s0.status = .Running := by
    cases hDw with
    | last hr _ _ _ => exact hr
    | step hr _ _ _ => exact hr
  obtain ⟨f', evs', hDw', _, _, _, _, _, hPerm, hLow, _, hLen, hTgt, hKb⟩ :=
    exec_dwalk hRun hPc hReach1 hReach2 hReach3 hLoadE hLoad1 hLoad2 hLoad3 hx0 hx1 hOutFit
      hSpMod hSpRoom hStackPerm hCr hCw hDisjValStack hDisjStackE hDisjStack1 hDisjStack2 hDisjStack3
      hDisjOutStack hDisjOutCodeE hDisjOutCode1 hDisjOutCode2 hDisjOutCode3
  obtain ⟨rfl, rfl⟩ := DWalk.unique hDw hDw'
  exact ⟨hPerm, hLow, hLen, hTgt, hKb⟩

private theorem eval_tail {prog : Arm64.Program} {base sp0 x29_0 x30_0 valAddr balAddr outAddr maxVal credVal : BitVec 64}
    {tailOff : Nat}
    (tailArr : Array Arm64.Instr)
    (htail : tailArr = #[it0, it1, it2, it3, it4, it5, it6, it7, it8, it9, it10, it11, it12, it13])
    (hfetch : ∀ (idx : Nat) (hi : idx < 14) (m : Arm64.Memory),
      prog.CodeLoaded m → prog.fetchMem m (base + BitVec.ofNat 64 (tailOff + 4 * idx)) = some (tailArr[idx]'(by subst htail; exact hi)))
    {s : Arm64.State}
    (hRun : s.status = .Running)
    (hPc : s.pc = base + BitVec.ofNat 64 tailOff)
    (hSp : s.sp = sp0 - 64#64)
    (hLoad : prog.CodeLoaded s.mem)
    (hbase : prog.base = base)
    (hlen : prog.code.length = tailOff + 56)
    (hSpMod : sp0.toNat % 16 = 0)
    (hSpRoom : 64 ≤ sp0.toNat)
    (hStackPerm : ∀ j < 64,
      s.mem.canRead (sp0 - 64#64 + BitVec.ofNat 64 j) 1 = true ∧
      s.mem.canWrite (sp0 - 64#64 + BitVec.ofNat 64 j) 1 = true)
    (hM0 : s.mem.read64 (sp0 - 64#64) = x29_0)
    (hM8 : s.mem.read64 (sp0 - 56#64) = x30_0)
    (hM16 : s.mem.read64 (sp0 - 48#64) = valAddr)
    (hM24 : s.mem.read64 (sp0 - 40#64) = balAddr)
    (hM32 : s.mem.read64 (sp0 - 32#64) = outAddr)
    (hM40 : s.mem.read64 (sp0 - 24#64) = maxVal)
    (hM48 : s.mem.read64 (sp0 - 16#64) = credVal)
    (hCredBin : credVal = 1#64 ∨ credVal = 0#64)
    (hCrEff : s.mem.canRead (valAddr + 80#64) 8 = true)
    (hCrBal : s.mem.canRead balAddr 8 = true)
    (hCwOut : s.mem.canWrite outAddr 8 = true)
    (hOutFit : Fits outAddr.toNat 8)
    (hDisjOutStack : ∀ p, Within (sp0.toNat - 64) 64 p → ¬Within outAddr.toNat 8 p)
    (hDisjOutCode : ∀ i < tailOff + 56, ¬Within outAddr.toNat 8 (base + BitVec.ofNat 64 i)) :
    ∃ f evs,
      DWalk prog mkEvent 0 s f evs ∧
      f.status = .Running ∧
      f.pc = x30_0 ∧
      f.sp = sp0 ∧
      f.readReg64 (.gpr 0#5) = 0#64 ∧
      f.readReg64 (.gpr 29#5) = x29_0 ∧
      (∀ i, 18 ≤ i → i ≤ 28 → f.readReg64 (argReg i) = s.readReg64 (argReg i)) ∧
      f.mem = s.mem.write64 outAddr
        (if ((credVal == 1#64) &&
              decide ((s.mem.read64 (valAddr + 80#64)).toNat = maxVal.toNat) &&
              decide (maxVal.toNat < (s.mem.read64 balAddr).toNat)) = true
         then 1#64 else 0#64) ∧
      (∀ p, ¬Within outAddr.toNat 8 p → f.mem.read8 p = s.mem.read8 p) ∧
      (∀ ev ∈ evs, (sp0 - ev.low).toNat ≤ 64) ∧
      evs.length = 14 ∧
      evs.filterMap Event.target = [] ∧
      (∀ keep, (∀ p, Within (sp0.toNat - 64) 64 p → keep p = false) →
        keepBytes keep false evs =
          ((DataAccess.addresses { write := false, address := valAddr + 80#64, bytes := 8 }).filter keep ++
           (DataAccess.addresses { write := false, address := balAddr, bytes := 8 }).filter keep) ∧
        keepBytes keep true evs =
          (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep) := by
  have hfetch' (idx : Nat) (hi : idx < 14) (m : Arm64.Memory) (hl : prog.CodeLoaded m) :
      prog.fetchMem m (base + BitVec.ofNat 64 (tailOff + 4 * idx)) =
        some ((#[it0, it1, it2, it3, it4, it5, it6, it7, it8, it9, it10, it11, it12, it13])[idx]'hi) := by
    have h := hfetch idx hi m hl
    subst htail; exact h
  have hspA : s.spAligned = true := by
    unfold State.spAligned; rw [hSp]; exact spAligned_of_mod16 _ (bv_sp_mod16 sp0 64 hSpMod (by decide) hSpRoom)
  have hcr16 : s.mem.canRead (s.sp + 16#64) 8 = true := by
    rw [hSp]; exact canRead8_of_stack (off := 16) hSpRoom (by omega) fun j hj => (hStackPerm j hj).1
  have hcr24 : s.mem.canRead (s.sp + 16#64 + 8#64) 8 = true := by
    rw [hSp, show sp0 - 64#64 + 16#64 + 8#64 = sp0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 24 from by bv_omega]
    exact canRead8_of_stack (off := 24) hSpRoom (by omega) fun j hj => (hStackPerm j hj).1
  -- 0: ldp x0, x1, [sp, #16]
  have hf0 : prog.fetchMem s.mem s.pc = some it0 := by
    have h := hfetch' 0 (by omega) s.mem hLoad
    rw [Nat.mul_zero, Nat.add_zero] at h; rw [hPc]; exact h
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = prog.evalInst it0 s := ⟨_, rfl⟩
  obtain ⟨ht1_run, ht1_pc, ht1_sp, ht1_mem, _, ht1_x0', ht1_x1', ht1_reg⟩ :=
    step_ldp_offset_sp ht1 hspA hcr16 hcr24 (by decide)
  have ht1_run' : t1.status = .Running := ht1_run.trans hRun
  have ht1_pc' : t1.pc = base + BitVec.ofNat 64 (tailOff + 4 * 1) := by rw [ht1_pc, hPc]; exact bv_pc_add_nat base tailOff 4 (tailOff + 4 * 1) (by omega)
  have ht1_sp' : t1.sp = sp0 - 64#64 := ht1_sp.trans hSp
  have ht1_mem' : t1.mem = s.mem := ht1_mem
  have ht1_x0 : t1.readReg64 (.gpr 0#5) = valAddr := by
    rw [ht1_x0' (by decide), hSp, bv_sub_add_eq sp0 64 16 48 rfl, hM16]
  have ht1_x1 : t1.readReg64 (.gpr 1#5) = balAddr := by
    rw [ht1_x1' (by decide), hSp, bv_sub_add_eq sp0 64 16 48 rfl, bv_sub_add_eq sp0 48 8 40 rfl, hM24]
  -- 1: ldr x9, [sp, #48]
  have ht1_spA : t1.spAligned = true := by unfold State.spAligned; rw [ht1_sp', ← hSp]; exact hspA
  have ht1_cr48 : t1.mem.canRead (t1.sp + 48#64) 8 = true := by
    rw [ht1_sp', ht1_mem']
    exact canRead8_of_stack (off := 48) hSpRoom (by omega) fun j hj => (hStackPerm j hj).1
  have hf1 : prog.fetchMem t1.mem t1.pc = some it1 := by
    rw [ht1_pc', ht1_mem']; exact hfetch' 1 (by omega) s.mem hLoad
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = prog.evalInst it1 t1 := ⟨_, rfl⟩
  obtain ⟨ht2_run, ht2_pc, ht2_sp, ht2_mem, _, ht2_x9', ht2_reg⟩ :=
    step_ldr_offset_sp ht2 ht1_spA ht1_cr48
  have ht2_run' : t2.status = .Running := ht2_run.trans ht1_run'
  have ht2_pc' : t2.pc = base + BitVec.ofNat 64 (tailOff + 4 * 2) := by rw [ht2_pc, ht1_pc', bv_pc_off_step]
  have ht2_sp' : t2.sp = sp0 - 64#64 := ht2_sp.trans ht1_sp'
  have ht2_mem' : t2.mem = s.mem := ht2_mem.trans ht1_mem'
  have ht2_x0 : t2.readReg64 (.gpr 0#5) = valAddr := (ht2_reg 0#5 (by decide)).trans ht1_x0
  have ht2_x1 : t2.readReg64 (.gpr 1#5) = balAddr := (ht2_reg 1#5 (by decide)).trans ht1_x1
  have ht2_x9 : t2.readReg64 (.gpr 9#5) = credVal := by
    rw [ht2_x9' (by decide), ht1_sp', ht1_mem', bv_sub_add_eq sp0 64 48 16 rfl, hM48]
  -- 2: ldr x10, [sp, #40]
  have ht2_spA : t2.spAligned = true := by unfold State.spAligned; rw [ht2_sp', ← hSp]; exact hspA
  have ht2_cr40 : t2.mem.canRead (t2.sp + 40#64) 8 = true := by
    rw [ht2_sp', ht2_mem']
    exact canRead8_of_stack (off := 40) hSpRoom (by omega) fun j hj => (hStackPerm j hj).1
  have hf2 : prog.fetchMem t2.mem t2.pc = some it2 := by
    rw [ht2_pc', ht2_mem']; exact hfetch' 2 (by omega) s.mem hLoad
  obtain ⟨t3, ht3⟩ : ∃ t3, t3 = prog.evalInst it2 t2 := ⟨_, rfl⟩
  obtain ⟨ht3_run, ht3_pc, ht3_sp, ht3_mem, _, ht3_x10', ht3_reg⟩ :=
    step_ldr_offset_sp ht3 ht2_spA ht2_cr40
  have ht3_run' : t3.status = .Running := ht3_run.trans ht2_run'
  have ht3_pc' : t3.pc = base + BitVec.ofNat 64 (tailOff + 4 * 3) := by rw [ht3_pc, ht2_pc', bv_pc_off_step]
  have ht3_sp' : t3.sp = sp0 - 64#64 := ht3_sp.trans ht2_sp'
  have ht3_mem' : t3.mem = s.mem := ht3_mem.trans ht2_mem'
  have ht3_x0 : t3.readReg64 (.gpr 0#5) = valAddr := (ht3_reg 0#5 (by decide)).trans ht2_x0
  have ht3_x1 : t3.readReg64 (.gpr 1#5) = balAddr := (ht3_reg 1#5 (by decide)).trans ht2_x1
  have ht3_x9 : t3.readReg64 (.gpr 9#5) = credVal := (ht3_reg 9#5 (by decide)).trans ht2_x9
  have ht3_x10 : t3.readReg64 (.gpr 10#5) = maxVal := by
    rw [ht3_x10' (by decide), ht2_sp', ht2_mem', bv_sub_add_eq sp0 64 40 24 rfl, hM40]
  -- 3: ldr x11, [x0, #80]
  have hf3 : prog.fetchMem t3.mem t3.pc = some it3 := by
    rw [ht3_pc', ht3_mem']; exact hfetch' 3 (by omega) s.mem hLoad
  obtain ⟨t4, ht4⟩ : ∃ t4, t4 = prog.evalInst it3 t3 := ⟨_, rfl⟩
  obtain ⟨ht4_run, ht4_pc, ht4_sp, ht4_mem, _, ht4_x11', ht4_reg⟩ :=
    step_ldr_offset_gpr ht4 (by rw [ht3_mem', ht3_x0]; exact hCrEff)
  have ht4_run' : t4.status = .Running := ht4_run.trans ht3_run'
  have ht4_pc' : t4.pc = base + BitVec.ofNat 64 (tailOff + 4 * 4) := by rw [ht4_pc, ht3_pc', bv_pc_off_step]
  have ht4_sp' : t4.sp = sp0 - 64#64 := ht4_sp.trans ht3_sp'
  have ht4_mem' : t4.mem = s.mem := ht4_mem.trans ht3_mem'
  have ht4_x1 : t4.readReg64 (.gpr 1#5) = balAddr := (ht4_reg 1#5 (by decide)).trans ht3_x1
  have ht4_x9 : t4.readReg64 (.gpr 9#5) = credVal := (ht4_reg 9#5 (by decide)).trans ht3_x9
  have ht4_x10 : t4.readReg64 (.gpr 10#5) = maxVal := (ht4_reg 10#5 (by decide)).trans ht3_x10
  have ht4_x11 : t4.readReg64 (.gpr 11#5) = s.mem.read64 (valAddr + 80#64) := by
    rw [ht4_x11' (by decide), ht3_mem', ht3_x0]; rfl
  -- 4: subs xzr, x11, x10
  have hf4 : prog.fetchMem t4.mem t4.pc = some it4 := by
    rw [ht4_pc', ht4_mem']; exact hfetch' 4 (by omega) s.mem hLoad
  obtain ⟨t5, ht5⟩ : ∃ t5, t5 = prog.evalInst it4 t4 := ⟨_, rfl⟩
  obtain ⟨ht5_run, ht5_pc, ht5_sp, ht5_mem, ht5_ps, ht5_reg⟩ := step_subsShift_xzr ht5
  have ht5_run' : t5.status = .Running := ht5_run.trans ht4_run'
  have ht5_pc' : t5.pc = base + BitVec.ofNat 64 (tailOff + 4 * 5) := by rw [ht5_pc, ht4_pc', bv_pc_off_step]
  have ht5_sp' : t5.sp = sp0 - 64#64 := ht5_sp.trans ht4_sp'
  have ht5_mem' : t5.mem = s.mem := ht5_mem.trans ht4_mem'
  have ht5_x1 : t5.readReg64 (.gpr 1#5) = balAddr := (ht5_reg 1#5).trans ht4_x1
  have ht5_x9 : t5.readReg64 (.gpr 9#5) = credVal := (ht5_reg 9#5).trans ht4_x9
  have ht5_x10 : t5.readReg64 (.gpr 10#5) = maxVal := (ht5_reg 10#5).trans ht4_x10
  -- 5: csel x9, x9, xzr, eq
  have hf5 : prog.fetchMem t5.mem t5.pc = some it5 := by
    rw [ht5_pc', ht5_mem']; exact hfetch' 5 (by omega) s.mem hLoad
  obtain ⟨t6, ht6⟩ : ∃ t6, t6 = prog.evalInst it5 t5 := ⟨_, rfl⟩
  obtain ⟨ht6_run, ht6_pc, ht6_sp, ht6_mem, _, ht6_x9', ht6_reg⟩ := step_condSelect_gpr ht6
  have ht6_run' : t6.status = .Running := ht6_run.trans ht5_run'
  have ht6_pc' : t6.pc = base + BitVec.ofNat 64 (tailOff + 4 * 6) := by rw [ht6_pc, ht5_pc', bv_pc_off_step]
  have ht6_sp' : t6.sp = sp0 - 64#64 := ht6_sp.trans ht5_sp'
  have ht6_mem' : t6.mem = s.mem := ht6_mem.trans ht5_mem'
  have ht6_x1 : t6.readReg64 (.gpr 1#5) = balAddr := (ht6_reg 1#5 (by decide)).trans ht5_x1
  have ht6_x10 : t6.readReg64 (.gpr 10#5) = maxVal := (ht6_reg 10#5 (by decide)).trans ht5_x10
  have ht6_x9 : t6.readReg64 (.gpr 9#5) =
      if decide ((s.mem.read64 (valAddr + 80#64)).toNat = maxVal.toNat) = true then credVal else 0#64 := by
    have h := ht6_x9' (by decide)
    dsimp only [State.readReg] at h
    have h0 : t5.readReg64 .xzr = 0#64 := rfl
    rw [h0, ht5_x9, ht5_ps, ht4_x11, ht4_x10] at h
    have hcond : ConditionHolds .EQ (AddWithCarry64 (s.mem.read64 (valAddr + 80#64)) (~~~maxVal) true).2 =
        decide ((s.mem.read64 (valAddr + 80#64)).toNat = maxVal.toNat) :=
      (addWithCarry64_sub_ps (s.mem.read64 (valAddr + 80#64)) maxVal).1
    rw [hcond] at h; exact h
  -- 6: ldr x11, [x1, #0]
  have hf6 : prog.fetchMem t6.mem t6.pc = some it6 := by
    rw [ht6_pc', ht6_mem']; exact hfetch' 6 (by omega) s.mem hLoad
  obtain ⟨t7, ht7⟩ : ∃ t7, t7 = prog.evalInst it6 t6 := ⟨_, rfl⟩
  obtain ⟨ht7_run, ht7_pc, ht7_sp, ht7_mem, _, ht7_x11', ht7_reg⟩ :=
    step_ldr_offset_gpr ht7 (by rw [ht6_mem', ht6_x1, BitVec.add_zero]; exact hCrBal)
  have ht7_run' : t7.status = .Running := ht7_run.trans ht6_run'
  have ht7_pc' : t7.pc = base + BitVec.ofNat 64 (tailOff + 4 * 7) := by rw [ht7_pc, ht6_pc', bv_pc_off_step]
  have ht7_sp' : t7.sp = sp0 - 64#64 := ht7_sp.trans ht6_sp'
  have ht7_mem' : t7.mem = s.mem := ht7_mem.trans ht6_mem'
  have ht7_x9 : t7.readReg64 (.gpr 9#5) = t6.readReg64 (.gpr 9#5) := ht7_reg 9#5 (by decide)
  have ht7_x10 : t7.readReg64 (.gpr 10#5) = maxVal := (ht7_reg 10#5 (by decide)).trans ht6_x10
  have ht7_x11 : t7.readReg64 (.gpr 11#5) = s.mem.read64 balAddr := by
    rw [ht7_x11' (by decide), ht6_mem', ht6_x1, BitVec.add_zero]; rfl
  -- 7: subs xzr, x11, x10
  have hf7 : prog.fetchMem t7.mem t7.pc = some it7 := by
    rw [ht7_pc', ht7_mem']; exact hfetch' 7 (by omega) s.mem hLoad
  obtain ⟨t8, ht8⟩ : ∃ t8, t8 = prog.evalInst it7 t7 := ⟨_, rfl⟩
  obtain ⟨ht8_run, ht8_pc, ht8_sp, ht8_mem, ht8_ps, ht8_reg⟩ := step_subsShift_xzr ht8
  have ht8_run' : t8.status = .Running := ht8_run.trans ht7_run'
  have ht8_pc' : t8.pc = base + BitVec.ofNat 64 (tailOff + 4 * 8) := by rw [ht8_pc, ht7_pc', bv_pc_off_step]
  have ht8_sp' : t8.sp = sp0 - 64#64 := ht8_sp.trans ht7_sp'
  have ht8_mem' : t8.mem = s.mem := ht8_mem.trans ht7_mem'
  have ht8_x9 : t8.readReg64 (.gpr 9#5) = t6.readReg64 (.gpr 9#5) := (ht8_reg 9#5).trans ht7_x9
  -- 8: csel x9, x9, xzr, hi
  have hf8 : prog.fetchMem t8.mem t8.pc = some it8 := by
    rw [ht8_pc', ht8_mem']; exact hfetch' 8 (by omega) s.mem hLoad
  obtain ⟨t9, ht9⟩ : ∃ t9, t9 = prog.evalInst it8 t8 := ⟨_, rfl⟩
  obtain ⟨ht9_run, ht9_pc, ht9_sp, ht9_mem, _, ht9_x9', ht9_reg⟩ := step_condSelect_gpr ht9
  have ht9_run' : t9.status = .Running := ht9_run.trans ht8_run'
  have ht9_pc' : t9.pc = base + BitVec.ofNat 64 (tailOff + 4 * 9) := by rw [ht9_pc, ht8_pc', bv_pc_off_step]
  have ht9_sp' : t9.sp = sp0 - 64#64 := ht9_sp.trans ht8_sp'
  have ht9_mem' : t9.mem = s.mem := ht9_mem.trans ht8_mem'
  have ht9_x9 : t9.readReg64 (.gpr 9#5) =
      (if ((credVal == 1#64) &&
            decide ((s.mem.read64 (valAddr + 80#64)).toNat = maxVal.toNat) &&
            decide (maxVal.toNat < (s.mem.read64 balAddr).toNat)) = true
       then 1#64 else 0#64) := by
    have h := ht9_x9' (by decide)
    dsimp only [State.readReg] at h
    have h0 : t8.readReg64 .xzr = 0#64 := rfl
    rw [h0, ht8_x9, ht8_ps, ht7_x11, ht7_x10, ht6_x9] at h
    have hcond : ConditionHolds .HI (AddWithCarry64 (s.mem.read64 balAddr) (~~~maxVal) true).2 =
        decide (maxVal.toNat < (s.mem.read64 balAddr).toNat) :=
      (addWithCarry64_sub_ps (s.mem.read64 balAddr) maxVal).2
    rw [hcond] at h
    rw [h]
    rcases hCredBin with rfl | rfl
    · cases decide ((s.mem.read64 (valAddr + 80#64)).toNat = maxVal.toNat) <;>
        cases decide (maxVal.toNat < (s.mem.read64 balAddr).toNat) <;> rfl
    · cases decide ((s.mem.read64 (valAddr + 80#64)).toNat = maxVal.toNat) <;>
        cases decide (maxVal.toNat < (s.mem.read64 balAddr).toNat) <;> rfl
  -- 9: ldr x2, [sp, #32]
  have ht9_spA : t9.spAligned = true := by unfold State.spAligned; rw [ht9_sp', ← hSp]; exact hspA
  have ht9_cr32 : t9.mem.canRead (t9.sp + 32#64) 8 = true := by
    rw [ht9_sp', ht9_mem']
    exact canRead8_of_stack (off := 32) hSpRoom (by omega) fun j hj => (hStackPerm j hj).1
  have hf9 : prog.fetchMem t9.mem t9.pc = some it9 := by
    rw [ht9_pc', ht9_mem']; exact hfetch' 9 (by omega) s.mem hLoad
  obtain ⟨t10, ht10⟩ : ∃ t10, t10 = prog.evalInst it9 t9 := ⟨_, rfl⟩
  obtain ⟨ht10_run, ht10_pc, ht10_sp, ht10_mem, _, ht10_x2', ht10_reg⟩ :=
    step_ldr_offset_sp ht10 ht9_spA ht9_cr32
  have ht10_run' : t10.status = .Running := ht10_run.trans ht9_run'
  have ht10_pc' : t10.pc = base + BitVec.ofNat 64 (tailOff + 4 * 10) := by rw [ht10_pc, ht9_pc', bv_pc_off_step]
  have ht10_sp' : t10.sp = sp0 - 64#64 := ht10_sp.trans ht9_sp'
  have ht10_mem' : t10.mem = s.mem := ht10_mem.trans ht9_mem'
  have ht10_x9 : t10.readReg64 (.gpr 9#5) = t9.readReg64 (.gpr 9#5) := ht10_reg 9#5 (by decide)
  have ht10_x2 : t10.readReg64 (.gpr 2#5) = outAddr := by
    rw [ht10_x2' (by decide), ht9_sp', ht9_mem', bv_sub_add_eq sp0 64 32 32 rfl, hM32]
  -- 10: str x9, [x2, #0]
  have ht10_cw : t10.mem.canWrite (t10.readReg64 (.gpr 2#5) + 0#64) 8 = true := by
    rw [ht10_x2, BitVec.add_zero, ht10_mem']; exact hCwOut
  have hf10 : prog.fetchMem t10.mem t10.pc = some it10 := by
    rw [ht10_pc', ht10_mem']; exact hfetch' 10 (by omega) s.mem hLoad
  obtain ⟨t11, ht11⟩ : ∃ t11, t11 = prog.evalInst it10 t10 := ⟨_, rfl⟩
  obtain ⟨ht11_run, ht11_pc, ht11_sp, ht11_mem, _, ht11_reg⟩ :=
    step_str_offset_gpr ht11 ht10_cw
  have ht11_run' : t11.status = .Running := ht11_run.trans ht10_run'
  have ht11_pc' : t11.pc = base + BitVec.ofNat 64 (tailOff + 4 * 11) := by rw [ht11_pc, ht10_pc', bv_pc_off_step]
  have ht11_sp' : t11.sp = sp0 - 64#64 := ht11_sp.trans ht10_sp'
  have ht11_mem' : t11.mem = s.mem.write64 outAddr
      (if ((credVal == 1#64) &&
            decide ((s.mem.read64 (valAddr + 80#64)).toNat = maxVal.toNat) &&
            decide (maxVal.toNat < (s.mem.read64 balAddr).toNat)) = true
       then 1#64 else 0#64) := by
    rw [ht10_mem', ht10_x2, BitVec.add_zero, ht10_x9, ht9_x9] at ht11_mem; exact ht11_mem
  have ht11_perm : ∀ p, t11.mem.perm p = s.mem.perm p ∧ (s.mem.isLazyFree p = false → t11.mem.isLazyFree p = false) := by
    intro p; rw [ht11_mem']
    exact ⟨perm_write64 _ _ p _, fun hp => isLazyFree_write64_false _ _ p _ hp⟩
  have ht11_unch : ∀ p, ¬Within outAddr.toNat 8 p → t11.mem.read8 p = s.mem.read8 p := by
    intro p hnw; rw [ht11_mem']
    refine read8_write64_ne_of_forall _ outAddr _ p fun k hk heq => ?_
    apply hnw; unfold Within; unfold Fits at hOutFit
    rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]; omega
  have ht11_load : prog.CodeLoaded t11.mem :=
    codeLoaded_of_mem_eq hLoad (fun j hj => by rw [hbase]; exact ht11_unch _ (hDisjOutCode j (by omega)))
      (fun p => (ht11_perm p).1) (fun p hp => (ht11_perm p).2 hp)
  -- 11: mov x0, #0
  have hf11 : prog.fetchMem t11.mem t11.pc = some it11 := by
    rw [ht11_pc']; exact hfetch' 11 (by omega) t11.mem ht11_load
  obtain ⟨t12, ht12⟩ : ∃ t12, t12 = prog.evalInst it11 t11 := ⟨_, rfl⟩
  obtain ⟨ht12_run, ht12_pc, ht12_sp, ht12_mem, _, ht12_x0', ht12_reg⟩ := step_moveWide_gpr ht12
  have ht12_run' : t12.status = .Running := ht12_run.trans ht11_run'
  have ht12_pc' : t12.pc = base + BitVec.ofNat 64 (tailOff + 4 * 12) := by rw [ht12_pc, ht11_pc', bv_pc_off_step]
  have ht12_sp' : t12.sp = sp0 - 64#64 := ht12_sp.trans ht11_sp'
  have ht12_mem' : t12.mem = t11.mem := ht12_mem
  have ht12_x0 : t12.readReg64 (.gpr 0#5) = 0#64 := ht12_x0' (by decide)
  -- 12: ldp x29, x30, [sp], #64
  have ht12_spA : t12.spAligned = true := by unfold State.spAligned; rw [ht12_sp', ← hSp]; exact hspA
  have ht12_cr1 : t12.mem.canRead t12.sp 8 = true := by
    rw [ht12_sp', ht12_mem']
    exact canRead_of_perm_mono (fun p => (ht11_perm p).1) (fun p hp => (ht11_perm p).2 hp) _ _
      (canRead8_of_stack0 hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
  have ht12_cr2 : t12.mem.canRead (t12.sp + 8#64) 8 = true := by
    rw [ht12_sp', ht12_mem']
    exact canRead_of_perm_mono (fun p => (ht11_perm p).1) (fun p hp => (ht11_perm p).2 hp) _ _
      (canRead8_of_stack hSpRoom (by omega) fun j hj => (hStackPerm j hj).1)
  have hf12 : prog.fetchMem t12.mem t12.pc = some it12 := by
    rw [ht12_pc', ht12_mem']; exact hfetch' 12 (by omega) t11.mem ht11_load
  obtain ⟨t13, ht13⟩ : ∃ t13, t13 = prog.evalInst it12 t12 := ⟨_, rfl⟩
  obtain ⟨ht13_run, ht13_pc, ht13_sp, ht13_mem, _, ht13_x29', ht13_x30', ht13_reg⟩ :=
    step_ldp_post_sp ht13 ht12_spA ht12_cr1 ht12_cr2 (by decide)
  have ht13_run' : t13.status = .Running := ht13_run.trans ht12_run'
  have ht13_pc' : t13.pc = base + BitVec.ofNat 64 (tailOff + 4 * 13) := by rw [ht13_pc, ht12_pc', bv_pc_off_step]
  have ht13_sp' : t13.sp = sp0 := by rw [ht13_sp, ht12_sp', bv_sub_add_cancel]
  have ht13_mem' : t13.mem = t11.mem := ht13_mem.trans ht12_mem'
  have ht13_x0 : t13.readReg64 (.gpr 0#5) = 0#64 := (ht13_reg 0#5 (by decide) (by decide)).trans ht12_x0
  have ht13_x29 : t13.readReg64 (.gpr 29#5) = x29_0 := by
    rw [ht13_x29' (by decide), ht12_sp', ht12_mem']
    have h64 : t11.mem.read64 (sp0 - 64#64) = s.mem.read64 (sp0 - 64#64) :=
      read64_eq_of_read8_eq fun j hj => ht11_unch _ (hDisjOutStack _
        (bv_within_sub_add_off sp0 64 j 64 hSpRoom (by omega) (by omega) (by omega)))
    rw [h64, hM0]
  have ht13_x30 : t13.readReg64 (.gpr 30#5) = x30_0 := by
    rw [ht13_x30' (by decide), ht12_sp', ht12_mem', bv_sub_add_eq sp0 64 8 56 rfl]
    have h64 : t11.mem.read64 (sp0 - 56#64) = s.mem.read64 (sp0 - 56#64) :=
      read64_eq_of_read8_eq fun j hj => ht11_unch _ (hDisjOutStack _
        (bv_within_sub_add_off sp0 56 j 64 hSpRoom (by omega) (by omega) (by omega)))
    rw [h64, hM8]
  -- 13: ret x30
  have hf13 : prog.fetchMem t13.mem t13.pc = some it13 := by
    rw [ht13_pc', ht13_mem']; exact hfetch' 13 (by omega) t11.mem ht11_load
  obtain ⟨t14, ht14⟩ : ∃ t14, t14 = prog.evalInst it13 t13 := ⟨_, rfl⟩
  obtain ⟨ht14_run, ht14_pc, ht14_sp, ht14_mem, _, ht14_reg⟩ := step_ret ht14
  have ht14_run' : t14.status = .Running := ht14_run.trans ht13_run'
  have ht14_pc' : t14.pc = x30_0 := ht14_pc.trans ht13_x30
  have ht14_sp' : t14.sp = sp0 := ht14_sp.trans ht13_sp'
  have ht14_x0 : t14.readReg64 (.gpr 0#5) = 0#64 := (ht14_reg 0#5).trans ht13_x0
  have ht14_x29 : t14.readReg64 (.gpr 29#5) = x29_0 := (ht14_reg 29#5).trans ht13_x29
  have ht14_mem' : t14.mem = s.mem.write64 outAddr
      (if ((credVal == 1#64) &&
            decide ((s.mem.read64 (valAddr + 80#64)).toNat = maxVal.toNat) &&
            decide (maxVal.toNat < (s.mem.read64 balAddr).toNat)) = true
       then 1#64 else 0#64) := ht14_mem.trans (ht13_mem'.trans ht11_mem')
  have ht14_unch : ∀ p, ¬Within outAddr.toNat 8 p → t14.mem.read8 p = s.mem.read8 p := by
    intro p hnw; rw [ht14_mem, ht13_mem']; exact ht11_unch p hnw
  have ht14_pres : ∀ i, 18 ≤ i → i ≤ 28 → t14.readReg64 (argReg i) = s.readReg64 (argReg i) := by
    intro i hi1 hi2
    have hne : ∀ (k : Nat), k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 29 ∨ k = 30 →
        BitVec.ofNat 5 i ≠ BitVec.ofNat 5 k := by
      intro k hk heq
      have hnat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at hnat
      have hi32 : i % 32 = i := Nat.mod_eq_of_lt (by omega)
      rw [hi32] at hnat
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    change t14.readReg64 (.gpr (BitVec.ofNat 5 i)) = s.readReg64 (.gpr (BitVec.ofNat 5 i))
    rw [ht14_reg, ht13_reg _ (hne 29 (by omega)) (hne 30 (by omega)),
      ht12_reg _ (hne 0 (by omega)), ht11_reg, ht10_reg _ (hne 2 (by omega)),
      ht9_reg _ (hne 9 (by omega)), ht8_reg, ht7_reg _ (hne 11 (by omega)),
      ht6_reg _ (hne 9 (by omega)), ht5_reg, ht4_reg _ (hne 11 (by omega)),
      ht3_reg _ (hne 10 (by omega)), ht2_reg _ (hne 9 (by omega)),
      ht1_reg _ (hne 0 (by omega)) (hne 1 (by omega))]
  let evs : List Event :=
    [mkEvent it0 s, mkEvent it1 t1, mkEvent it2 t2, mkEvent it3 t3, mkEvent it4 t4,
     mkEvent it5 t5, mkEvent it6 t6, mkEvent it7 t7, mkEvent it8 t8, mkEvent it9 t9,
     mkEvent it10 t10, mkEvent it11 t11, mkEvent it12 t12, mkEvent it13 t13]
  have dw13 : DWalk prog mkEvent 0 t13 t14 [mkEvent it13 t13] := dwalk_last ht13_run' hf13 rfl ht14 ht14_run'
  have dw12 := dwalk_flat ht12_run' hf12 rfl rfl ht13 dw13
  have dw11 := dwalk_flat ht11_run' hf11 rfl rfl ht12 dw12
  have dw10 := dwalk_flat ht10_run' hf10 rfl rfl ht11 dw11
  have dw9  := dwalk_flat ht9_run'  hf9  rfl rfl ht10 dw10
  have dw8  := dwalk_flat ht8_run'  hf8  rfl rfl ht9  dw9
  have dw7  := dwalk_flat ht7_run'  hf7  rfl rfl ht8  dw8
  have dw6  := dwalk_flat ht6_run'  hf6  rfl rfl ht7  dw7
  have dw5  := dwalk_flat ht5_run'  hf5  rfl rfl ht6  dw6
  have dw4  := dwalk_flat ht4_run'  hf4  rfl rfl ht5  dw5
  have dw3  := dwalk_flat ht3_run'  hf3  rfl rfl ht4  dw4
  have dw2  := dwalk_flat ht2_run'  hf2  rfl rfl ht3  dw3
  have dw1  := dwalk_flat ht1_run'  hf1  rfl rfl ht2  dw2
  have hDw  := dwalk_flat hRun      hf0  rfl rfl ht1  dw1
  have hLow : ∀ ev ∈ evs, (sp0 - ev.low).toNat ≤ 64 := by
    intro ev hev; dsimp only [evs] at hev
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le sp0 _ 64 64 hSp (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le sp0 _ 64 64 ht1_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le sp0 _ 64 64 ht2_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le sp0 _ 64 64 ht3_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le sp0 _ 64 64 ht4_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le sp0 _ 64 64 ht5_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le sp0 _ 64 64 ht6_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le sp0 _ 64 64 ht7_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le sp0 _ 64 64 ht8_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le sp0 _ 64 64 ht9_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le sp0 _ 64 64 ht10_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le sp0 _ 64 64 ht11_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · exact bv_sub_low_le sp0 _ 64 64 ht12_sp' (by omega) (by decide)
    rcases List.mem_cons.mp hev with rfl | hev; · dsimp only [mkEvent]; rw [ht13_sp', BitVec.sub_self]; simp
    cases hev
  have hTgt : evs.filterMap Event.target = [] := by
    simp [evs, mkEvent, it0, it1, it2, it3, it4, it5, it6, it7, it8, it9, it10, it11, it12, it13]
  have hKb : ∀ keep, (∀ p, Within (sp0.toNat - 64) 64 p → keep p = false) →
      keepBytes keep false evs =
        ((DataAccess.addresses { write := false, address := valAddr + 80#64, bytes := 8 }).filter keep ++
         (DataAccess.addresses { write := false, address := balAddr, bytes := 8 }).filter keep) ∧
      keepBytes keep true evs =
        (DataAccess.addresses { write := true, address := outAddr, bytes := 8 }).filter keep := by
    intro keep hkeep
    refine ⟨?_, ?_⟩
    · dsimp only [evs]
      rw [keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
            simp only [mkEvent, it0, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false] at hacc
            rcases hacc with rfl | rfl
            · exact filter_stack_drop (n := 64) (a := 48) hkeep hSpRoom (by omega) (by omega)
                (by dsimp only [State.readReg64]; rw [hSp, bv_sub_add_eq sp0 64 16 48 rfl]) rfl
            · exact filter_stack_drop (n := 64) (a := 40) hkeep hSpRoom (by omega) (by omega)
                (by dsimp only [State.readReg64]; rw [hSp, bv_sub_add_eq sp0 64 16 48 rfl, bv_sub_add_eq sp0 48 8 40 rfl]) rfl),
          keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
            simp only [mkEvent, it1, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
            subst hacc; exact filter_stack_drop (n := 64) (a := 16) hkeep hSpRoom (by omega) (by omega)
              (by dsimp only [State.readReg64]; rw [ht1_sp', bv_sub_add_eq sp0 64 48 16 rfl]) rfl),
          keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
            simp only [mkEvent, it2, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
            subst hacc; exact filter_stack_drop (n := 64) (a := 24) hkeep hSpRoom (by omega) (by omega)
              (by dsimp only [State.readReg64]; rw [ht2_sp', bv_sub_add_eq sp0 64 40 24 rfl]) rfl),
          keepBytes_cons_one _ _ _ _ ⟨false, valAddr + 80#64, 8⟩
            (by simp [mkEvent, it3, dataAccesses, evalAddrMode, MemWidth.bytes, ht3_x0]) rfl,
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, it4, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, it5, dataAccesses]),
          keepBytes_cons_one _ _ _ _ ⟨false, balAddr, 8⟩
            (by simp [mkEvent, it6, dataAccesses, evalAddrMode, MemWidth.bytes, ht6_x1]) rfl,
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, it7, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, it8, dataAccesses]),
          keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
            simp only [mkEvent, it9, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
            subst hacc; exact filter_stack_drop (n := 64) (a := 32) hkeep hSpRoom (by omega) (by omega)
              (by dsimp only [State.readReg64]; rw [ht9_sp', bv_sub_add_eq sp0 64 32 32 rfl]) rfl),
          keepBytes_cons_write_ne _ _ _ _ (by simp [mkEvent, it10, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, it11, dataAccesses]),
          keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
            simp only [mkEvent, it12, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false] at hacc
            rcases hacc with rfl | rfl
            · exact filter_stack_drop (n := 64) (a := 64) hkeep hSpRoom (by omega) (by omega)
                (by dsimp only [State.readReg64]; rw [ht12_sp']) rfl
            · exact filter_stack_drop (n := 64) (a := 56) hkeep hSpRoom (by omega) (by omega)
                (by dsimp only [State.readReg64]; rw [ht12_sp', bv_sub_add_eq sp0 64 8 56 rfl]) rfl),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, it13, dataAccesses]),
          keepBytes_nil, List.append_nil]
    · dsimp only [evs]
      rw [keepBytes_cons_skip _ _ _ _ (fun acc hacc hw => by
            simp only [mkEvent, it0, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false] at hacc
            rcases hacc with rfl | rfl <;> exact absurd hw Bool.false_ne_true),
          keepBytes_cons_write_ne _ _ _ _ (by simp [mkEvent, it1, dataAccesses]),
          keepBytes_cons_write_ne _ _ _ _ (by simp [mkEvent, it2, dataAccesses]),
          keepBytes_cons_write_ne _ _ _ _ (by simp [mkEvent, it3, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, it4, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, it5, dataAccesses]),
          keepBytes_cons_write_ne _ _ _ _ (by simp [mkEvent, it6, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, it7, dataAccesses]),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, it8, dataAccesses]),
          keepBytes_cons_write_ne _ _ _ _ (by simp [mkEvent, it9, dataAccesses]),
          keepBytes_cons_one _ _ _ _ ⟨true, outAddr, 8⟩
            (by simp [mkEvent, it10, dataAccesses, evalAddrMode, MemWidth.bytes, ht10_x2]) rfl,
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, it11, dataAccesses]),
          keepBytes_cons_skip _ _ _ _ (fun acc hacc hw => by
            simp only [mkEvent, it12, dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false] at hacc
            rcases hacc with rfl | rfl <;> exact absurd hw Bool.false_ne_true),
          keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, it13, dataAccesses]),
          keepBytes_nil, List.append_nil]
  exact ⟨t14, evs, hDw, ht14_run', ht14_pc', ht14_sp', ht14_x0, ht14_x29, ht14_pres,
    ht14_mem', ht14_unch, hLow, rfl, hTgt, hKb⟩


private theorem variant_imageIdx {v : Variant} (hv : v ∈ variants) (fk : Fork)
    (hfk : v.fork = some fk) :
    v.imageIdx = if 5 ≤ fk.number then 1 else 0 := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (cases hfk; decide)

private theorem caller_words0_length (base c1Base : BitVec 64) :
    (Arm64.Program.ofWords base (linkedWords0 base c1Base)).code.length = 100 := by
  let arr : Array (BitVec 32) :=
    #[words0[0], words0[1], words0[2], words0[3], words0[4], words0[5], words0[6], words0[7],
      words0[8], words0[9], blWord (callImm (base + 40#64) c1Base),
      words0[11], words0[12], words0[13], words0[14], words0[15], words0[16], words0[17],
      words0[18], words0[19], words0[20], words0[21], words0[22], words0[23], words0[24]]
  have hw : linkedWords0 base c1Base = arr.toList := rfl
  rw [hw]; exact ofWords_code_length base arr.toList

private theorem caller_words1_length (base gmbBase execBase : BitVec 64) :
    (Arm64.Program.ofWords base (linkedWords1 base gmbBase execBase)).code.length = 92 := by
  let arr : Array (BitVec 32) :=
    #[words1[0], words1[1], words1[2], words1[3], words1[4],
      blWord (callImm (base + 20#64) gmbBase),
      words1[6], words1[7],
      blWord (callImm (base + 32#64) execBase),
      words1[9], words1[10], words1[11], words1[12], words1[13], words1[14], words1[15],
      words1[16], words1[17], words1[18], words1[19], words1[20], words1[21], words1[22]]
  have hw : linkedWords1 base gmbBase execBase = arr.toList := rfl
  rw [hw]; exact ofWords_code_length base arr.toList

private theorem read64_slot_preserved {sp : BitVec 64} {a b : Nat} {m1 m2 : Arm64.Memory}
    (hroom : 64 ≤ sp.toNat) (ha : a ≤ 64) (_ha8 : 8 ≤ a) (hb : b ≤ 64) (_hb8 : 8 ≤ b)
    (hne : a ≤ b - 8 ∨ b ≤ a - 8)
    (hm : ∀ p, ¬Within (sp.toNat - b) 8 p → m1.read8 p = m2.read8 p) :
    m1.read64 (sp - BitVec.ofNat 64 a) = m2.read64 (sp - BitVec.ofNat 64 a) := by
  refine read64_eq_of_read8_eq fun j hj => hm _ fun hw => ?_
  have hlt := sp.isLt
  unfold Within at hw
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at hw
  have h1 : (2 ^ 64 - a + sp.toNat) % 2 ^ 64 = sp.toNat - a := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)] at hw
  omega

private theorem read64_slot_preserved_nat {sp : BitVec 64} {a b : Nat} {m1 m2 : Arm64.Memory}
    (hroom : 64 ≤ sp.toNat) (ha : a ≤ 64) (ha8 : 8 ≤ a) (hb : b ≤ 64) (hb8 : 8 ≤ b)
    (hne : a ≤ b - 8 ∨ b ≤ a - 8)
    (hm : ∀ p, ¬Within (sp - BitVec.ofNat 64 b).toNat 8 p → m1.read8 p = m2.read8 p) :
    m1.read64 (sp - BitVec.ofNat 64 a) = m2.read64 (sp - BitVec.ofNat 64 a) := by
  apply read64_slot_preserved hroom ha ha8 hb hb8 hne
  intro p hnw; apply hm; intro hw; apply hnw
  have hlt := sp.isLt
  unfold Within at hw ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)] at hw
  have h1 : (2 ^ 64 - b + sp.toNat) % 2 ^ 64 = sp.toNat - b := by omega
  rw [h1] at hw; exact hw

private theorem bv_sub_off_112 (sp : BitVec 64) (j : Nat) :
    sp - 112#64 + BitVec.ofNat 64 j = sp - BitVec.ofNat 64 128 + BitVec.ofNat 64 (16 + j) := by
  bv_omega

private theorem apart_of_disjoint {a na b nb : Nat} (_hna : 0 < na) (_hnb : 0 < nb)
    (ha : Fits a na) (_hb : Fits b nb)
    (h : ∀ p : BitVec 64, Within a na p → ¬Within b nb p) :
    Apart a na b nb := by
  by_cases h1 : a + na ≤ b
  · exact Or.inl h1
  · by_cases h2 : b + nb ≤ a
    · exact Or.inr h2
    · exfalso
      have hlt : max a b < 2 ^ 64 := by unfold Fits at ha; omega
      apply h (BitVec.ofNat 64 (max a b))
      · unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
      · unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega

private theorem bv_fits_sub8 (sp : BitVec 64) (off : Nat) (hoff : 8 ≤ off) (_hle : off ≤ 128)
    (_hroom : off ≤ sp.toNat) : Fits (sp - BitVec.ofNat 64 off).toNat 8 := by
  unfold Fits; have hlt := sp.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  have h1 : (2 ^ 64 - off + sp.toNat) % 2 ^ 64 = sp.toNat - off := by omega
  rw [h1]; omega

private theorem bv_align8_sub (sp : BitVec 64) (off : Nat) (hmod : sp.toNat % 16 = 0)
    (hoff8 : off % 8 = 0) (hoff : off ≤ sp.toNat) (_hle : off < 2 ^ 64) :
    (sp - BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hlt := sp.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  have h1 : (2 ^ 64 - off + sp.toNat) % 2 ^ 64 = sp.toNat - off := by omega
  rw [h1]; omega

private theorem bv_within_sub8_in_big (sp p : BitVec 64) (off n : Nat) (hroom : n ≤ sp.toNat)
    (hoff : off ≤ n) (h8 : 8 ≤ off) (hw : Within (sp - BitVec.ofNat 64 off).toNat 8 p) :
    Within (sp.toNat - n) n p := by
  unfold Within at hw ⊢; have hlt := sp.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)] at hw
  have h1 : (2 ^ 64 - off + sp.toNat) % 2 ^ 64 = sp.toNat - off := by omega
  rw [h1] at hw; omega

private theorem read64_toNat_eq_u64At_of (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (a : Nat) (hm : ∀ j < 8, mem.read8 (addr (a + j)) = m (addr (a + j))) :
    (mem.read64 (addr a)).toNat = u64At m a := by
  let m' : Lantern.Reference.Memory := fun p => mem.read8 p
  have hu : (mem.read64 (addr a)).toNat = u64At m' a :=
    Mem.read64_toNat_eq_u64At mem m' (fun _ => rfl) a
  rw [hu]
  simp only [u64At, readLE, byteAt, m']
  have h0 := hm 0 (by omega); have h1 := hm 1 (by omega); have h2 := hm 2 (by omega); have h3 := hm 3 (by omega)
  have h4 := hm 4 (by omega); have h5 := hm 5 (by omega); have h6 := hm 6 (by omega); have h7 := hm 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem bv_within_sub_sub_disj (sp p : BitVec 64) (a m b k : Nat)
    (hroom : a ≤ sp.toNat) (hb : b ≤ a)
    (hp : Within (sp.toNat - a) m p) (hw : Within (sp - BitVec.ofNat 64 b).toNat k p)
    (hdisj : sp.toNat - a + m ≤ sp.toNat - b) : False := by
  unfold Within at hp hw; have hlt := sp.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)] at hw
  have h1 : (2 ^ 64 - b + sp.toNat) % 2 ^ 64 = sp.toNat - b := by omega
  rw [h1] at hw; omega

private theorem addr_within_add_sub {base len off j : Nat}
    (hfit : Fits base len) (hbound : off + 8 ≤ len) (hj : j < 8) :
    Within base len (addr (base + off + j)) := by
  unfold Fits at hfit; unfold Within
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addr_within_0_sub {base len j : Nat}
    (hfit : Fits base len) (hbound : 8 ≤ len) (hj : j < 8) :
    Within base len (addr (base + j)) := by
  simpa [Nat.add_zero] using addr_within_add_sub (off := 0) hfit hbound hj

private theorem holdsU64_write64_bool (mem : Arm64.Memory) (a : Nat) (b : Bool) (hfit : Fits a 8) :
    HoldsU64 (mem.write64 (addr a) (if b then 1#64 else 0#64)).read8 a (if b then 1 else 0) := by
  refine ⟨by cases b <;> decide, ?_⟩
  change u64At (fun p => (mem.write64 (addr a) (if b then 1#64 else 0#64)).read8 p) a = _
  rw [Mem.readLE_write64 mem a _ hfit]
  cases b <;> rfl

private theorem bv_within_base_add {base : BitVec 64} {len j : Nat}
    (hfit : base.toNat + len ≤ 2 ^ 64) (hj : j < len) :
    Within base.toNat len (base + BitVec.ofNat 64 j) := by
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem read64_slot_preserved16 {sp : BitVec 64} {a b : Nat} {m1 m2 : Arm64.Memory}
    (hroom : 64 ≤ sp.toNat) (ha : a ≤ 64) (_ha8 : 8 ≤ a) (hb : b ≤ 64) (_hb16 : 16 ≤ b)
    (hne : a ≤ b - 16 ∨ b ≤ a - 8)
    (hm : ∀ p, ¬Within (sp.toNat - b) 16 p → m1.read8 p = m2.read8 p) :
    m1.read64 (sp - BitVec.ofNat 64 a) = m2.read64 (sp - BitVec.ofNat 64 a) := by
  refine read64_eq_of_read8_eq fun j hj => hm _ fun hw => ?_
  have hlt := sp.isLt
  unfold Within at hw
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at hw
  have h1 : (2 ^ 64 - a + sp.toNat) % 2 ^ 64 = sp.toNat - a := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)] at hw
  omega

private theorem gmb_words_length (gmbBase c2Base : BitVec 64) :
    (Arm64.Program.ofWords gmbBase
      (Lantern.Proofs.ARM64.lantern_get_max_effective_balance.linkedWords gmbBase c2Base)).code.length = 76 := by
  rw [ofWords_code_length]
  simp [Lantern.Proofs.ARM64.lantern_get_max_effective_balance.linkedWords]

private theorem exec_words_length (execBase c1Base c2Base : BitVec 64) :
    (Arm64.Program.ofWords execBase
      (Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.linkedWords execBase c1Base c2Base)).code.length = 64 := by
  rw [ofWords_code_length]
  simp [Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.linkedWords]

set_option maxHeartbeats 2000000 in
private theorem eval_branch0 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImg0 : HasImage0 e)
    (hadm : Admissible (argsList a) 128 (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (hPre : ¬(5 ≤ a.fork.number)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Returned e f ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      HoldsU64 f.mem.read8 a.out (if isPartiallyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p) ∧
      (∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p) ∧
      (∀ p ∈ dataBytes e true evs, spec.writable m a p) ∧
      (∀ c ∈ calls e evs, c ∈ spec.callees) ∧
      stackUse e evs ≤ 128 ∧
      evs.length ≤ stepBound m a ∧
      dataBytes e false evs =
        ([addr (a.validator + 48)] ++
         (DataAccess.addresses { write := false, address := addr a.validator + 80#64, bytes := 8 }) ++
         (DataAccess.addresses { write := false, address := addr a.balance, bytes := 8 })).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      calls e evs = ["lantern_has_eth1_withdrawal_credential"] ∧
      evs.length = stepBound m a := by
  rcases hImg0 with ⟨hTextBytes, hEntryOff, hMkEv, c1Base, hProg, hReach1, hC1Name, hC1Load, hC1Apart⟩
  let s0 := e.state
  have hRun : s0.status = .Running := hadm.running
  have hPc : s0.pc = e.base := by simpa [hEntryOff] using hadm.pc
  have hSpMod : s0.sp.toNat % 16 = 0 := hadm.spAligned
  have hSpRoom128 : 128 ≤ s0.sp.toNat := hadm.stackRoom
  have hSpRoom : 64 ≤ s0.sp.toNat := by omega
  have hInStack64 : ∀ p, Within (s0.sp.toNat - 64) 64 p → stack e p := by
    intro p hw; unfold stack; rw [hadm.stackBytes]; change s0.sp.toNat - 128 ≤ p.toNat ∧ p.toNat < s0.sp.toNat
    unfold Within at hw; omega
  have hStackPerm : ∀ j < 64,
      s0.mem.canRead (s0.sp - 64#64 + BitVec.ofNat 64 j) 1 = true ∧
      s0.mem.canWrite (s0.sp - 64#64 + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.stackPerm
    apply hInStack64
    exact bv_within_sub_add_off s0.sp 64 j 64 hSpRoom (by omega) (by omega) (by omega)
  have hDisjStack0 : ∀ j < 100, ¬Within (s0.sp.toNat - 64) 64 (e.base + BitVec.ofNat 64 j) := by
    intro j hj hw
    apply (hadm.stackApart _ (hInStack64 _ hw)).1
    unfold image; rw [hTextBytes]; change Within e.base.toNat 100 (e.base + BitVec.ofNat 64 j)
    unfold Within
    have hpl := hadm.placed; rw [hTextBytes] at hpl; have hb0 : bytes0.size = 100 := rfl; have hb1 : bytes1.size = 92 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hDisjStackC1 : ∀ j < 24, ¬Within (s0.sp.toNat - 64) 64 (c1Base + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hcl := hC1Load; rw [Arm64.Program.CodeLoaded] at hcl
    have hlen1 : (Arm64.Program.ofWords c1Base c1Words.toList).code.length = 24 := ofWords_code_length _ _
    have hfit : c1Base.toNat + 24 ≤ 2 ^ 64 := by have := hcl.2.1; rwa [hlen1] at this
    exact hC1Apart _ (bv_within_base_add hfit hj) (hInStack64 _ hw)
  have hDisjOutStack : ∀ p, Within (s0.sp.toNat - 64) 64 p → ¬Within a.out 8 p := by
    intro p hp; exact (hadm.stackApart p (hInStack64 p hp)).2.2
  have hValFit : Fits a.validator 128 := hEnt.2.2.1
  have hBalFit : Fits a.balance 8 := hEnt.2.2.2.2.1
  have hOutFit : Fits a.out 8 := hEnt.2.2.2.2.2.2.1
  have hDisjOutStackAddr : ∀ p, Within (s0.sp.toNat - 64) 64 p → ¬Within (addr a.out).toNat 8 p := by
    intro p hp hw
    apply hDisjOutStack p hp
    unfold Within at hw ⊢
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)] at hw
    exact hw
  have hOutFit' : Fits (addr a.out).toNat 8 := by
    unfold Fits at hOutFit ⊢; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hOutFit
  have hDisjOutCode0 : ∀ i < 100, ¬Within (addr a.out).toNat 8 (e.base + BitVec.ofNat 64 i) := by
    intro i hi hw
    apply hadm.dataApart (e.base + BitVec.ofNat 64 i)
    · change Within a.out 8 _
      unfold Within at hw ⊢
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)] at hw
      exact hw
    · unfold image; rw [hTextBytes]; change Within e.base.toNat 100 _
      unfold Within; have hpl := hadm.placed; rw [hTextBytes] at hpl; have hb0 : bytes0.size = 100 := rfl; have hb1 : bytes1.size = 92 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]; omega
  have hArg0 : s0.readReg64 (.gpr 0#5) = addr a.validator := by
    simpa [argsList, argReg] using hadm.argRegs 0 (by simp [argsList])
  have hArg1 : s0.readReg64 (.gpr 1#5) = addr a.balance := by
    simpa [argsList, argReg] using hadm.argRegs 1 (by simp [argsList])
  have hArg2 : s0.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argsList, argReg] using hadm.argRegs 2 (by simp [argsList])
  let arr0 : Array (BitVec 32) :=
    #[words0[0], words0[1], words0[2], words0[3], words0[4], words0[5], words0[6], words0[7],
      words0[8], words0[9], blWord (callImm (e.base + 40#64) c1Base),
      words0[11], words0[12], words0[13], words0[14], words0[15], words0[16], words0[17],
      words0[18], words0[19], words0[20], words0[21], words0[22], words0[23], words0[24]]
  have hw0 : linkedWords0 e.base c1Base = arr0.toList := rfl
  let prog := e.prog
  have hLoad0 : prog.CodeLoaded s0.mem := hadm.loaded
  have hProgEq : prog = Arm64.Program.ofWords e.base arr0.toList := by
    dsimp only [prog]; rw [hProg, hw0]
  have hProgBase : prog.base = e.base := by rw [hProgEq]; rfl
  have hfetch (idx : Nat) (hi : idx < 25) (mem : Arm64.Memory) (hl : prog.CodeLoaded mem) :
      prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx)) = decode arr0[idx] := by
    rw [hProgEq] at hl ⊢; exact fetch_word_at e.base arr0 mem hl ⟨idx, hi⟩
  have hSpA : s0.spAligned = true := spAligned_of_mod16 s0.sp hSpMod
  have hsp64_eq : s0.sp + (-64#64 : BitVec 64) = s0.sp - 64#64 := bv_add_neg s0.sp 64 (by decide)
  have hcwA : s0.mem.canWrite (s0.sp - 64#64) 8 = true :=
    canWrite8_of_stack0 hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hcwB : s0.mem.canWrite (s0.sp - 64#64 + 8#64) 8 = true :=
    canWrite8_of_stack (off := 8) hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  -- 0: stp x29, x30, [sp, #-64]!
  have hf0 : prog.fetchMem s0.mem s0.pc = some ip0 := by
    have h := hfetch 0 (by omega) s0.mem hLoad0
    rw [show (4 * 0 : Nat) = 0 from rfl, BitVec.add_zero] at h
    rw [hPc]; exact h.trans dec0_0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = prog.evalInst ip0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_run, hs1_pc, hs1_sp, hs1_mem, _, hs1_reg⟩ :=
    step_stp_pre_sp hs1 hSpA (by rw [hsp64_eq]; exact hcwA) (by rw [hsp64_eq]; exact hcwB)
  have hs1_run' : s1.status = .Running := hs1_run.trans hRun
  have hs1_pc' : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc, hPc]
  have hs1_sp' : s1.sp = s0.sp - 64#64 := hs1_sp.trans hsp64_eq
  have hs1_mem' : s1.mem = (s0.mem.write64 (s0.sp - 64#64) (s0.readReg64 (.gpr 29#5))).write64
      (s0.sp - 56#64) (s0.readReg64 (.gpr 30#5)) := by
    rw [hsp64_eq, bv_sub_add_eq s0.sp 64 8 56 rfl] at hs1_mem; exact hs1_mem
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false) := by
    intro p; rw [hs1_mem']
    exact ⟨(perm_write64 _ _ p _).trans (perm_write64 _ _ p _),
      fun hp => isLazyFree_write64_false _ _ p _ (isLazyFree_write64_false _ _ p _ hp)⟩
  have hs1_unch : ∀ p, ¬Within (s0.sp.toNat - 64) 64 p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hns; rw [hs1_mem']
    refine (read8_write64_ne_of_forall _ (s0.sp - 56#64) _ p fun k hk heq => ?_).trans
      (read8_write64_ne_of_forall _ (s0.sp - 64#64) _ p fun k hk heq => ?_)
    · exact bv_not_within_sub s0.sp p 56 8 64 k hns (by omega) (by omega) hk hSpRoom heq
    · exact bv_not_within_sub s0.sp p 64 8 64 k hns (by omega) (by omega) hk hSpRoom heq
  have hs1_load0 : prog.CodeLoaded s1.mem := by
    have hlen : prog.code.length = 100 := by dsimp only [prog]; rw [hProg]; exact caller_words0_length e.base c1Base
    exact codeLoaded_of_mem_eq hLoad0 (fun j hj => by rw [hProgBase]; exact hs1_unch _ (hDisjStack0 j (by omega)))
      (fun p => (hs1_perm p).1) (fun p hp => (hs1_perm p).2 hp)
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.validator := (hs1_reg 0#5).trans hArg0
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.balance := (hs1_reg 1#5).trans hArg1
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := (hs1_reg 2#5).trans hArg2
  -- 1: mov x29, sp
  have hf1 : prog.fetchMem s1.mem s1.pc = some ip1 := by
    rw [hs1_pc']; exact (hfetch 1 (by omega) s1.mem hs1_load0).trans dec0_1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = prog.evalInst ip1 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_run, hs2_pc, hs2_sp, hs2_mem, _, _, hs2_reg⟩ := step_add_sp_gpr hs2
  have hs2_run' : s2.status = .Running := hs2_run.trans hs1_run'
  have hs2_pc' : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc, hs1_pc', bv_pc_step]
  have hs2_sp' : s2.sp = s0.sp - 64#64 := hs2_sp.trans hs1_sp'
  have hs2_mem' : s2.mem = s1.mem := hs2_mem
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.validator := (hs2_reg 0#5 (by decide)).trans hs1_x0
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.balance := (hs2_reg 1#5 (by decide)).trans hs1_x1
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := (hs2_reg 2#5 (by decide)).trans hs1_x2
  -- 2: stp x0, x1, [sp, #16]
  have hs2_spA : s2.spAligned = true := by
    unfold State.spAligned; rw [hs2_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 64 hSpMod (by decide) hSpRoom)
  have hs2_cw16 : s2.mem.canWrite (s2.sp + 16#64) 8 = true := by
    rw [hs2_sp', hs2_mem', canWrite_of_perm_eq (fun p => (hs1_perm p).1)]
    exact canWrite8_of_stack (off := 16) hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hs2_cw24 : s2.mem.canWrite (s2.sp + 16#64 + 8#64) 8 = true := by
    rw [hs2_sp', hs2_mem', canWrite_of_perm_eq (fun p => (hs1_perm p).1),
      show s0.sp - 64#64 + 16#64 + 8#64 = s0.sp - BitVec.ofNat 64 64 + BitVec.ofNat 64 24 from by bv_omega]
    exact canWrite8_of_stack (off := 24) hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hf2 : prog.fetchMem s2.mem s2.pc = some ip2 := by
    rw [hs2_pc', hs2_mem']; exact (hfetch 2 (by omega) s1.mem hs1_load0).trans dec0_2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = prog.evalInst ip2 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_run, hs3_pc, hs3_sp, hs3_mem, _, hs3_reg⟩ :=
    step_stp_offset_sp hs3 hs2_spA hs2_cw16 hs2_cw24
  have hs3_run' : s3.status = .Running := hs3_run.trans hs2_run'
  have hs3_pc' : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc, hs2_pc', bv_pc_step]
  have hs3_sp' : s3.sp = s0.sp - 64#64 := hs3_sp.trans hs2_sp'
  have hs3_mem' : s3.mem = (s1.mem.write64 (s0.sp - 48#64) (addr a.validator)).write64 (s0.sp - 40#64) (addr a.balance) := by
    rw [hs2_sp', hs2_mem', hs2_x0, hs2_x1, bv_sub_add_eq s0.sp 64 16 48 rfl,
      bv_sub_add_eq s0.sp 48 8 40 rfl] at hs3_mem
    exact hs3_mem
  have hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false) := by
    intro p; rw [hs3_mem']
    exact ⟨((perm_write64 _ _ p _).trans (perm_write64 _ _ p _)).trans (hs1_perm p).1,
      fun hp => isLazyFree_write64_false _ _ p _ (isLazyFree_write64_false _ _ p _ ((hs1_perm p).2 hp))⟩
  have hs3_unch_s1 : ∀ p, ¬Within (s0.sp.toNat - 48) 16 p → s3.mem.read8 p = s1.mem.read8 p := by
    intro p hns; rw [hs3_mem']
    refine (read8_write64_ne_of_forall _ (s0.sp - 40#64) _ p fun k hk heq => ?_).trans
      (read8_write64_ne_of_forall _ (s0.sp - 48#64) _ p fun k hk heq => ?_)
    · exact bv_not_within_sub_sub s0.sp p 40 8 16 48 k hns (by omega) (by omega) (by omega) hk (by omega) heq
    · exact bv_not_within_sub_sub s0.sp p 48 8 16 48 k hns (by omega) (by omega) (by omega) hk (by omega) heq
  have hs3_unch : ∀ p, ¬Within (s0.sp.toNat - 64) 64 p → s3.mem.read8 p = s0.mem.read8 p := by
    intro p hns
    have hnw : ¬Within (s0.sp.toNat - 48) 16 p := fun hw => hns (by unfold Within at hw ⊢; omega)
    exact (hs3_unch_s1 p hnw).trans (hs1_unch p hns)
  have hs3_load0 : prog.CodeLoaded s3.mem := by
    have hlen : prog.code.length = 100 := by dsimp only [prog]; rw [hProg]; exact caller_words0_length e.base c1Base
    exact codeLoaded_of_mem_eq hLoad0 (fun j hj => by rw [hProgBase]; exact hs3_unch _ (hDisjStack0 j (by omega)))
      (fun p => (hs3_perm p).1) (fun p hp => (hs3_perm p).2 hp)
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.out := (hs3_reg 2#5).trans hs2_x2
  -- 3: str x2, [sp, #32]
  have hs3_spA : s3.spAligned = true := by
    unfold State.spAligned; rw [hs3_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 64 hSpMod (by decide) hSpRoom)
  have hs3_cw32 : s3.mem.canWrite (s3.sp + 32#64) 8 = true := by
    rw [hs3_sp', canWrite_of_perm_eq (fun p => (hs3_perm p).1)]
    exact canWrite8_of_stack (off := 32) hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hf3 : prog.fetchMem s3.mem s3.pc = some ip3 := by
    rw [hs3_pc']; exact (hfetch 3 (by omega) s3.mem hs3_load0).trans dec0_3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = prog.evalInst ip3 s3 := ⟨_, rfl⟩
  obtain ⟨hs4_run, hs4_pc, hs4_sp, hs4_mem, _, hs4_reg⟩ := step_str_offset_sp hs4 hs3_spA hs3_cw32
  have hs4_run' : s4.status = .Running := hs4_run.trans hs3_run'
  have hs4_pc' : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc, hs3_pc', bv_pc_step]
  have hs4_sp' : s4.sp = s0.sp - 64#64 := hs4_sp.trans hs3_sp'
  have hs4_mem' : s4.mem = s3.mem.write64 (s0.sp - 32#64) (addr a.out) := by
    rw [hs3_sp', hs3_x2, bv_sub_add_eq s0.sp 64 32 32 rfl] at hs4_mem; exact hs4_mem
  have hs4_perm : ∀ p, s4.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s4.mem.isLazyFree p = false) := by
    intro p; rw [hs4_mem']
    exact ⟨(perm_write64 _ _ p _).trans (hs3_perm p).1,
      fun hp => isLazyFree_write64_false _ _ p _ ((hs3_perm p).2 hp)⟩
  have hs4_unch_s3 : ∀ p, ¬Within (s0.sp.toNat - 32) 8 p → s4.mem.read8 p = s3.mem.read8 p := by
    intro p hns; rw [hs4_mem']
    exact read8_write64_ne_of_forall _ (s0.sp - 32#64) _ p fun k hk heq =>
      bv_not_within_sub_sub s0.sp p 32 8 8 32 k hns (by omega) (by omega) (by omega) hk (by omega) heq
  have hs4_unch : ∀ p, ¬Within (s0.sp.toNat - 64) 64 p → s4.mem.read8 p = s0.mem.read8 p := by
    intro p hns
    have hnw : ¬Within (s0.sp.toNat - 32) 8 p := fun hw => hns (by unfold Within at hw ⊢; omega)
    exact (hs4_unch_s3 p hnw).trans (hs3_unch p hns)
  have hs4_load0 : prog.CodeLoaded s4.mem := by
    have hlen : prog.code.length = 100 := by dsimp only [prog]; rw [hProg]; exact caller_words0_length e.base c1Base
    exact codeLoaded_of_mem_eq hLoad0 (fun j hj => by rw [hProgBase]; exact hs4_unch _ (hDisjStack0 j (by omega)))
      (fun p => (hs4_perm p).1) (fun p hp => (hs4_perm p).2 hp)
  -- 4..6: movz/movk/movk x9, 32000000000
  have hf4 : prog.fetchMem s4.mem s4.pc = some i0_4 := by
    rw [hs4_pc']; exact (hfetch 4 (by omega) s4.mem hs4_load0).trans dec0_4
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = prog.evalInst i0_4 s4 := ⟨_, rfl⟩
  obtain ⟨hs5_run, hs5_pc, hs5_sp, hs5_mem, _, hs5_x9', hs5_reg⟩ := step_moveWide_gpr hs5
  have hs5_run' : s5.status = .Running := hs5_run.trans hs4_run'
  have hs5_pc' : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc, hs4_pc', bv_pc_step]
  have hs5_sp' : s5.sp = s0.sp - 64#64 := hs5_sp.trans hs4_sp'
  have hs5_mem' : s5.mem = s4.mem := hs5_mem
  have hf5 : prog.fetchMem s5.mem s5.pc = some i0_5 := by
    rw [hs5_pc', hs5_mem']; exact (hfetch 5 (by omega) s4.mem hs4_load0).trans dec0_5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = prog.evalInst i0_5 s5 := ⟨_, rfl⟩
  obtain ⟨hs6_run, hs6_pc, hs6_sp, hs6_mem, _, hs6_x9', hs6_reg⟩ := step_moveWide_gpr hs6
  have hs6_run' : s6.status = .Running := hs6_run.trans hs5_run'
  have hs6_pc' : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by rw [hs6_pc, hs5_pc', bv_pc_step]
  have hs6_sp' : s6.sp = s0.sp - 64#64 := hs6_sp.trans hs5_sp'
  have hs6_mem' : s6.mem = s4.mem := hs6_mem.trans hs5_mem'
  have hf6 : prog.fetchMem s6.mem s6.pc = some i0_6 := by
    rw [hs6_pc', hs6_mem']; exact (hfetch 6 (by omega) s4.mem hs4_load0).trans dec0_6
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = prog.evalInst i0_6 s6 := ⟨_, rfl⟩
  obtain ⟨hs7_run, hs7_pc, hs7_sp, hs7_mem, _, hs7_x9', hs7_reg⟩ := step_moveWide_gpr hs7
  have hs7_run' : s7.status = .Running := hs7_run.trans hs6_run'
  have hs7_pc' : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc, hs6_pc', bv_pc_step]
  have hs7_sp' : s7.sp = s0.sp - 64#64 := hs7_sp.trans hs6_sp'
  have hs7_mem' : s7.mem = s4.mem := hs7_mem.trans hs6_mem'
  have hs5_x9 : s5.readReg64 (.gpr 9#5) = 0x4000#64 := by
    have h := hs5_x9' (by decide); dsimp only at h; rw [h]; decide
  have hs6_x9 : s6.readReg64 (.gpr 9#5) = 0x73594000#64 := by
    have h := hs6_x9' (by decide); dsimp only at h; rw [h, hs5_x9]; decide
  have hs7_x9 : s7.readReg64 (.gpr 9#5) = 32000000000#64 := by
    have h := hs7_x9' (by decide); dsimp only at h; rw [h, hs6_x9]; decide
  -- 7: str x9, [sp, #40]
  have hs7_spA : s7.spAligned = true := by
    unfold State.spAligned; rw [hs7_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 64 hSpMod (by decide) hSpRoom)
  have hs7_cw40 : s7.mem.canWrite (s7.sp + 40#64) 8 = true := by
    rw [hs7_sp', hs7_mem', canWrite_of_perm_eq (fun p => (hs4_perm p).1)]
    exact canWrite8_of_stack (off := 40) hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  have hf7 : prog.fetchMem s7.mem s7.pc = some i0_7 := by
    rw [hs7_pc', hs7_mem']; exact (hfetch 7 (by omega) s4.mem hs4_load0).trans dec0_7
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = prog.evalInst i0_7 s7 := ⟨_, rfl⟩
  obtain ⟨hs8_run, hs8_pc, hs8_sp, hs8_mem, _, hs8_reg⟩ := step_str_offset_sp hs8 hs7_spA hs7_cw40
  have hs8_run' : s8.status = .Running := hs8_run.trans hs7_run'
  have hs8_pc' : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by rw [hs8_pc, hs7_pc', bv_pc_step]
  have hs8_sp' : s8.sp = s0.sp - 64#64 := hs8_sp.trans hs7_sp'
  have hs8_mem' : s8.mem = s4.mem.write64 (s0.sp - 24#64) 32000000000#64 := by
    rw [hs7_sp', hs7_mem', hs7_x9, bv_sub_add_eq s0.sp 64 40 24 rfl] at hs8_mem; exact hs8_mem
  have hs8_perm : ∀ p, s8.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s8.mem.isLazyFree p = false) := by
    intro p; rw [hs8_mem']
    exact ⟨(perm_write64 _ _ p _).trans (hs4_perm p).1,
      fun hp => isLazyFree_write64_false _ _ p _ ((hs4_perm p).2 hp)⟩
  have hs8_unch_s4 : ∀ p, ¬Within (s0.sp.toNat - 24) 8 p → s8.mem.read8 p = s4.mem.read8 p := by
    intro p hns; rw [hs8_mem']
    exact read8_write64_ne_of_forall _ (s0.sp - 24#64) _ p fun k hk heq =>
      bv_not_within_sub_sub s0.sp p 24 8 8 24 k hns (by omega) (by omega) (by omega) hk (by omega) heq
  have hs8_unch : ∀ p, ¬Within (s0.sp.toNat - 64) 64 p → s8.mem.read8 p = s0.mem.read8 p := by
    intro p hns
    have hnw : ¬Within (s0.sp.toNat - 24) 8 p := fun hw => hns (by unfold Within at hw ⊢; omega)
    exact (hs8_unch_s4 p hnw).trans (hs4_unch p hns)
  have hs8_load0 : prog.CodeLoaded s8.mem := by
    have hlen : prog.code.length = 100 := by dsimp only [prog]; rw [hProg]; exact caller_words0_length e.base c1Base
    exact codeLoaded_of_mem_eq hLoad0 (fun j hj => by rw [hProgBase]; exact hs8_unch _ (hDisjStack0 j (by omega)))
      (fun p => (hs8_perm p).1) (fun p hp => (hs8_perm p).2 hp)
  -- 8: ldr x0, [sp, #16]
  have hs8_spA : s8.spAligned = true := by
    unfold State.spAligned; rw [hs8_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 64 hSpMod (by decide) hSpRoom)
  have hs8_cr16 : s8.mem.canRead (s8.sp + 16#64) 8 = true := by
    rw [hs8_sp', bv_sub_add_eq s0.sp 64 16 48 rfl]
    refine canRead_of_perm_mono (fun p => (hs8_perm p).1) (fun p hp => (hs8_perm p).2 hp) _ 8 ?_
    rw [← bv_sub_add_eq s0.sp 64 16 48 rfl]
    exact canRead8_of_stack (off := 16) hSpRoom (by omega) fun j hj => (hStackPerm j hj).1
  have hf8 : prog.fetchMem s8.mem s8.pc = some i0_8 := by
    rw [hs8_pc']; exact (hfetch 8 (by omega) s8.mem hs8_load0).trans dec0_8
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = prog.evalInst i0_8 s8 := ⟨_, rfl⟩
  obtain ⟨hs9_run, hs9_pc, hs9_sp, hs9_mem, _, hs9_x0', hs9_reg⟩ := step_ldr_offset_sp hs9 hs8_spA hs8_cr16
  have hs9_run' : s9.status = .Running := hs9_run.trans hs8_run'
  have hs9_pc' : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by rw [hs9_pc, hs8_pc', bv_pc_step]
  have hs9_sp' : s9.sp = s0.sp - 64#64 := hs9_sp.trans hs8_sp'
  have hs9_mem' : s9.mem = s8.mem := hs9_mem
  have hs9_x0 : s9.readReg64 (.gpr 0#5) = addr a.validator := by
    rw [hs9_x0' (by decide), hs8_sp', bv_sub_add_eq s0.sp 64 16 48 rfl]
    have h48_8 : s8.mem.read64 (s0.sp - 48#64) = s4.mem.read64 (s0.sp - 48#64) :=
      read64_slot_preserved hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hs8_unch_s4
    have h48_4 : s4.mem.read64 (s0.sp - 48#64) = s3.mem.read64 (s0.sp - 48#64) :=
      read64_slot_preserved hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hs4_unch_s3
    rw [h48_8, h48_4, hs3_mem']
    have h8 : ((s1.mem.write64 (s0.sp - 48#64) (addr a.validator)).write64 (s0.sp - 40#64) (addr a.balance)).read64 (s0.sp - 48#64) =
        (s1.mem.write64 (s0.sp - 48#64) (addr a.validator)).read64 (s0.sp - 48#64) :=
      read64_eq_of_read8_eq fun j hj => read8_write64_ne_of_forall _ _ _ _ fun k hk =>
        bv_disj_sub_slots s0.sp 48 40 (by omega) (by decide) (by decide) j k hj hk
    rw [h8, read64_write64]
  -- 9: add x1, sp, #48
  have hf9 : prog.fetchMem s9.mem s9.pc = some i0_9 := by
    rw [hs9_pc', hs9_mem']; exact (hfetch 9 (by omega) s8.mem hs8_load0).trans dec0_9
  obtain ⟨s10, hs10⟩ : ∃ s10, s10 = prog.evalInst i0_9 s9 := ⟨_, rfl⟩
  obtain ⟨hs10_run, hs10_pc, hs10_sp, hs10_mem, _, hs10_x1', hs10_reg⟩ := step_add_sp_gpr hs10
  have hs10_run' : s10.status = .Running := hs10_run.trans hs9_run'
  have hs10_pc' : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by rw [hs10_pc, hs9_pc', bv_pc_step]
  have hs10_sp' : s10.sp = s0.sp - 64#64 := hs10_sp.trans hs9_sp'
  have hs10_mem' : s10.mem = s8.mem := hs10_mem.trans hs9_mem'
  have hs10_x0 : s10.readReg64 (.gpr 0#5) = addr a.validator := (hs10_reg 0#5 (by decide)).trans hs9_x0
  have hs10_x1 : s10.readReg64 (.gpr 1#5) = s0.sp - 16#64 := by
    rw [hs10_x1' (by decide), hs9_sp', show BitVec.zeroExtend 64 (48#12) = 48#64 from rfl]
    exact bv_sub_add_eq s0.sp 64 48 16 rfl
  -- 10: bl c1Base
  let i0_10 : Arm64.Instr := .bl ((callImm (e.base + 40#64) c1Base).signExtend 64 <<< 2)
  have hf10 : prog.fetchMem s10.mem s10.pc = some i0_10 := by
    rw [hs10_pc', hs10_mem']
    exact (hfetch 10 (by omega) s8.mem hs8_load0).trans (decode_blWord _)
  obtain ⟨s11, hs11⟩ : ∃ s11, s11 = prog.evalInst i0_10 s10 := ⟨_, rfl⟩
  obtain ⟨hs11_run, hs11_pc, hs11_sp, hs11_mem, _, hs11_x30, hs11_reg⟩ := step_bl hs11
  have hs11_run' : s11.status = .Running := hs11_run.trans hs10_run'
  have hs11_pc' : s11.pc = c1Base := by
    rw [hs11_pc, hs10_pc', show e.base + BitVec.ofNat 64 (4 * 10) = e.base + 40#64 from rfl]
    exact call_target_of_reach _ _ hReach1
  have hs11_sp' : s11.sp = s0.sp - 64#64 := hs11_sp.trans hs10_sp'
  have hs11_mem' : s11.mem = s8.mem := hs11_mem.trans hs10_mem'
  have hs11_x0 : s11.readReg64 (.gpr 0#5) = addr a.validator := (hs11_reg 0#5 (by decide)).trans hs10_x0
  have hs11_x1 : s11.readReg64 (.gpr 1#5) = s0.sp - 16#64 := (hs11_reg 1#5 (by decide)).trans hs10_x1
  have hs11_x30' : s11.readReg64 (.gpr 30#5) = e.base + BitVec.ofNat 64 44 := by
    rw [hs11_x30, hs10_pc']; exact bv_pc_add_nat e.base (4 * 10) 4 44 (by decide)
  -- Call c1.equal at s11
  let tmpCred : Nat := (s0.sp - 16#64).toNat
  have htmpCred_addr : addr tmpCred = s0.sp - 16#64 := by
    dsimp only [tmpCred]; rw [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have htmpCred_fit : Fits tmpCred 8 := by
    unfold Fits tmpCred
    have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
    have h1 : (2 ^ 64 - 16 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 16 := by omega
    rw [h1]; omega
  have htmpCred_align : tmpCred % 8 = 0 := by
    dsimp only [tmpCred]
    have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
    have h1 : (2 ^ 64 - 16 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 16 := by omega
    rw [h1]; omega
  have htmpCred_in64 : ∀ p, Within tmpCred 8 p → Within (s0.sp.toNat - 64) 64 p := by
    intro p hw; unfold Within at hw ⊢
    dsimp only [tmpCred] at hw
    have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)] at hw
    have h1 : (2 ^ 64 - 16 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 16 := by omega
    rw [h1] at hw; omega
  let c1Args : HasEth1WithdrawalCredential.Args := ⟨a.validator, tmpCred⟩
  have hc1Ent : HasEth1WithdrawalCredential.spec.entry s11.mem.read8 c1Args := by
    refine ⟨hEnt.2.1, hValFit, htmpCred_align, htmpCred_fit, ?_⟩
    exact apart_of_disjoint (by decide) (by decide) htmpCred_fit hValFit fun p hw hp =>
      (hadm.stackApart p (hInStack64 p (htmpCred_in64 p hw))).2.1 (Or.inl hp)
  let eC1 : Contract.Env :=
    { state := s11
      prog := Arm64.Program.ofWords c1Base c1Words.toList
      base := c1Base
      textBytes := 24
      calleeName := fun _ => ""
      mkEvent := Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent
      stackBytes := 0
      entryOffset := 0 }
  have hc1Load : eC1.prog.CodeLoaded s11.mem := by
    have hlen1 : eC1.prog.code.length = 24 := ofWords_code_length c1Base c1Words.toList
    rw [hs11_mem']
    exact codeLoaded_of_mem_eq hC1Load (fun j hj => hs8_unch _ (hDisjStackC1 j (by omega)))
      (fun p => (hs8_perm p).1) (fun p hp => (hs8_perm p).2 hp)
  have hc1Adm : Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.machine.admissible
      eC1 s11.mem.read8 c1Args := by
    refine ⟨⟨⟨none, .mainnet, some .capella, 0⟩, by decide, rfl, rfl, rfl, rfl⟩, ?_⟩
    have hcl := hC1Load; rw [Arm64.Program.CodeLoaded] at hcl
    have hlen1 : (Arm64.Program.ofWords c1Base c1Words.toList).code.length = 24 :=
      ofWords_code_length c1Base c1Words.toList
    refine
      { loaded := hc1Load
        placed := by dsimp only [eC1]; rw [← hlen1]; exact hcl.2.1
        running := hs11_run'
        pc := by simpa [eC1] using hs11_pc'
        memory := fun _ => rfl
        argCount := by simp [HasEth1WithdrawalCredential.argsList]
        argRegs := by
          intro i hi
          match i with
          | 0 => simpa [eC1, c1Args, HasEth1WithdrawalCredential.argsList, argReg] using hs11_x0
          | 1 => change s11.readReg64 (argReg 1) = addr tmpCred; rw [htmpCred_addr]; exact hs11_x1
          | n + 2 => exfalso; exact Nat.not_lt_of_ge (Nat.le_add_left 2 n) (by simpa [HasEth1WithdrawalCredential.argsList] using hi)
        argFit := by
          intro x hx
          simp only [c1Args, HasEth1WithdrawalCredential.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · unfold Fits at hValFit; omega
          · unfold Fits at htmpCred_fit; omega
        spAligned := by
          change s11.sp.toNat % 16 = 0; rw [hs11_sp']
          exact bv_sp_mod16 s0.sp 64 hSpMod (by decide) hSpRoom
        stackBytes := rfl
        stackRoom := Nat.zero_le _
        stackApart := fun p hp => by
          unfold stack at hp; dsimp only [eC1] at hp; rw [Nat.sub_zero] at hp
          exact absurd hp.2 (Nat.not_lt_of_ge hp.1)
        dataApart := fun p hp hc => by
          change Within tmpCred 8 p at hp
          exact hC1Apart p (by simpa [image, eC1,
            show Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size = 24 from rfl] using hc)
            (hInStack64 p (htmpCred_in64 p hp))
        stackPerm := fun p hp => by
          unfold stack at hp; dsimp only [eC1] at hp; rw [Nat.sub_zero] at hp
          exact absurd hp.2 (Nat.not_lt_of_ge hp.1)
        readPerm := fun p hp => by
          change Within a.validator 128 p at hp
          rw [hs11_mem']
          exact canRead_of_perm_mono (fun q => (hs8_perm q).1) (fun q hq => (hs8_perm q).2 hq) p 1
            (hadm.readPerm p (Or.inl hp))
        writePerm := fun p hp => by
          change Within tmpCred 8 p at hp
          have hsp := hadm.stackPerm p (hInStack64 p (htmpCred_in64 p hp))
          rw [hs11_mem']
          refine ⟨canRead_of_perm_mono (fun q => (hs8_perm q).1) (fun q hq => (hs8_perm q).2 hq) p 1 hsp.1, ?_⟩
          rw [canWrite_of_perm_eq (fun q => (hs8_perm q).1)]; exact hsp.2 }
  obtain ⟨⟨fc1, runC1, evsC1, hwC1, rfl⟩, hForallC1⟩ :=
    Lantern.ARM64.lantern_has_eth1_withdrawal_credential.equal eC1 s11.mem.read8 c1Args hc1Ent hc1Adm
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 fc1 (project eC1 fc1 evsC1) ⟨evsC1, hwC1, rfl⟩
  have hDisjTmpC1 : ∀ j < 24, ¬Within (s0.sp - 16#64).toNat 8 (c1Base + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hcl := hC1Load; rw [Arm64.Program.CodeLoaded] at hcl
    have hlen1 : (Arm64.Program.ofWords c1Base c1Words.toList).code.length = 24 := ofWords_code_length _ _
    have hfit : c1Base.toNat + 24 ≤ 2 ^ 64 := by have := hcl.2.1; rwa [hlen1] at this
    exact hC1Apart _ (bv_within_base_add hfit hj)
      (hInStack64 _ (htmpCred_in64 _ (by simpa [tmpCred] using hw)))
  have hcr48_11 : s11.mem.canRead (addr a.validator + 48#64) 1 = true := by
    rw [hs11_mem']
    refine canRead_of_perm_mono (fun q => (hs8_perm q).1) (fun q hq => (hs8_perm q).2 hq) _ 1 (hadm.readPerm _ ?_)
    left; change Within a.validator 128 (addr a.validator + 48#64)
    unfold Within; unfold Fits at hValFit
    rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hcwTmp : s11.mem.canWrite (s0.sp - 16#64) 8 = true := by
    rw [hs11_mem', canWrite_of_perm_eq (fun q => (hs8_perm q).1), ← bv_sub_add_eq s0.sp 64 48 16 rfl]
    exact canWrite8_of_stack (off := 48) hSpRoom (by omega) fun j hj => (hStackPerm j hj).2
  obtain ⟨hDwC1, hfc1_perm, hfc1_low, hfc1_len, hfc1_tgt, hfc1_kb⟩ :=
    c1_trace_info hs11_pc' hc1Load hs11_x0 hs11_x1 htmpCred_fit hcr48_11 hcwTmp hDisjTmpC1 hwC1
  have hfc1_run : fc1.status = .Running := hDwC1.alive
  have hfc1_pc : fc1.pc = e.base + BitVec.ofNat 64 44 := by
    have hp := hRetC1.1; change fc1.pc = s11.readReg64 (argReg 30) at hp; exact hp.trans hs11_x30'
  have hfc1_sp : fc1.sp = s0.sp - 64#64 := hRetC1.2.1.trans hs11_sp'
  have hfc1_perm0 : ∀ p, fc1.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → fc1.mem.isLazyFree p = false) := by
    intro p; have h1 := hfc1_perm p; rw [hs11_mem'] at h1
    exact ⟨h1.1.trans (hs8_perm p).1, fun hp => h1.2 ((hs8_perm p).2 hp)⟩
  have hfc1_unch_s8 : ∀ p, ¬Within (s0.sp - 16#64).toNat 8 p → fc1.mem.read8 p = s8.mem.read8 p := by
    intro p hnw; rw [← hs11_mem']
    exact hGC1.unchanged p (fun hw => hnw (by change Within tmpCred 8 p at hw; simpa [tmpCred] using hw)) (fun h => h) (fun hst => by
      change stack eC1 p at hst; unfold stack at hst; dsimp only [eC1] at hst; omega)
  have hfc1_unch : ∀ p, ¬Within (s0.sp.toNat - 64) 64 p → fc1.mem.read8 p = s0.mem.read8 p := by
    intro p hns
    exact (hfc1_unch_s8 p fun hw => hns (htmpCred_in64 p (by simpa [tmpCred] using hw))).trans (hs8_unch p hns)
  have hfc1_load0 : prog.CodeLoaded fc1.mem := by
    have hlen : prog.code.length = 100 := by dsimp only [prog]; rw [hProg]; exact caller_words0_length e.base c1Base
    exact codeLoaded_of_mem_eq hLoad0 (fun j hj => by rw [hProgBase]; exact hfc1_unch _ (hDisjStack0 j (by omega)))
      (fun p => (hfc1_perm0 p).1) (fun p hp => (hfc1_perm0 p).2 hp)
  have hfc1_stackPerm : ∀ j < 64,
      fc1.mem.canRead (s0.sp - 64#64 + BitVec.ofNat 64 j) 1 = true ∧
      fc1.mem.canWrite (s0.sp - 64#64 + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    refine ⟨canRead_of_perm_mono (fun p => (hfc1_perm0 p).1) (fun p hp => (hfc1_perm0 p).2 hp) _ 1 (hStackPerm j hj).1, ?_⟩
    rw [canWrite_of_perm_eq (fun p => (hfc1_perm0 p).1)]; exact (hStackPerm j hj).2
  have hs11_read_m : ∀ p, ¬stack e p → s11.mem.read8 p = m p := by
    intro p hp; rw [hs11_mem']
    exact (hs8_unch p fun hw => hp (hInStack64 p hw)).trans (hadm.memory p)
  have hEth_eq : HasEth1WithdrawalCredential.hasEth1Bool s11.mem.read8 ⟨a.validator, tmpCred⟩ =
      HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ := by
    simp only [HasEth1WithdrawalCredential.hasEth1Bool_eq]
    rw [hs11_read_m (addr (a.validator + 48)) fun hst => (hadm.stackApart _ hst).2.1 (Or.inl (by
      change Within a.validator 128 _; unfold Within; unfold Fits at hValFit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
  have hfc1_m48 : fc1.mem.read64 (s0.sp - 16#64) =
      if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true then 1#64 else 0#64 := by
    have hu := hGC1.result.2
    change HoldsU64 fc1.mem.read8 tmpCred
      (if HasEth1WithdrawalCredential.hasEth1Bool s11.mem.read8 ⟨a.validator, tmpCred⟩ then 1 else 0) at hu
    rw [hEth_eq] at hu
    have h64 := read64_of_holdsU64 fc1.mem tmpCred _ htmpCred_fit
      (by cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> decide) hu
    rw [htmpCred_addr] at h64; rw [h64]
    cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> rfl
  have hfc1_m0 : fc1.mem.read64 (s0.sp - 64#64) = s0.readReg64 (.gpr 29#5) := by
    rw [read64_slot_preserved_nat hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hfc1_unch_s8,
      read64_slot_preserved hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hs8_unch_s4,
      read64_slot_preserved hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hs4_unch_s3,
      read64_slot_preserved16 hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hs3_unch_s1,
      hs1_mem']
    have h8 : ((s0.mem.write64 (s0.sp - 64#64) (s0.readReg64 (.gpr 29#5))).write64 (s0.sp - 56#64)
        (s0.readReg64 (.gpr 30#5))).read64 (s0.sp - 64#64) =
        (s0.mem.write64 (s0.sp - 64#64) (s0.readReg64 (.gpr 29#5))).read64 (s0.sp - 64#64) :=
      read64_eq_of_read8_eq fun j hj => read8_write64_ne_of_forall _ _ _ _ fun k hk =>
        bv_disj_sub_slots s0.sp 64 56 hSpRoom (by decide) (by decide) j k hj hk
    rw [h8, read64_write64]
  have hfc1_m8 : fc1.mem.read64 (s0.sp - 56#64) = s0.readReg64 (.gpr 30#5) := by
    rw [read64_slot_preserved_nat hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hfc1_unch_s8,
      read64_slot_preserved hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hs8_unch_s4,
      read64_slot_preserved hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hs4_unch_s3,
      read64_slot_preserved16 hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hs3_unch_s1,
      hs1_mem', read64_write64]
  have hfc1_m16 : fc1.mem.read64 (s0.sp - 48#64) = addr a.validator := by
    rw [read64_slot_preserved_nat hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hfc1_unch_s8,
      read64_slot_preserved hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hs8_unch_s4,
      read64_slot_preserved hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hs4_unch_s3,
      hs3_mem']
    have h8 : ((s1.mem.write64 (s0.sp - 48#64) (addr a.validator)).write64 (s0.sp - 40#64) (addr a.balance)).read64 (s0.sp - 48#64) =
        (s1.mem.write64 (s0.sp - 48#64) (addr a.validator)).read64 (s0.sp - 48#64) :=
      read64_eq_of_read8_eq fun j hj => read8_write64_ne_of_forall _ _ _ _ fun k hk =>
        bv_disj_sub_slots s0.sp 48 40 (by omega) (by decide) (by decide) j k hj hk
    rw [h8, read64_write64]
  have hfc1_m24 : fc1.mem.read64 (s0.sp - 40#64) = addr a.balance := by
    rw [read64_slot_preserved_nat hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hfc1_unch_s8,
      read64_slot_preserved hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hs8_unch_s4,
      read64_slot_preserved hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hs4_unch_s3,
      hs3_mem', read64_write64]
  have hfc1_m32 : fc1.mem.read64 (s0.sp - 32#64) = addr a.out := by
    rw [read64_slot_preserved_nat hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hfc1_unch_s8,
      read64_slot_preserved hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hs8_unch_s4,
      hs4_mem', read64_write64]
  have hfc1_m40 : fc1.mem.read64 (s0.sp - 24#64) = 32000000000#64 := by
    rw [read64_slot_preserved_nat hSpRoom (by omega) (by omega) (by omega) (by omega) (by omega) hfc1_unch_s8,
      hs8_mem', read64_write64]
  have hfc1_crEff : fc1.mem.canRead (addr a.validator + 80#64) 8 = true := by
    refine canRead_of_perm_mono (fun p => (hfc1_perm0 p).1) (fun p hp => (hfc1_perm0 p).2 hp) _ 8 ?_
    exact canRead8_of_canRead1 s0.mem (addr a.validator + 80#64) fun j hj => by
      have hw : Within a.validator 128 (addr a.validator + 80#64 + BitVec.ofNat 64 j) := by
        rw [show addr a.validator + 80#64 = addr (a.validator + 80) from by
          apply BitVec.eq_of_toNat_eq; unfold Fits at hValFit
          simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator < 2^64),
            Nat.mod_eq_of_lt (by omega : a.validator + 80 < 2^64)]]
        exact Mem.addr_within_sub hValFit (by omega) hj
      exact hadm.readPerm _ (Or.inl hw)
  have hfc1_crBal : fc1.mem.canRead (addr a.balance) 8 = true := by
    refine canRead_of_perm_mono (fun p => (hfc1_perm0 p).1) (fun p hp => (hfc1_perm0 p).2 hp) _ 8 ?_
    exact canRead8_of_canRead1 s0.mem (addr a.balance) fun j hj => by
      have hw : Within a.balance 8 (addr a.balance + BitVec.ofNat 64 j) := by
        rw [show addr a.balance = addr (a.balance + 0) from rfl]
        exact Mem.addr_within_sub hBalFit (by omega) hj
      exact hadm.readPerm _ (Or.inr hw)
  have hfc1_cwOut : fc1.mem.canWrite (addr a.out) 8 = true := by
    rw [canWrite_of_perm_eq (fun p => (hfc1_perm0 p).1)]
    exact canWrite8_of_canWrite1 s0.mem (addr a.out) fun j hj => by
      have hw : Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
        rw [show addr a.out = addr (a.out + 0) from rfl]
        change Within a.out 8 _; simpa using Mem.addr_within_sub (off := 0) hOutFit (by omega) hj
      exact (hadm.writePerm _ hw).2
  let tailArr : Array Arm64.Instr := #[it0, it1, it2, it3, it4, it5, it6, it7, it8, it9, it10, it11, it12, it13]
  have hfetchTail (idx : Nat) (hi : idx < 14) (mem : Arm64.Memory) (hl : prog.CodeLoaded mem) :
      prog.fetchMem mem (e.base + BitVec.ofNat 64 (44 + 4 * idx)) = some (tailArr[idx]'hi) := by
    have hidx : 11 + idx < 25 := by omega
    have h := hfetch (11 + idx) hidx mem hl
    rw [show 4 * (11 + idx) = 44 + 4 * idx by omega] at h
    rw [h]
    rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | idx
    · exact dec0_11
    · exact dec0_12
    · exact dec0_13
    · exact dec0_14
    · exact dec0_15
    · exact dec0_16
    · exact dec0_17
    · exact dec0_18
    · exact dec0_19
    · exact dec0_20
    · exact dec0_21
    · exact dec0_22
    · exact dec0_23
    · exact dec0_24
    · omega
  obtain ⟨f, evsT, hDwT, hf_run, hf_pc, hf_sp, hf_x0, hf_x29, hf_presT, hf_mem, hf_unchT,
      hf_lowT, hf_lenT, hf_tgtT, hf_kbT⟩ :=
    eval_tail (tailOff := 44) tailArr rfl hfetchTail hfc1_run hfc1_pc hfc1_sp hfc1_load0 hProgBase
      (by change e.prog.code.length = 44 + 56; rw [hProg]; exact caller_words0_length e.base c1Base)
      hSpMod hSpRoom hfc1_stackPerm hfc1_m0 hfc1_m8 hfc1_m16 hfc1_m24 hfc1_m32
      hfc1_m40 hfc1_m48 (by cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> simp)
      hfc1_crEff hfc1_crBal hfc1_cwOut hOutFit' hDisjOutStackAddr hDisjOutCode0
  let evsPost := evsC1 ++ evsT
  have hDwPost : DWalk prog mkEvent 1 s11 f evsPost := by
    dsimp only [prog]; rw [hProg]
    dsimp only [prog] at hDwT; rw [hProg] at hDwT
    exact dwalk_compose_call (k := 1) (Nat.le_refl 1) hDwC1 hDwT
  let evs : List Event :=
    [mkEvent ip0 s0, mkEvent ip1 s1, mkEvent ip2 s2, mkEvent ip3 s3, mkEvent i0_4 s4,
     mkEvent i0_5 s5, mkEvent i0_6 s6, mkEvent i0_7 s7, mkEvent i0_8 s8, mkEvent i0_9 s9,
     mkEvent i0_10 s10] ++ evsPost
  have dw10 := dwalk_call_step hs10_run' hf10 (by simp [i0_10, isReturn]) (by simp [i0_10, isCall]) hs11 hDwPost
  have dw9  := dwalk_flat hs9_run'  hf9  rfl rfl hs10 dw10
  have dw8  := dwalk_flat hs8_run'  hf8  rfl rfl hs9  dw9
  have dw7  := dwalk_flat hs7_run'  hf7  rfl rfl hs8  dw8
  have dw6  := dwalk_flat hs6_run'  hf6  rfl rfl hs7  dw7
  have dw5  := dwalk_flat hs5_run'  hf5  rfl rfl hs6  dw6
  have dw4  := dwalk_flat hs4_run'  hf4  rfl rfl hs5  dw5
  have dw3  := dwalk_flat hs3_run'  hf3  rfl rfl hs4  dw4
  have dw2  := dwalk_flat hs2_run'  hf2  rfl rfl hs3  dw3
  have dw1  := dwalk_flat hs1_run'  hf1  rfl rfl hs2  dw2
  have hDw  : DWalk e.prog e.mkEvent 0 e.state f evs := by
    dsimp only [prog] at dw1; rw [hMkEv]; exact dwalk_flat hRun hf0 rfl rfl hs1 dw1
  have hRet : Returned e f := by
    refine ⟨hf_pc, hf_sp, fun i hi1 hi2 => ?_, ?_⟩
    · by_cases hi29 : i = 29
      · subst hi29; exact hf_x29
      · have hpT := hf_presT i (by omega) (by omega)
        have h11 : s11.readReg64 (argReg i) = s0.readReg64 (argReg i) := by
          have hne : ∀ k : Nat, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 9 ∨ k = 30 →
              BitVec.ofNat 5 i ≠ BitVec.ofNat 5 k := by
            intro k hk heq; have hn := congrArg BitVec.toNat heq; simp at hn
            rw [Nat.mod_eq_of_lt (by omega)] at hn
            rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
          change s11.readReg64 (.gpr (BitVec.ofNat 5 i)) = s0.readReg64 (.gpr (BitVec.ofNat 5 i))
          rw [hs11_reg _ (hne 30 (by omega)), hs10_reg _ (hne 1 (by omega)),
            hs9_reg _ (hne 0 (by omega)), hs8_reg, hs7_reg _ (hne 9 (by omega)),
            hs6_reg _ (hne 9 (by omega)), hs5_reg _ (hne 9 (by omega)), hs4_reg, hs3_reg,
            hs2_reg _ (by intro heq; have hn := congrArg BitVec.toNat heq; simp at hn; rw [Nat.mod_eq_of_lt (by omega)] at hn; omega), hs1_reg]
        exact hpT.trans ((hRetC1.2.2.1 i hi1 hi2).trans h11)
    · have hpT := hf_presT 18 (by decide) (by decide)
      have h11 : s11.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
        change s11.readReg64 (.gpr 18#5) = s0.readReg64 (.gpr 18#5)
        rw [hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_reg _ (by decide), hs8_reg,
          hs7_reg _ (by decide), hs6_reg _ (by decide), hs5_reg _ (by decide), hs4_reg, hs3_reg,
          hs2_reg _ (by decide), hs1_reg]
      exact hpT.trans (hRetC1.2.2.2.trans h11)
  have hOk : (f.readReg64 (argReg 0)).toNat = Status.OK := by
    change (f.readReg64 (.gpr 0#5)).toNat = 0; rw [hf_x0]; rfl
  have hBoolEq :
      ((if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true then 1#64 else 0#64) == 1#64 &&
        decide ((fc1.mem.read64 (addr a.validator + 80#64)).toNat = (32000000000#64 : BitVec 64).toNat) &&
        decide ((32000000000#64 : BitVec 64).toNat < (fc1.mem.read64 (addr a.balance)).toNat)) =
      isPartiallyWithdrawableBool m a := by
    rw [isPartiallyWithdrawableBool_eq]
    have hm_fc1 : ∀ p, ¬stack e p → fc1.mem.read8 p = m p := fun p hp =>
      (hfc1_unch p fun hw => hp (hInStack64 p hw)).trans (hadm.memory p)
    have hEff : (fc1.mem.read64 (addr a.validator + 80#64)).toNat = u64At m (a.validator + 80) := by
      have ha : addr a.validator + 80#64 = addr (a.validator + 80) :=
        Mem.addr_add_nat a.validator 80 (by unfold Fits at hValFit; omega)
      rw [ha]; exact read64_toNat_eq_u64At_of fc1.mem m (a.validator + 80) fun j hj => hm_fc1 _ fun hst =>
        (hadm.stackApart _ hst).2.1 (Or.inl (addr_within_add_sub hValFit (by decide) hj))
    have hBal : (fc1.mem.read64 (addr a.balance)).toNat = u64At m a.balance :=
      read64_toNat_eq_u64At_of fc1.mem m a.balance fun j hj => hm_fc1 _ fun hst =>
        (hadm.stackApart _ hst).2.1 (Or.inr (addr_within_0_sub hBalFit (by decide) hj))
    have hCred : ((if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true then 1#64 else 0#64) == 1#64) =
        credFlag m a := by
      unfold credFlag; simp only [hPre, ↓reduceIte]
      cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> rfl
    have hMax : maxEffVal m a = (32000000000#64 : BitVec 64).toNat := by
      unfold maxEffVal; simp [hPre]
    rw [hCred, hEff, hBal, ← hMax]
  have hOut : HoldsU64 f.mem.read8 a.out (if isPartiallyWithdrawableBool m a then 1 else 0) := by
    rw [hf_mem, hBoolEq]
    exact holdsU64_write64_bool fc1.mem a.out (isPartiallyWithdrawableBool m a) hOutFit
  have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p := by
    intro p hnw hnst
    have hnw' : ¬Within (addr a.out).toNat 8 p := fun hw => by
      apply hnw; change Within a.out 8 p; unfold Within at hw ⊢
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)] at hw; exact hw
    exact (hf_unchT p hnw').trans ((hfc1_unch p fun hw => hnst (hInStack64 p hw)).trans (hadm.memory p))
  let keep := fun p : BitVec 64 => !decide (stack e p) && !decide (image e p)
  have hKeepDrop : ∀ p, Within (s0.sp.toNat - 64) 64 p → keep p = false := by
    intro p hp; dsimp only [keep]; simp [hInStack64 p hp]
  have hKeepPre : ∀ w, keepBytes keep w
      [mkEvent ip0 s0, mkEvent ip1 s1, mkEvent ip2 s2, mkEvent ip3 s3, mkEvent i0_4 s4,
       mkEvent i0_5 s5, mkEvent i0_6 s6, mkEvent i0_7 s7, mkEvent i0_8 s8, mkEvent i0_9 s9,
       mkEvent i0_10 s10] = [] := by
    intro w
    rw [keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
          simp only [mkEvent, ip0, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_cons, List.not_mem_nil, or_false] at hacc
          rcases hacc with rfl | rfl
          · exact filter_stack_drop (n := 64) (a := 64) hKeepDrop hSpRoom (by omega) (by omega) hsp64_eq rfl
          · exact filter_stack_drop (n := 64) (a := 56) hKeepDrop hSpRoom (by omega) (by omega)
              (by dsimp only [State.readReg64]; rw [hsp64_eq, bv_sub_add_eq s0.sp 64 8 56 rfl]) rfl),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ip1, dataAccesses]),
        keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
          simp only [mkEvent, ip2, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_cons, List.not_mem_nil, or_false] at hacc
          rcases hacc with rfl | rfl
          · exact filter_stack_drop (n := 64) (a := 48) hKeepDrop hSpRoom (by omega) (by omega)
              (by dsimp only [State.readReg64]; rw [hs2_sp', bv_sub_add_eq s0.sp 64 16 48 rfl]) rfl
          · exact filter_stack_drop (n := 64) (a := 40) hKeepDrop hSpRoom (by omega) (by omega)
              (by dsimp only [State.readReg64]; rw [hs2_sp', bv_sub_add_eq s0.sp 64 16 48 rfl, bv_sub_add_eq s0.sp 48 8 40 rfl]) rfl),
        keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
          simp only [mkEvent, ip3, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
          subst hacc; exact filter_stack_drop (n := 64) (a := 32) hKeepDrop hSpRoom (by omega) (by omega)
            (by dsimp only [State.readReg64]; rw [hs3_sp', bv_sub_add_eq s0.sp 64 32 32 rfl]) rfl),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, i0_4, dataAccesses]),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, i0_5, dataAccesses]),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, i0_6, dataAccesses]),
        keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
          simp only [mkEvent, i0_7, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
          subst hacc; exact filter_stack_drop (n := 64) (a := 24) hKeepDrop hSpRoom (by omega) (by omega)
            (by dsimp only [State.readReg64]; rw [hs7_sp', bv_sub_add_eq s0.sp 64 40 24 rfl]) rfl),
        keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
          simp only [mkEvent, i0_8, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
          subst hacc; exact filter_stack_drop (n := 64) (a := 48) hKeepDrop hSpRoom (by omega) (by omega)
            (by dsimp only [State.readReg64]; rw [hs8_sp', bv_sub_add_eq s0.sp 64 16 48 rfl]) rfl),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, i0_9, dataAccesses]),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, i0_10, dataAccesses]),
        keepBytes_nil]
  have hDropTmp : keepBytes keep true evsC1 = [] := by
    rw [(hfc1_kb keep).2, List.filter_eq_nil_iff]
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [hKeepDrop _ (bv_within_sub_add_off s0.sp 16 j 64 hSpRoom (by omega) (by omega) (by omega))]; decide
  have hDataR : dataBytes e false evs =
      ([addr (a.validator + 48)] ++
       (DataAccess.addresses { write := false, address := addr a.validator + 80#64, bytes := 8 }) ++
       (DataAccess.addresses { write := false, address := addr a.balance, bytes := 8 })).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    change keepBytes keep false evs = _
    dsimp only [evs, evsPost]
    rw [keepBytes_append, keepBytes_append, hKeepPre false, (hfc1_kb keep).1, (hf_kbT keep hKeepDrop).1]
    have ha48 : addr a.validator + 48#64 = addr (a.validator + 48) :=
      Mem.addr_add_nat a.validator 48 (by unfold Fits at hValFit; omega)
    rw [ha48]; simp only [keep, List.filter_append, List.nil_append, List.append_assoc]
  have hDataW : dataBytes e true evs =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    change keepBytes keep true evs = _
    dsimp only [evs, evsPost]
    rw [keepBytes_append, keepBytes_append, hKeepPre true, hDropTmp, (hf_kbT keep hKeepDrop).2]
    rfl
  have hReadsMem : ∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p := by
    intro p hp; rw [hDataR] at hp
    simp only [List.mem_filter, List.mem_append, List.mem_singleton, DataAccess.addresses,
      List.mem_map, List.mem_range] at hp
    rcases hp with ⟨(rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, _⟩
    · left; left; change Within a.validator 128 _; unfold Within; unfold Fits at hValFit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · left; left; rw [Mem.addr_add_nat a.validator 80 (by unfold Fits at hValFit; omega)]
      exact Mem.addr_within_sub hValFit (by omega) hj
    · left; right; simpa using Mem.addr_within_sub (off := 0) hBalFit (by omega) hj
  have hWritesMem : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
    intro p hp; rw [hDataW] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    change Within a.out 8 _; simpa using Mem.addr_within_sub (off := 0) hOutFit (by omega) hj
  have hCallsEq : calls e evs = ["lantern_has_eth1_withdrawal_credential"] := by
    rw [calls_eq_map_targets]
    dsimp only [evs, evsPost]
    rw [List.filterMap_append, List.filterMap_append, hfc1_tgt, hf_tgtT]
    have htPre : ([mkEvent ip0 s0, mkEvent ip1 s1, mkEvent ip2 s2, mkEvent ip3 s3, mkEvent i0_4 s4,
       mkEvent i0_5 s5, mkEvent i0_6 s6, mkEvent i0_7 s7, mkEvent i0_8 s8, mkEvent i0_9 s9,
       mkEvent i0_10 s10]).filterMap Event.target = [c1Base] := by
      have ht10 : (mkEvent i0_10 s10).target = some c1Base := by
        simp only [mkEvent, i0_10]
        rw [hs10_pc', show e.base + BitVec.ofNat 64 (4 * 10) = e.base + 40#64 from rfl]
        exact congrArg some (call_target_of_reach _ _ hReach1)
      have ht : ∀ (i : Arm64.Instr) (s : Arm64.State), (mkEvent i s).target =
          match i with | .bl off => some (s.pc + off) | .blr rn => some (s.readReg64 rn) | _ => none :=
        fun _ _ => rfl
      dsimp only [List.filterMap]
      simp only [ht, ip0, ip1, ip2, ip3, i0_4, i0_5, i0_6, i0_7, i0_8, i0_9]
      dsimp only [mkEvent] at ht10
      rw [ht10]
    rw [htPre]; simp [hC1Name]
  have hStackUse : stackUse e evs ≤ 128 := by
    apply stackUse_le_of_all
    intro ev hev; dsimp only [evs, evsPost] at hev
    rcases List.mem_append.mp hev with hevPre | hevRest
    · rcases List.mem_cons.mp hevPre with rfl | hevPre; · dsimp only [mkEvent]; rw [BitVec.sub_self]; simp
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs1_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs2_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs3_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs4_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs5_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs6_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs7_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs8_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs9_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs10_sp' (by omega) (by decide)
      cases hevPre
    · rcases List.mem_append.mp hevRest with hev1 | hevT
      · exact bv_sub_low_le s0.sp _ 64 128 ((hfc1_low ev hev1).trans hs11_sp') (by omega) (by decide)
      · exact Nat.le_trans (hf_lowT ev hevT) (by omega)
  have hLenEq : evs.length = stepBound m a := by
    dsimp only [evs, evsPost, stepBound]; simp [hPre, hfc1_len, hf_lenT]
  exact ⟨f, evs, hDw, hRet, hOk, hOut, hUnch, hReadsMem, hWritesMem,
    fun c hc => by rw [hCallsEq] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; decide,
    hStackUse, Nat.le_of_eq hLenEq, hDataR, hDataW, hCallsEq, hLenEq⟩

set_option maxHeartbeats 2000000 in
private theorem eval_branch1 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImg1 : HasImage1 e)
    (hadm : Admissible (argsList a) 128 (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (hPost : 5 ≤ a.fork.number) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Returned e f ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      HoldsU64 f.mem.read8 a.out (if isPartiallyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p) ∧
      (∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p) ∧
      (∀ p ∈ dataBytes e true evs, spec.writable m a p) ∧
      (∀ c ∈ calls e evs, c ∈ spec.callees) ∧
      stackUse e evs ≤ 128 ∧
      evs.length ≤ stepBound m a ∧
      dataBytes e false evs =
        ([addr (a.validator + 48)] ++
         (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then [addr (a.validator + 48)]
          else [addr (a.validator + 48), addr (a.validator + 48)]) ++
         (DataAccess.addresses { write := false, address := addr a.validator + 80#64, bytes := 8 }) ++
         (DataAccess.addresses { write := false, address := addr a.balance, bytes := 8 })).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      calls e evs =
        (["lantern_get_max_effective_balance",
          "lantern_has_compounding_withdrawal_credential",
          "lantern_is_compounding_withdrawal_credential",
          "lantern_has_execution_withdrawal_credential"] ++
         (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
            ["lantern_has_eth1_withdrawal_credential"]
          else
            ["lantern_has_eth1_withdrawal_credential",
             "lantern_has_compounding_withdrawal_credential",
             "lantern_is_compounding_withdrawal_credential"])) ∧
      evs.length = stepBound m a := by
  rcases hImg1 with ⟨hTextBytes, hEntryOff, hMkEv, gmbBase, execBase, c1Base, c2Base, c3Base,
    hProg, hReachG, hReachE, hReachG2, hReachE1, hReachE2, hReachC3,
    hGmbName, hExecName, hC1Name, hC2Name, hC3Name,
    hGmbLoad, hExecLoad, hC1Load, hC2Load, hC3Load,
    hGmbApart, hExecApart, hC1Apart, hC2Apart, hC3Apart⟩
  let s0 := e.state
  have hRun : s0.status = .Running := hadm.running
  have hPc : s0.pc = e.base := by simpa [hEntryOff] using hadm.pc
  have hSpMod : s0.sp.toNat % 16 = 0 := hadm.spAligned
  have hSpRoom : 128 ≤ s0.sp.toNat := hadm.stackRoom
  have hSpRoom64 : 64 ≤ s0.sp.toNat := by omega
  have hInStack : ∀ p, Within (s0.sp.toNat - 128) 128 p → stack e p := by
    intro p hw; unfold stack; rw [hadm.stackBytes]; change s0.sp.toNat - 128 ≤ p.toNat ∧ p.toNat < s0.sp.toNat
    unfold Within at hw; omega
  have hInStack64 : ∀ p, Within (s0.sp.toNat - 64) 64 p → stack e p := by
    intro p hw; unfold stack; rw [hadm.stackBytes]; change s0.sp.toNat - 128 ≤ p.toNat ∧ p.toNat < s0.sp.toNat
    unfold Within at hw; omega
  have hStackPerm : ∀ j < 128,
      s0.mem.canRead (s0.sp - 128#64 + BitVec.ofNat 64 j) 1 = true ∧
      s0.mem.canWrite (s0.sp - 128#64 + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hadm.stackPerm; apply hInStack
    exact bv_within_sub_add_off s0.sp 128 j 128 hSpRoom (by omega) (by omega) (by omega)
  have hStackPerm64 : ∀ j < 64,
      s0.mem.canRead (s0.sp - 64#64 + BitVec.ofNat 64 j) 1 = true ∧
      s0.mem.canWrite (s0.sp - 64#64 + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hadm.stackPerm; apply hInStack64
    exact bv_within_sub_add_off s0.sp 64 j 64 hSpRoom64 (by omega) (by omega) (by omega)
  have hDisjStack1 : ∀ j < 92, ¬Within (s0.sp.toNat - 128) 128 (e.base + BitVec.ofNat 64 j) := by
    intro j hj hw; apply (hadm.stackApart _ (hInStack _ hw)).1
    unfold image; rw [hTextBytes]; change Within e.base.toNat 92 _
    unfold Within; have hpl := hadm.placed; rw [hTextBytes] at hpl; have hb0 : bytes0.size = 100 := rfl; have hb1 : bytes1.size = 92 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hDisjOutStack : ∀ p, Within (s0.sp.toNat - 128) 128 p → ¬Within a.out 8 p := by
    intro p hp; exact (hadm.stackApart p (hInStack p hp)).2.2
  have hValFit : Fits a.validator 128 := hEnt.2.2.1
  have hBalFit : Fits a.balance 8 := hEnt.2.2.2.2.1
  have hOutFit : Fits a.out 8 := hEnt.2.2.2.2.2.2.1
  have hDisjOutStackAddr64 : ∀ p, Within (s0.sp.toNat - 64) 64 p → ¬Within (addr a.out).toNat 8 p := by
    intro p hp hw; apply hDisjOutStack p (by unfold Within at hp ⊢; omega)
    unfold Within at hw ⊢
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)] at hw; exact hw
  have hOutFit' : Fits (addr a.out).toNat 8 := by
    unfold Fits at hOutFit ⊢; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hOutFit
  have hDisjOutCode1 : ∀ i < 92, ¬Within (addr a.out).toNat 8 (e.base + BitVec.ofNat 64 i) := by
    intro i hi hw; apply hadm.dataApart (e.base + BitVec.ofNat 64 i)
    · change Within a.out 8 _; unfold Within at hw ⊢
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)] at hw; exact hw
    · unfold image; rw [hTextBytes]; change Within e.base.toNat 92 _
      unfold Within; have hpl := hadm.placed; rw [hTextBytes] at hpl; have hb0 : bytes0.size = 100 := rfl; have hb1 : bytes1.size = 92 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]; omega
  have hArg0 : s0.readReg64 (.gpr 0#5) = addr a.validator := by
    simpa [argsList, argReg] using hadm.argRegs 0 (by simp [argsList])
  have hArg1 : s0.readReg64 (.gpr 1#5) = addr a.balance := by
    simpa [argsList, argReg] using hadm.argRegs 1 (by simp [argsList])
  have hArg2 : s0.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argsList, argReg] using hadm.argRegs 2 (by simp [argsList])
  let arr1 : Array (BitVec 32) :=
    #[words1[0], words1[1], words1[2], words1[3], words1[4],
      blWord (callImm (e.base + 20#64) gmbBase),
      words1[6], words1[7],
      blWord (callImm (e.base + 32#64) execBase),
      words1[9], words1[10], words1[11], words1[12], words1[13], words1[14], words1[15],
      words1[16], words1[17], words1[18], words1[19], words1[20], words1[21], words1[22]]
  have hw1 : linkedWords1 e.base gmbBase execBase = arr1.toList := rfl
  let prog := e.prog
  have hLoad1 : prog.CodeLoaded s0.mem := hadm.loaded
  have hProgEq : prog = Arm64.Program.ofWords e.base arr1.toList := by
    dsimp only [prog]; rw [hProg, hw1]
  have hProgBase : prog.base = e.base := by rw [hProgEq]; rfl
  have hfetch (idx : Nat) (hi : idx < 23) (mem : Arm64.Memory) (hl : prog.CodeLoaded mem) :
      prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx)) = decode arr1[idx] := by
    rw [hProgEq] at hl ⊢; exact fetch_word_at e.base arr1 mem hl ⟨idx, hi⟩
  have hSpA : s0.spAligned = true := spAligned_of_mod16 s0.sp hSpMod
  have hsp64_eq : s0.sp + (-64#64 : BitVec 64) = s0.sp - 64#64 := bv_add_neg s0.sp 64 (by decide)
  have hcwA : s0.mem.canWrite (s0.sp - 64#64) 8 = true :=
    canWrite8_of_stack0 hSpRoom64 (by omega) fun j hj => (hStackPerm64 j hj).2
  have hcwB : s0.mem.canWrite (s0.sp - 64#64 + 8#64) 8 = true :=
    canWrite8_of_stack (off := 8) hSpRoom64 (by omega) fun j hj => (hStackPerm64 j hj).2
  -- 0: stp x29, x30, [sp, #-64]!
  have hf0 : prog.fetchMem s0.mem s0.pc = some ip0 := by
    have h := hfetch 0 (by omega) s0.mem hLoad1
    rw [show (4 * 0 : Nat) = 0 from rfl, BitVec.add_zero] at h
    rw [hPc]; exact h.trans dec1_0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = prog.evalInst ip0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_run, hs1_pc, hs1_sp, hs1_mem, _, hs1_reg⟩ :=
    step_stp_pre_sp hs1 hSpA (by rw [hsp64_eq]; exact hcwA) (by rw [hsp64_eq]; exact hcwB)
  have hs1_run' : s1.status = .Running := hs1_run.trans hRun
  have hs1_pc' : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc, hPc]
  have hs1_sp' : s1.sp = s0.sp - 64#64 := hs1_sp.trans hsp64_eq
  have hs1_mem' : s1.mem = (s0.mem.write64 (s0.sp - 64#64) (s0.readReg64 (.gpr 29#5))).write64
      (s0.sp - 56#64) (s0.readReg64 (.gpr 30#5)) := by
    rw [hsp64_eq, bv_sub_add_eq s0.sp 64 8 56 rfl] at hs1_mem; exact hs1_mem
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false) := by
    intro p; rw [hs1_mem']
    exact ⟨(perm_write64 _ _ p _).trans (perm_write64 _ _ p _),
      fun hp => isLazyFree_write64_false _ _ p _ (isLazyFree_write64_false _ _ p _ hp)⟩
  have hs1_unch : ∀ p, ¬Within (s0.sp.toNat - 64) 64 p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hns; rw [hs1_mem']
    refine (read8_write64_ne_of_forall _ (s0.sp - 56#64) _ p fun k hk heq => ?_).trans
      (read8_write64_ne_of_forall _ (s0.sp - 64#64) _ p fun k hk heq => ?_)
    · exact bv_not_within_sub s0.sp p 56 8 64 k hns (by omega) (by omega) hk hSpRoom64 heq
    · exact bv_not_within_sub s0.sp p 64 8 64 k hns (by omega) (by omega) hk hSpRoom64 heq
  have hs1_load1 : prog.CodeLoaded s1.mem := by
    have hlen : prog.code.length = 92 := by dsimp only [prog]; rw [hProg]; exact caller_words1_length e.base gmbBase execBase
    exact codeLoaded_of_mem_eq hLoad1 (fun j hj => by rw [hProgBase]; rw [hlen] at hj; exact hs1_unch _ (fun hw => hDisjStack1 j hj (by unfold Within at hw ⊢; omega)))
      (fun p => (hs1_perm p).1) (fun p hp => (hs1_perm p).2 hp)
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.validator := (hs1_reg 0#5).trans hArg0
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.balance := (hs1_reg 1#5).trans hArg1
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := (hs1_reg 2#5).trans hArg2
  -- 1: mov x29, sp
  have hf1 : prog.fetchMem s1.mem s1.pc = some ip1 := by
    rw [hs1_pc']; exact (hfetch 1 (by omega) s1.mem hs1_load1).trans dec1_1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = prog.evalInst ip1 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_run, hs2_pc, hs2_sp, hs2_mem, _, _, hs2_reg⟩ := step_add_sp_gpr hs2
  have hs2_run' : s2.status = .Running := hs2_run.trans hs1_run'
  have hs2_pc' : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc, hs1_pc', bv_pc_step]
  have hs2_sp' : s2.sp = s0.sp - 64#64 := hs2_sp.trans hs1_sp'
  have hs2_mem' : s2.mem = s1.mem := hs2_mem
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.validator := (hs2_reg 0#5 (by decide)).trans hs1_x0
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.balance := (hs2_reg 1#5 (by decide)).trans hs1_x1
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := (hs2_reg 2#5 (by decide)).trans hs1_x2
  -- 2: stp x0, x1, [sp, #16]
  have hs2_spA : s2.spAligned = true := by
    unfold State.spAligned; rw [hs2_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 64 hSpMod (by decide) hSpRoom64)
  have hs2_cw16 : s2.mem.canWrite (s2.sp + 16#64) 8 = true := by
    rw [hs2_sp', hs2_mem', canWrite_of_perm_eq (fun p => (hs1_perm p).1)]
    exact canWrite8_of_stack (off := 16) hSpRoom64 (by omega) fun j hj => (hStackPerm64 j hj).2
  have hs2_cw24 : s2.mem.canWrite (s2.sp + 16#64 + 8#64) 8 = true := by
    rw [hs2_sp', hs2_mem', canWrite_of_perm_eq (fun p => (hs1_perm p).1),
      show s0.sp - 64#64 + 16#64 + 8#64 = s0.sp - BitVec.ofNat 64 64 + BitVec.ofNat 64 24 from by bv_omega]
    exact canWrite8_of_stack (off := 24) hSpRoom64 (by omega) fun j hj => (hStackPerm64 j hj).2
  have hf2 : prog.fetchMem s2.mem s2.pc = some ip2 := by
    rw [hs2_pc', hs2_mem']; exact (hfetch 2 (by omega) s1.mem hs1_load1).trans dec1_2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = prog.evalInst ip2 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_run, hs3_pc, hs3_sp, hs3_mem, _, hs3_reg⟩ :=
    step_stp_offset_sp hs3 hs2_spA hs2_cw16 hs2_cw24
  have hs3_run' : s3.status = .Running := hs3_run.trans hs2_run'
  have hs3_pc' : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc, hs2_pc', bv_pc_step]
  have hs3_sp' : s3.sp = s0.sp - 64#64 := hs3_sp.trans hs2_sp'
  have hs3_mem' : s3.mem = (s1.mem.write64 (s0.sp - 48#64) (addr a.validator)).write64 (s0.sp - 40#64) (addr a.balance) := by
    rw [hs2_sp', hs2_mem', hs2_x0, hs2_x1, bv_sub_add_eq s0.sp 64 16 48 rfl,
      bv_sub_add_eq s0.sp 48 8 40 rfl] at hs3_mem
    exact hs3_mem
  have hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false) := by
    intro p; rw [hs3_mem']
    exact ⟨((perm_write64 _ _ p _).trans (perm_write64 _ _ p _)).trans (hs1_perm p).1,
      fun hp => isLazyFree_write64_false _ _ p _ (isLazyFree_write64_false _ _ p _ ((hs1_perm p).2 hp))⟩
  have hs3_unch_s1 : ∀ p, ¬Within (s0.sp.toNat - 48) 16 p → s3.mem.read8 p = s1.mem.read8 p := by
    intro p hns; rw [hs3_mem']
    refine (read8_write64_ne_of_forall _ (s0.sp - 40#64) _ p fun k hk heq => ?_).trans
      (read8_write64_ne_of_forall _ (s0.sp - 48#64) _ p fun k hk heq => ?_)
    · exact bv_not_within_sub_sub s0.sp p 40 8 16 48 k hns (by omega) (by omega) (by omega) hk (by omega) heq
    · exact bv_not_within_sub_sub s0.sp p 48 8 16 48 k hns (by omega) (by omega) (by omega) hk (by omega) heq
  have hs3_unch : ∀ p, ¬Within (s0.sp.toNat - 64) 64 p → s3.mem.read8 p = s0.mem.read8 p := by
    intro p hns
    have hnw : ¬Within (s0.sp.toNat - 48) 16 p := fun hw => hns (by unfold Within at hw ⊢; omega)
    exact (hs3_unch_s1 p hnw).trans (hs1_unch p hns)
  have hs3_load1 : prog.CodeLoaded s3.mem := by
    have hlen : prog.code.length = 92 := by dsimp only [prog]; rw [hProg]; exact caller_words1_length e.base gmbBase execBase
    exact codeLoaded_of_mem_eq hLoad1 (fun j hj => by rw [hProgBase]; rw [hlen] at hj; exact hs3_unch _ (fun hw => hDisjStack1 j hj (by unfold Within at hw ⊢; omega)))
      (fun p => (hs3_perm p).1) (fun p hp => (hs3_perm p).2 hp)
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.validator := (hs3_reg 0#5).trans hs2_x0
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.out := (hs3_reg 2#5).trans hs2_x2
  -- 3: str x2, [sp, #32]
  have hs3_spA : s3.spAligned = true := by
    unfold State.spAligned; rw [hs3_sp']; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 64 hSpMod (by decide) hSpRoom64)
  have hs3_cw32 : s3.mem.canWrite (s3.sp + 32#64) 8 = true := by
    rw [hs3_sp', canWrite_of_perm_eq (fun p => (hs3_perm p).1)]
    exact canWrite8_of_stack (off := 32) hSpRoom64 (by omega) fun j hj => (hStackPerm64 j hj).2
  have hf3 : prog.fetchMem s3.mem s3.pc = some ip3 := by
    rw [hs3_pc']; exact (hfetch 3 (by omega) s3.mem hs3_load1).trans dec1_3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = prog.evalInst ip3 s3 := ⟨_, rfl⟩
  obtain ⟨hs4_run, hs4_pc, hs4_sp, hs4_mem, _, hs4_reg⟩ := step_str_offset_sp hs4 hs3_spA hs3_cw32
  have hs4_run' : s4.status = .Running := hs4_run.trans hs3_run'
  have hs4_pc' : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc, hs3_pc', bv_pc_step]
  have hs4_sp' : s4.sp = s0.sp - 64#64 := hs4_sp.trans hs3_sp'
  have hs4_mem' : s4.mem = s3.mem.write64 (s0.sp - 32#64) (addr a.out) := by
    rw [hs3_sp', hs3_x2, bv_sub_add_eq s0.sp 64 32 32 rfl] at hs4_mem; exact hs4_mem
  have hs4_perm : ∀ p, s4.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → s4.mem.isLazyFree p = false) := by
    intro p; rw [hs4_mem']
    exact ⟨(perm_write64 _ _ p _).trans (hs3_perm p).1,
      fun hp => isLazyFree_write64_false _ _ p _ ((hs3_perm p).2 hp)⟩
  have hs4_unch_s3 : ∀ p, ¬Within (s0.sp.toNat - 32) 8 p → s4.mem.read8 p = s3.mem.read8 p := by
    intro p hns; rw [hs4_mem']
    exact read8_write64_ne_of_forall _ (s0.sp - 32#64) _ p fun k hk heq =>
      bv_not_within_sub_sub s0.sp p 32 8 8 32 k hns (by omega) (by omega) (by omega) hk (by omega) heq
  have hs4_unch64 : ∀ p, ¬Within (s0.sp.toNat - 64) 64 p → s4.mem.read8 p = s0.mem.read8 p := by
    intro p hns
    have hnw : ¬Within (s0.sp.toNat - 32) 8 p := fun hw => hns (by unfold Within at hw ⊢; omega)
    exact (hs4_unch_s3 p hnw).trans (hs3_unch p hns)
  have hs4_unch : ∀ p, ¬Within (s0.sp.toNat - 128) 128 p → s4.mem.read8 p = s0.mem.read8 p := by
    intro p hns; exact hs4_unch64 p (fun hw => hns (by unfold Within at hw ⊢; omega))
  have hs4_load1 : prog.CodeLoaded s4.mem := by
    have hlen : prog.code.length = 92 := by dsimp only [prog]; rw [hProg]; exact caller_words1_length e.base gmbBase execBase
    exact codeLoaded_of_mem_eq hLoad1 (fun j hj => by rw [hProgBase]; rw [hlen] at hj; exact hs4_unch _ (fun hw => hDisjStack1 j hj (by unfold Within at hw ⊢; omega)))
      (fun p => (hs4_perm p).1) (fun p hp => (hs4_perm p).2 hp)
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.validator := (hs4_reg 0#5).trans hs3_x0
  -- 4: add x1, sp, #40
  have hf4 : prog.fetchMem s4.mem s4.pc = some i1_4 := by
    rw [hs4_pc']; exact (hfetch 4 (by omega) s4.mem hs4_load1).trans dec1_4
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = prog.evalInst i1_4 s4 := ⟨_, rfl⟩
  obtain ⟨hs5_run, hs5_pc, hs5_sp, hs5_mem, _, hs5_x1', hs5_reg⟩ := step_add_sp_gpr hs5
  have hs5_run' : s5.status = .Running := hs5_run.trans hs4_run'
  have hs5_pc' : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc, hs4_pc', bv_pc_step]
  have hs5_sp' : s5.sp = s0.sp - 64#64 := hs5_sp.trans hs4_sp'
  have hs5_mem' : s5.mem = s4.mem := hs5_mem
  have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.validator := (hs5_reg 0#5 (by decide)).trans hs4_x0
  have hs5_x1 : s5.readReg64 (.gpr 1#5) = s0.sp - 24#64 := by
    rw [hs5_x1' (by decide), hs4_sp', show BitVec.zeroExtend 64 (40#12) = 40#64 from rfl]
    exact bv_sub_add_eq s0.sp 64 40 24 rfl
  -- 5: bl gmbBase
  let i1_5 : Arm64.Instr := .bl ((callImm (e.base + 20#64) gmbBase).signExtend 64 <<< 2)
  have hf5 : prog.fetchMem s5.mem s5.pc = some i1_5 := by
    rw [hs5_pc', hs5_mem']; exact (hfetch 5 (by omega) s4.mem hs4_load1).trans (decode_blWord _)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = prog.evalInst i1_5 s5 := ⟨_, rfl⟩
  obtain ⟨hs6_run, hs6_pc, hs6_sp, hs6_mem, _, hs6_x30, hs6_reg⟩ := step_bl hs6
  have hs6_run' : s6.status = .Running := hs6_run.trans hs5_run'
  have hs6_pc' : s6.pc = gmbBase := by
    rw [hs6_pc, hs5_pc', show e.base + BitVec.ofNat 64 (4 * 5) = e.base + 20#64 from rfl]
    exact call_target_of_reach _ _ hReachG
  have hs6_sp' : s6.sp = s0.sp - 64#64 := hs6_sp.trans hs5_sp'
  have hs6_mem' : s6.mem = s4.mem := hs6_mem.trans hs5_mem'
  have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.validator := (hs6_reg 0#5 (by decide)).trans hs5_x0
  have hs6_x1 : s6.readReg64 (.gpr 1#5) = s0.sp - 24#64 := (hs6_reg 1#5 (by decide)).trans hs5_x1
  have hs6_x30' : s6.readReg64 (.gpr 30#5) = e.base + BitVec.ofNat 64 (4 * 6) := by
    rw [hs6_x30, hs5_pc', bv_pc_step]
  -- Call gmb.equal at s6 (tmpMax = s0.sp - 24#64)
  let tmpMax : Nat := (s0.sp - 24#64).toNat
  have htmpMax_addr : addr tmpMax = s0.sp - 24#64 := by
    dsimp only [tmpMax]; rw [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have htmpMax_fit : Fits tmpMax 8 := bv_fits_sub8 s0.sp 24 (by decide) (by decide) (by omega)
  have htmpMax_align : tmpMax % 8 = 0 := bv_align8_sub s0.sp 24 hSpMod (by decide) (by omega) (by decide)
  have htmpMax_in128 : ∀ p, Within tmpMax 8 p → Within (s0.sp.toNat - 128) 128 p := fun p hw =>
    bv_within_sub8_in_big s0.sp p 24 128 hSpRoom (by decide) (by decide) hw
  let gmbArgs : GetMaxEffectiveBalance.Args := ⟨a.preset, a.validator, tmpMax⟩
  have hgmbEnt : GetMaxEffectiveBalance.spec.entry s6.mem.read8 gmbArgs := by
    refine ⟨hEnt.2.1, hValFit, htmpMax_align, htmpMax_fit, ?_⟩
    exact apart_of_disjoint (by decide) (by decide) htmpMax_fit hValFit fun p hw hp =>
      (hadm.stackApart p (hInStack p (htmpMax_in128 p hw))).2.1 (Or.inl hp)
  let eGmb : Contract.Env :=
    { state := s6
      prog := Arm64.Program.ofWords gmbBase
        (Lantern.Proofs.ARM64.lantern_get_max_effective_balance.linkedWords gmbBase c2Base)
      base := gmbBase
      textBytes := Lantern.Models.ARM64.lantern_get_max_effective_balance.bytes0.size
      calleeName := e.calleeName
      mkEvent := Lantern.Proofs.ARM64.lantern_get_max_effective_balance.mkEvent
      stackBytes := 48
      entryOffset := 0 }
  have hGmbLen : eGmb.prog.code.length = 76 := gmb_words_length gmbBase c2Base
  have hgmbLoad : eGmb.prog.CodeLoaded s6.mem := by
    rw [hs6_mem']
    exact codeLoaded_of_mem_eq hGmbLoad
      (fun j hj => hs4_unch _ (fun hw => hGmbApart _ (by
        have hcl := hGmbLoad; rw [Arm64.Program.CodeLoaded] at hcl; rw [hGmbLen] at hj
        have hfit : gmbBase.toNat + 76 ≤ 2 ^ 64 := by have := hcl.2.1; rwa [hGmbLen] at this
        exact bv_within_base_add hfit hj) (hInStack _ hw)))
      (fun p => (hs4_perm p).1) (fun p hp => (hs4_perm p).2 hp)
  have hC2_s6 : (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded s6.mem := by
    have hlen2 := c2_linkedWords_length c2Base c3Base
    rw [hs6_mem']
    exact codeLoaded_of_mem_eq hC2Load
      (fun j hj => hs4_unch _ (fun hw => hC2Apart _ (by
        have hcl := hC2Load; rw [Arm64.Program.CodeLoaded] at hcl; rw [hlen2] at hj
        have hfit : c2Base.toNat + 24 ≤ 2 ^ 64 := by have := hcl.2.1; rwa [hlen2] at this
        exact bv_within_base_add hfit hj) (hInStack _ hw)))
      (fun p => (hs4_perm p).1) (fun p hp => (hs4_perm p).2 hp)
  have hC3_s6 : (Arm64.Program.ofWords c3Base c3Words.toList).CodeLoaded s6.mem := by
    have hlen3 : (Arm64.Program.ofWords c3Base c3Words.toList).code.length = 24 := ofWords_code_length c3Base c3Words.toList
    rw [hs6_mem']
    exact codeLoaded_of_mem_eq hC3Load
      (fun j hj => hs4_unch _ (fun hw => hC3Apart _ (by
        have hcl := hC3Load; rw [Arm64.Program.CodeLoaded] at hcl; rw [hlen3] at hj
        have hfit : c3Base.toNat + 24 ≤ 2 ^ 64 := by have := hcl.2.1; rw [ofWords_code_length] at this; exact this
        exact bv_within_base_add hfit hj) (hInStack _ hw)))
      (fun p => (hs4_perm p).1) (fun p hp => (hs4_perm p).2 hp)
  have hgmbInStack : ∀ p, stack eGmb p → Within (s0.sp.toNat - 128) 128 p := by
    intro p hp; unfold stack at hp; dsimp only [eGmb] at hp
    rw [hs6_sp'] at hp
    have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64)] at hp
    have h1 : (2 ^ 64 - 64 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 64 := by omega
    rw [h1] at hp; unfold Within; omega
  have hgmbDisjTmp : ∀ p, stack eGmb p → ¬Within tmpMax 8 p := by
    intro p hp hw; unfold stack at hp; dsimp only [eGmb] at hp; rw [hs6_sp'] at hp
    exact bv_within_sub_sub_disj s0.sp p 112 48 24 8 (by omega) (by decide)
      (by have hlt := s0.sp.isLt
          have h1 : (s0.sp - 64#64).toNat = s0.sp.toNat - 64 := by
            rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64)]; omega
          unfold Within; rw [h1] at hp; exact ⟨by omega, by omega⟩) hw (by omega)
  have hgmbAdm : Lantern.Proofs.ARM64.lantern_get_max_effective_balance.machine.admissible
      eGmb s6.mem.read8 gmbArgs := by
    refine ⟨⟨rfl, rfl, rfl, c2Base, c3Base, rfl, hReachG2, hReachC3, hC2Name, hC3Name,
      hC2_s6, hC3_s6,
      fun p hw hst => hC2Apart p hw (hInStack p (hgmbInStack p hst)),
      fun p hw hst => hC3Apart p hw (hInStack p (hgmbInStack p hst))⟩, ?_⟩
    have hcl := hGmbLoad; rw [Arm64.Program.CodeLoaded] at hcl
    refine
      { loaded := hgmbLoad
        placed := by change gmbBase.toNat + Lantern.Models.ARM64.lantern_get_max_effective_balance.bytes0.size ≤ 2 ^ 64; rw [show Lantern.Models.ARM64.lantern_get_max_effective_balance.bytes0.size = 76 from rfl, ← hGmbLen]; exact hcl.2.1
        running := hs6_run'
        pc := by simpa [eGmb] using hs6_pc'
        memory := fun _ => rfl
        argCount := by simp [GetMaxEffectiveBalance.argsList]
        argRegs := by
          intro i hi
          match i with
          | 0 => simpa [eGmb, gmbArgs, GetMaxEffectiveBalance.argsList, argReg] using hs6_x0
          | 1 => change s6.readReg64 (argReg 1) = addr tmpMax; rw [htmpMax_addr]; exact hs6_x1
          | n + 2 => exfalso; exact Nat.not_lt_of_ge (Nat.le_add_left 2 n) (by simpa [GetMaxEffectiveBalance.argsList] using hi)
        argFit := by
          intro x hx
          simp only [gmbArgs, GetMaxEffectiveBalance.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · unfold Fits at hValFit; omega
          · unfold Fits at htmpMax_fit; omega
        spAligned := by
          change s6.sp.toNat % 16 = 0; rw [hs6_sp']
          exact bv_sp_mod16 s0.sp 64 hSpMod (by decide) hSpRoom64
        stackBytes := rfl
        stackRoom := by change 48 ≤ s6.sp.toNat; rw [hs6_sp']; exact bv_sub_ge s0.sp 64 48 (by omega)
        stackApart := fun p hp =>
          ⟨fun hi => hGmbApart p hi (hInStack p (hgmbInStack p hp)),
           fun hr => (hadm.stackApart p (hInStack p (hgmbInStack p hp))).2.1 (Or.inl hr),
           fun hw => hgmbDisjTmp p hp hw⟩
        dataApart := fun p hp hc =>
          hGmbApart p (by simpa [image, eGmb] using hc) (hInStack p (htmpMax_in128 p hp))
        stackPerm := fun p hp => by
          have hsp := hadm.stackPerm p (hInStack p (hgmbInStack p hp))
          rw [hs6_mem']
          refine ⟨canRead_of_perm_mono (fun q => (hs4_perm q).1) (fun q hq => (hs4_perm q).2 hq) p 1 hsp.1, ?_⟩
          rw [canWrite_of_perm_eq (fun q => (hs4_perm q).1)]; exact hsp.2
        readPerm := fun p hp => by
          change Within a.validator 128 p at hp; rw [hs6_mem']
          exact canRead_of_perm_mono (fun q => (hs4_perm q).1) (fun q hq => (hs4_perm q).2 hq) p 1 (hadm.readPerm p (Or.inl hp))
        writePerm := fun p hp => by
          change Within tmpMax 8 p at hp
          have hsp := hadm.stackPerm p (hInStack p (htmpMax_in128 p hp))
          rw [hs6_mem']
          refine ⟨canRead_of_perm_mono (fun q => (hs4_perm q).1) (fun q hq => (hs4_perm q).2 hq) p 1 hsp.1, ?_⟩
          rw [canWrite_of_perm_eq (fun q => (hs4_perm q).1)]; exact hsp.2 }
  obtain ⟨⟨fgmb, runGmb, evsGmb, hwGmb, rfl⟩, hForallGmb⟩ :=
    Lantern.ARM64.lantern_get_max_effective_balance.equal eGmb s6.mem.read8 gmbArgs hgmbEnt hgmbAdm
  obtain ⟨hGGmb, hRetGmb⟩ := hForallGmb fgmb (project eGmb fgmb evsGmb) ⟨evsGmb, hwGmb, rfl⟩
  have hs6_spMod : s6.sp.toNat % 16 = 0 := by rw [hs6_sp']; exact bv_sp_mod16 s0.sp 64 hSpMod (by decide) hSpRoom64
  have hs6_spRoom48 : 48 ≤ s6.sp.toNat := by rw [hs6_sp']; exact bv_sub_ge s0.sp 64 48 (by omega)
  have hs6_stackPerm48 : ∀ j < 48,
      s6.mem.canRead (s6.sp - 48#64 + BitVec.ofNat 64 j) 1 = true ∧
      s6.mem.canWrite (s6.sp - 48#64 + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; rw [hs6_sp', hs6_mem', bv_sub_sub_eq s0.sp 64 48, bv_sub_off_112]
    refine ⟨canRead_of_perm_mono (fun q => (hs4_perm q).1) (fun q hq => (hs4_perm q).2 hq) _ 1 (hStackPerm (16 + j) (by omega)).1, ?_⟩
    rw [canWrite_of_perm_eq (fun q => (hs4_perm q).1)]; exact (hStackPerm (16 + j) (by omega)).2
  have hs6_cr48 : s6.mem.canRead (addr a.validator + 48#64) 1 = true := by
    rw [hs6_mem']; refine canRead_of_perm_mono (fun q => (hs4_perm q).1) (fun q hq => (hs4_perm q).2 hq) _ 1 (hadm.readPerm _ ?_)
    left; change Within a.validator 128 _; unfold Within; unfold Fits at hValFit
    rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hs6_cw24 : s6.mem.canWrite (s0.sp - 24#64) 8 = true := by
    rw [hs6_mem', canWrite_of_perm_eq (fun q => (hs4_perm q).1), ← bv_sub_add_eq s0.sp 64 40 24 rfl]
    exact canWrite8_of_stack (off := 40) hSpRoom64 (by omega) fun j hj => (hStackPerm64 j hj).2
  have hs6_disjG : ∀ j < 76, ¬Within (s6.sp.toNat - 48) 48 (gmbBase + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hGmbApart _ (by have hcl := hGmbLoad; rw [Arm64.Program.CodeLoaded] at hcl; have hfit : gmbBase.toNat + 76 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [hGmbLen] at this; exact this }; exact bv_within_base_add hfit hj)
    apply hInStack; rw [hs6_sp'] at hw
    exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hw (by omega)
  have hs6_disj2 : ∀ j < 24, ¬Within (s6.sp.toNat - 48) 48 (c2Base + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hC2Apart _ (by have hcl := hC2Load; rw [Arm64.Program.CodeLoaded] at hcl; have hfit : c2Base.toNat + 24 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [c2_linkedWords_length] at this; exact this }; exact bv_within_base_add hfit hj)
    apply hInStack; rw [hs6_sp'] at hw
    exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hw (by omega)
  have hs6_disj3 : ∀ j < 24, ¬Within (s6.sp.toNat - 48) 48 (c3Base + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hC3Apart _ (by have hcl := hC3Load; rw [Arm64.Program.CodeLoaded] at hcl; have hfit : c3Base.toNat + 24 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [ofWords_code_length] at this; exact this }; exact bv_within_base_add hfit hj)
    apply hInStack; rw [hs6_sp'] at hw
    exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hw (by omega)
  have hs6_disjOS : ∀ p, Within (s6.sp.toNat - 48) 48 p → ¬Within (s0.sp - 24#64).toNat 8 p := by
    intro p hp hw; exact hgmbDisjTmp p (by
      unfold stack; dsimp only [eGmb]; rw [hs6_sp'] at hp ⊢; unfold Within at hp; have := hs6_spRoom48; rw [hs6_sp'] at this; exact ⟨by omega, by omega⟩) (by simpa [tmpMax] using hw)
  have hs6_disjOG : ∀ j < 76, ¬Within (s0.sp - 24#64).toNat 8 (gmbBase + BitVec.ofNat 64 j) := by
    intro j hj hw; exact hGmbApart _ (by have hcl := hGmbLoad; rw [Arm64.Program.CodeLoaded] at hcl; have hfit : gmbBase.toNat + 76 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [hGmbLen] at this; exact this }; exact bv_within_base_add hfit hj)
      (hInStack _ (htmpMax_in128 _ (by simpa [tmpMax] using hw)))
  have hs6_disjO2 : ∀ j < 24, ¬Within (s0.sp - 24#64).toNat 8 (c2Base + BitVec.ofNat 64 j) := by
    intro j hj hw; exact hC2Apart _ (by have hcl := hC2Load; rw [Arm64.Program.CodeLoaded] at hcl; have hfit : c2Base.toNat + 24 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [c2_linkedWords_length] at this; exact this }; exact bv_within_base_add hfit hj)
      (hInStack _ (htmpMax_in128 _ (by simpa [tmpMax] using hw)))
  have hs6_disjO3 : ∀ j < 24, ¬Within (s0.sp - 24#64).toNat 8 (c3Base + BitVec.ofNat 64 j) := by
    intro j hj hw; exact hC3Apart _ (by have hcl := hC3Load; rw [Arm64.Program.CodeLoaded] at hcl; have hfit : c3Base.toNat + 24 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [ofWords_code_length] at this; exact this }; exact bv_within_base_add hfit hj)
      (hInStack _ (htmpMax_in128 _ (by simpa [tmpMax] using hw)))
  obtain ⟨fgmb_perm, fgmb_low, fgmb_len, fgmb_tgt, fgmb_kb⟩ :=
    gmb_trace_info hs6_pc' hReachG2 hReachC3 hgmbLoad hC2_s6 hC3_s6 hs6_x0 hs6_x1 htmpMax_fit
      hs6_spMod hs6_spRoom48 hs6_stackPerm48 hs6_cr48 hs6_cw24
      hs6_disjG hs6_disj2 hs6_disj3 hs6_disjOS hs6_disjOG hs6_disjO2 hs6_disjO3 hwGmb
  have hfgmb_run : fgmb.status = .Running := hwGmb.alive
  have hfgmb_pc : fgmb.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
    have hp := hRetGmb.1; change fgmb.pc = s6.readReg64 (argReg 30) at hp; exact hp.trans hs6_x30'
  have hfgmb_sp : fgmb.sp = s0.sp - 64#64 := hRetGmb.2.1.trans hs6_sp'
  have hfgmb_perm0 : ∀ p, fgmb.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → fgmb.mem.isLazyFree p = false) := by
    intro p; have h1 := fgmb_perm p; rw [hs6_mem'] at h1
    exact ⟨h1.1.trans (hs4_perm p).1, fun hp => h1.2 ((hs4_perm p).2 hp)⟩
  have hfgmb_unch_s4 : ∀ p, ¬Within (s0.sp - 24#64).toNat 8 p → ¬Within (s6.sp.toNat - 48) 48 p →
      fgmb.mem.read8 p = s4.mem.read8 p := by
    intro p hnw hnst; rw [← hs6_mem']
    exact hGGmb.unchanged p (fun hw => hnw (by change Within tmpMax 8 p at hw; simpa [tmpMax] using hw)) (fun h => h) (fun hw => by
      apply hnst; change stack eGmb p at hw; unfold stack at hw; dsimp only [eGmb] at hw; unfold Within; omega)
  have hfgmb_unch64 : ∀ p, ¬Within (s0.sp.toNat - 64) 64 p → ¬Within (s0.sp.toNat - 112) 48 p →
      fgmb.mem.read8 p = s0.mem.read8 p := by
    intro p hn64 hn112
    have hnw : ¬Within (s0.sp - 24#64).toNat 8 p := fun hw => hn64 (by
      have := htmpMax_in128 p (by simpa [tmpMax] using hw)
      unfold Within at hw
      have hlt := s0.sp.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64)] at hw
      have h1 : (2 ^ 64 - 24 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 24 := by omega
      rw [h1] at hw; unfold Within; omega)
    have hnst : ¬Within (s6.sp.toNat - 48) 48 p := fun hw => hn112 (by
      rw [hs6_sp'] at hw
      have hlt := s0.sp.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64)] at hw
      have h1 : (2 ^ 64 - 64 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 64 := by omega
      rw [h1] at hw; unfold Within at hw ⊢; omega)
    exact (hfgmb_unch_s4 p hnw hnst).trans (hs4_unch64 p hn64)
  have hfgmb_unch : ∀ p, ¬Within (s0.sp.toNat - 128) 128 p → fgmb.mem.read8 p = s0.mem.read8 p := by
    intro p hn128
    exact hfgmb_unch64 p (fun hw => hn128 (by unfold Within at hw ⊢; omega))
      (fun hw => hn128 (by unfold Within at hw ⊢; omega))
  have hfgmb_load1 : prog.CodeLoaded fgmb.mem := by
    have hlen : prog.code.length = 92 := by dsimp only [prog]; rw [hProg]; exact caller_words1_length e.base gmbBase execBase
    exact codeLoaded_of_mem_eq hLoad1 (fun j hj => by rw [hProgBase]; rw [hlen] at hj; exact hfgmb_unch _ (hDisjStack1 j hj))
      (fun p => (hfgmb_perm0 p).1) (fun p hp => (hfgmb_perm0 p).2 hp)
  have hfgmb_read_m : ∀ p, ¬stack e p → fgmb.mem.read8 p = m p := by
    intro p hp; exact (hfgmb_unch p fun hw => hp (hInStack p hw)).trans (hadm.memory p)
  have hs6_read_m : ∀ p, ¬stack e p → s6.mem.read8 p = m p := by
    intro p hp; rw [hs6_mem']; exact (hs4_unch p fun hw => hp (hInStack p hw)).trans (hadm.memory p)
  have hMaxEq : GetMaxEffectiveBalance.maxEffectiveBalance a.preset s6.mem.read8 a.validator =
      GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator := by
    simp only [GetMaxEffectiveBalance.maxEffectiveBalance_eq (out := 0), HasCompoundingWithdrawalCredential.hasCompoundingBool_eq]
    rw [hs6_read_m (addr (a.validator + 48)) fun hst => (hadm.stackApart _ hst).2.1 (Or.inl (by
      change Within a.validator 128 _; unfold Within; unfold Fits at hValFit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
  have hfgmb_m40 : fgmb.mem.read64 (s0.sp - 24#64) =
      BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) := by
    have hu := hGGmb.result.2
    change HoldsU64 fgmb.mem.read8 tmpMax
      (GetMaxEffectiveBalance.maxEffectiveBalance a.preset s6.mem.read8 a.validator) at hu
    rw [hMaxEq] at hu
    have h64 := read64_of_holdsU64 fgmb.mem tmpMax _ htmpMax_fit
      (GetMaxEffectiveBalance.maxEffectiveBalance_lt a.preset m a.validator) hu
    rwa [htmpMax_addr] at h64
  -- Preserve caller's 5 slots ([sp-64..sp-24)) across gmb
  have hfgmb_unch_slots : ∀ p, Within (s0.sp.toNat - 64) 40 p → fgmb.mem.read8 p = s4.mem.read8 p := by
    intro p hw
    refine hfgmb_unch_s4 p ?_ ?_
    · unfold Within at hw ⊢
      have hlt := s0.sp.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64)]
      have h1 : (2 ^ 64 - 24 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 24 := by omega
      rw [h1]; omega
    · rw [hs6_sp']; unfold Within at hw ⊢
      have hlt := s0.sp.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64)]
      have h1 : (2 ^ 64 - 64 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 64 := by omega
      rw [h1]; omega
  -- 6: ldr x0, [sp, #16]
  have hfgmb_spA : fgmb.spAligned = true := by
    unfold State.spAligned; rw [hfgmb_sp]; exact spAligned_of_mod16 _ (bv_sp_mod16 s0.sp 64 hSpMod (by decide) hSpRoom64)
  have hfgmb_cr16 : fgmb.mem.canRead (fgmb.sp + 16#64) 8 = true := by
    rw [hfgmb_sp]; exact canRead_of_perm_mono (fun p => (hfgmb_perm0 p).1) (fun p hp => (hfgmb_perm0 p).2 hp) _ 8
      (canRead8_of_stack (off := 16) hSpRoom64 (by omega) fun j hj => (hStackPerm64 j hj).1)
  have hf6 : prog.fetchMem fgmb.mem fgmb.pc = some i1_6 := by
    rw [hfgmb_pc]; exact (hfetch 6 (by omega) fgmb.mem hfgmb_load1).trans dec1_6
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = prog.evalInst i1_6 fgmb := ⟨_, rfl⟩
  obtain ⟨hs7_run, hs7_pc, hs7_sp, hs7_mem, _, hs7_x0', hs7_reg⟩ := step_ldr_offset_sp hs7 hfgmb_spA hfgmb_cr16
  have hs7_run' : s7.status = .Running := hs7_run.trans hfgmb_run
  have hs7_pc' : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc, hfgmb_pc, bv_pc_step]
  have hs7_sp' : s7.sp = s0.sp - 64#64 := hs7_sp.trans hfgmb_sp
  have hs7_mem' : s7.mem = fgmb.mem := hs7_mem
  have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.validator := by
    rw [hs7_x0' (by decide), hfgmb_sp, bv_sub_add_eq s0.sp 64 16 48 rfl]
    have h48_g : fgmb.mem.read64 (s0.sp - 48#64) = s4.mem.read64 (s0.sp - 48#64) :=
      read64_eq_of_read8_eq fun j hj => hfgmb_unch_slots _ (bv_within_sub_add_off_sub s0.sp 48 j 40 64 (by omega) (by omega) (by omega) (by omega) (by omega))
    have h48_4 : s4.mem.read64 (s0.sp - 48#64) = s3.mem.read64 (s0.sp - 48#64) :=
      read64_slot_preserved hSpRoom64 (by omega) (by omega) (by omega) (by omega) (by omega) hs4_unch_s3
    rw [h48_g, h48_4, hs3_mem']
    have h8 : ((s1.mem.write64 (s0.sp - 48#64) (addr a.validator)).write64 (s0.sp - 40#64) (addr a.balance)).read64 (s0.sp - 48#64) =
        (s1.mem.write64 (s0.sp - 48#64) (addr a.validator)).read64 (s0.sp - 48#64) :=
      read64_eq_of_read8_eq fun j hj => read8_write64_ne_of_forall _ _ _ _ fun k hk =>
        bv_disj_sub_slots s0.sp 48 40 (by omega) (by decide) (by decide) j k hj hk
    rw [h8, read64_write64]
  -- 7: add x1, sp, #48
  have hf7 : prog.fetchMem s7.mem s7.pc = some i1_7 := by
    rw [hs7_pc', hs7_mem']; exact (hfetch 7 (by omega) fgmb.mem hfgmb_load1).trans dec1_7
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = prog.evalInst i1_7 s7 := ⟨_, rfl⟩
  obtain ⟨hs8_run, hs8_pc, hs8_sp, hs8_mem, _, hs8_x1', hs8_reg⟩ := step_add_sp_gpr hs8
  have hs8_run' : s8.status = .Running := hs8_run.trans hs7_run'
  have hs8_pc' : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by rw [hs8_pc, hs7_pc', bv_pc_step]
  have hs8_sp' : s8.sp = s0.sp - 64#64 := hs8_sp.trans hs7_sp'
  have hs8_mem' : s8.mem = fgmb.mem := hs8_mem.trans hs7_mem'
  have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.validator := (hs8_reg 0#5 (by decide)).trans hs7_x0
  have hs8_x1 : s8.readReg64 (.gpr 1#5) = s0.sp - 16#64 := by
    rw [hs8_x1' (by decide), hs7_sp', show BitVec.zeroExtend 64 (48#12) = 48#64 from rfl]
    exact bv_sub_add_eq s0.sp 64 48 16 rfl
  -- 8: bl execBase
  let i1_8 : Arm64.Instr := .bl ((callImm (e.base + 32#64) execBase).signExtend 64 <<< 2)
  have hf8 : prog.fetchMem s8.mem s8.pc = some i1_8 := by
    rw [hs8_pc', hs8_mem']; exact (hfetch 8 (by omega) fgmb.mem hfgmb_load1).trans (decode_blWord _)
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = prog.evalInst i1_8 s8 := ⟨_, rfl⟩
  obtain ⟨hs9_run, hs9_pc, hs9_sp, hs9_mem, _, hs9_x30, hs9_reg⟩ := step_bl hs9
  have hs9_run' : s9.status = .Running := hs9_run.trans hs8_run'
  have hs9_pc' : s9.pc = execBase := by
    rw [hs9_pc, hs8_pc', show e.base + BitVec.ofNat 64 (4 * 8) = e.base + 32#64 from rfl]
    exact call_target_of_reach _ _ hReachE
  have hs9_sp' : s9.sp = s0.sp - 64#64 := hs9_sp.trans hs8_sp'
  have hs9_mem' : s9.mem = fgmb.mem := hs9_mem.trans hs8_mem'
  have hs9_x0 : s9.readReg64 (.gpr 0#5) = addr a.validator := (hs9_reg 0#5 (by decide)).trans hs8_x0
  have hs9_x1 : s9.readReg64 (.gpr 1#5) = s0.sp - 16#64 := (hs9_reg 1#5 (by decide)).trans hs8_x1
  have hs9_x30' : s9.readReg64 (.gpr 30#5) = e.base + BitVec.ofNat 64 36 := by
    rw [hs9_x30, hs8_pc']; exact bv_pc_add_nat e.base (4 * 8) 4 36 (by decide)
  -- Call exec.equal at s9 (tmpCred = s0.sp - 16#64)
  let tmpCred : Nat := (s0.sp - 16#64).toNat
  have htmpCred_addr : addr tmpCred = s0.sp - 16#64 := by
    dsimp only [tmpCred]; rw [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have htmpCred_fit : Fits tmpCred 8 := by
    unfold Fits tmpCred; have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
    have h1 : (2 ^ 64 - 16 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 16 := by omega
    rw [h1]; omega
  have htmpCred_align : tmpCred % 8 = 0 := by
    dsimp only [tmpCred]; have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
    have h1 : (2 ^ 64 - 16 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 16 := by omega
    rw [h1]; omega
  have htmpCred_in128 : ∀ p, Within tmpCred 8 p → Within (s0.sp.toNat - 128) 128 p := by
    intro p hw; unfold Within at hw ⊢; dsimp only [tmpCred] at hw
    have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)] at hw
    have h1 : (2 ^ 64 - 16 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 16 := by omega
    rw [h1] at hw; omega
  let execArgs : HasExecutionWithdrawalCredential.Args := ⟨a.validator, tmpCred⟩
  have hexecEnt : HasExecutionWithdrawalCredential.spec.entry s9.mem.read8 execArgs := by
    refine ⟨hEnt.2.1, hValFit, htmpCred_align, htmpCred_fit, ?_⟩
    exact apart_of_disjoint (by decide) (by decide) htmpCred_fit hValFit fun p hw hp =>
      (hadm.stackApart p (hInStack p (htmpCred_in128 p hw))).2.1 (Or.inl hp)
  let eExec : Contract.Env :=
    { state := s9
      prog := Arm64.Program.ofWords execBase
        (Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.linkedWords execBase c1Base c2Base)
      base := execBase
      textBytes := Lantern.Models.ARM64.lantern_has_execution_withdrawal_credential.bytes0.size
      calleeName := e.calleeName
      mkEvent := Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.mkEvent
      stackBytes := 64
      entryOffset := 0 }
  have hExecLen : eExec.prog.code.length = 64 := by
    let arrE : Array (BitVec 32) :=
      #[execWords[0], execWords[1], execWords[2], execWords[3], blWord (callImm (execBase + 16#64) c1Base),
        execWords[5], execWords[6], execWords[7], blWord (callImm (execBase + 32#64) c2Base),
        execWords[9], execWords[10], execWords[11], execWords[12], execWords[13], execWords[14], execWords[15]]
    have hwE : Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.linkedWords execBase c1Base c2Base = arrE.toList := rfl
    dsimp only [eExec]; rw [hwE]; exact ofWords_code_length execBase arrE.toList
  have hexecLoad : eExec.prog.CodeLoaded s9.mem := by
    rw [hs9_mem']
    exact codeLoaded_of_mem_eq hExecLoad
      (fun j hj => hfgmb_unch _ (fun hw => hExecApart _ (by
        have hcl := hExecLoad; rw [Arm64.Program.CodeLoaded] at hcl; rw [hExecLen] at hj
        have hfit : execBase.toNat + 64 ≤ 2 ^ 64 := by have := hcl.2.1; rw [hExecLen] at this; exact this
        exact bv_within_base_add hfit hj) (hInStack _ hw)))
      (fun p => (hfgmb_perm0 p).1) (fun p hp => (hfgmb_perm0 p).2 hp)
  have hC1_s9 : (Arm64.Program.ofWords c1Base c1Words.toList).CodeLoaded s9.mem := by
    have hlen1 : (Arm64.Program.ofWords c1Base c1Words.toList).code.length = 24 := ofWords_code_length c1Base c1Words.toList
    rw [hs9_mem']
    exact codeLoaded_of_mem_eq hC1Load
      (fun j hj => hfgmb_unch _ (fun hw => hC1Apart _ (by
        have hcl := hC1Load; rw [Arm64.Program.CodeLoaded] at hcl; rw [hlen1] at hj
        have hfit : c1Base.toNat + 24 ≤ 2 ^ 64 := by have := hcl.2.1; rw [hlen1] at this; exact this
        exact bv_within_base_add hfit hj) (hInStack _ hw)))
      (fun p => (hfgmb_perm0 p).1) (fun p hp => (hfgmb_perm0 p).2 hp)
  have hC2_s9 : (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded s9.mem := by
    have hlen2 := c2_linkedWords_length c2Base c3Base
    rw [hs9_mem']
    exact codeLoaded_of_mem_eq hC2Load
      (fun j hj => hfgmb_unch _ (fun hw => hC2Apart _ (by
        have hcl := hC2Load; rw [Arm64.Program.CodeLoaded] at hcl; rw [hlen2] at hj
        have hfit : c2Base.toNat + 24 ≤ 2 ^ 64 := by have := hcl.2.1; rw [hlen2] at this; exact this
        exact bv_within_base_add hfit hj) (hInStack _ hw)))
      (fun p => (hfgmb_perm0 p).1) (fun p hp => (hfgmb_perm0 p).2 hp)
  have hC3_s9 : (Arm64.Program.ofWords c3Base c3Words.toList).CodeLoaded s9.mem := by
    have hlen3 : (Arm64.Program.ofWords c3Base c3Words.toList).code.length = 24 := ofWords_code_length c3Base c3Words.toList
    rw [hs9_mem']
    exact codeLoaded_of_mem_eq hC3Load
      (fun j hj => hfgmb_unch _ (fun hw => hC3Apart _ (by
        have hcl := hC3Load; rw [Arm64.Program.CodeLoaded] at hcl; rw [hlen3] at hj
        have hfit : c3Base.toNat + 24 ≤ 2 ^ 64 := by have := hcl.2.1; rw [ofWords_code_length] at this; exact this
        exact bv_within_base_add hfit hj) (hInStack _ hw)))
      (fun p => (hfgmb_perm0 p).1) (fun p hp => (hfgmb_perm0 p).2 hp)
  have hexecInStack : ∀ p, stack eExec p → Within (s0.sp.toNat - 128) 128 p := by
    intro p hp; unfold stack at hp; dsimp only [eExec] at hp
    rw [hs9_sp'] at hp
    have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64)] at hp
    have h1 : (2 ^ 64 - 64 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 64 := by omega
    rw [h1] at hp; unfold Within; omega
  have hexecDisjTmp : ∀ p, stack eExec p → ¬Within tmpCred 8 p := by
    intro p hp hw; unfold stack at hp; dsimp only [eExec] at hp; rw [hs9_sp'] at hp
    unfold Within at hw; dsimp only [tmpCred] at hw
    have hlt := s0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64)] at hp
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)] at hw
    have h1 : (2 ^ 64 - 64 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 64 := by omega
    have h2 : (2 ^ 64 - 16 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 16 := by omega
    rw [h1] at hp; rw [h2] at hw; omega
  have hexecAdm : Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.machine.admissible
      eExec s9.mem.read8 execArgs := by
    refine ⟨⟨rfl, rfl, rfl, c1Base, c2Base, c3Base, rfl, hReachE1, hReachE2, hReachC3,
      hC1Name, hC2Name, hC3Name, hC1_s9, hC2_s9, hC3_s9,
      fun p hw hst => hC1Apart p hw (hInStack p (hexecInStack p hst)),
      fun p hw hst => hC2Apart p hw (hInStack p (hexecInStack p hst)),
      fun p hw hst => hC3Apart p hw (hInStack p (hexecInStack p hst))⟩, ?_⟩
    have hcl := hExecLoad; rw [Arm64.Program.CodeLoaded] at hcl
    refine
      { loaded := hexecLoad
        placed := by change execBase.toNat + Lantern.Models.ARM64.lantern_has_execution_withdrawal_credential.bytes0.size ≤ 2 ^ 64; rw [show Lantern.Models.ARM64.lantern_has_execution_withdrawal_credential.bytes0.size = 64 from rfl]; have h2 := hcl.2.1; rw [hExecLen] at h2; exact h2
        running := hs9_run'
        pc := by simpa [eExec] using hs9_pc'
        memory := fun _ => rfl
        argCount := by simp [HasExecutionWithdrawalCredential.argsList]
        argRegs := by
          intro i hi
          match i with
          | 0 => simpa [eExec, execArgs, HasExecutionWithdrawalCredential.argsList, argReg] using hs9_x0
          | 1 => change s9.readReg64 (argReg 1) = addr tmpCred; rw [htmpCred_addr]; exact hs9_x1
          | n + 2 => exfalso; exact Nat.not_lt_of_ge (Nat.le_add_left 2 n) (by simpa [HasExecutionWithdrawalCredential.argsList] using hi)
        argFit := by
          intro x hx
          simp only [execArgs, HasExecutionWithdrawalCredential.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · unfold Fits at hValFit; omega
          · unfold Fits at htmpCred_fit; omega
        spAligned := by
          change s9.sp.toNat % 16 = 0; rw [hs9_sp']
          exact bv_sp_mod16 s0.sp 64 hSpMod (by decide) hSpRoom64
        stackBytes := rfl
        stackRoom := by change 64 ≤ s9.sp.toNat; rw [hs9_sp']; exact bv_sub_ge s0.sp 64 64 hSpRoom
        stackApart := fun p hp =>
          ⟨fun hi => hExecApart p hi (hInStack p (hexecInStack p hp)),
           fun hr => (hadm.stackApart p (hInStack p (hexecInStack p hp))).2.1 (Or.inl hr),
           fun hw => hexecDisjTmp p hp hw⟩
        dataApart := fun p hp hc =>
          hExecApart p (by simpa [image, eExec] using hc) (hInStack p (htmpCred_in128 p hp))
        stackPerm := fun p hp => by
          have hsp := hadm.stackPerm p (hInStack p (hexecInStack p hp))
          rw [hs9_mem']
          refine ⟨canRead_of_perm_mono (fun q => (hfgmb_perm0 q).1) (fun q hq => (hfgmb_perm0 q).2 hq) p 1 hsp.1, ?_⟩
          rw [canWrite_of_perm_eq (fun q => (hfgmb_perm0 q).1)]; exact hsp.2
        readPerm := fun p hp => by
          change Within a.validator 128 p at hp; rw [hs9_mem']
          exact canRead_of_perm_mono (fun q => (hfgmb_perm0 q).1) (fun q hq => (hfgmb_perm0 q).2 hq) p 1 (hadm.readPerm p (Or.inl hp))
        writePerm := fun p hp => by
          change Within tmpCred 8 p at hp
          have hsp := hadm.stackPerm p (hInStack p (htmpCred_in128 p hp))
          rw [hs9_mem']
          refine ⟨canRead_of_perm_mono (fun q => (hfgmb_perm0 q).1) (fun q hq => (hfgmb_perm0 q).2 hq) p 1 hsp.1, ?_⟩
          rw [canWrite_of_perm_eq (fun q => (hfgmb_perm0 q).1)]; exact hsp.2 }
  obtain ⟨⟨fexec, runExec, evsExec, hwExec, rfl⟩, hForallExec⟩ :=
    Lantern.ARM64.lantern_has_execution_withdrawal_credential.equal eExec s9.mem.read8 execArgs hexecEnt hexecAdm
  obtain ⟨hGExec, hRetExec⟩ := hForallExec fexec (project eExec fexec evsExec) ⟨evsExec, hwExec, rfl⟩
  have hs9_spMod : s9.sp.toNat % 16 = 0 := by rw [hs9_sp']; exact bv_sp_mod16 s0.sp 64 hSpMod (by decide) hSpRoom64
  have hs9_spRoom : 64 ≤ s9.sp.toNat := by rw [hs9_sp']; exact bv_sub_ge s0.sp 64 64 hSpRoom
  have hs9_stackPerm : ∀ j < 64,
      s9.mem.canRead (s9.sp - 64#64 + BitVec.ofNat 64 j) 1 = true ∧
      s9.mem.canWrite (s9.sp - 64#64 + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; rw [hs9_sp', hs9_mem', bv_sub_sub_eq s0.sp 64 64]
    refine ⟨canRead_of_perm_mono (fun q => (hfgmb_perm0 q).1) (fun q hq => (hfgmb_perm0 q).2 hq) _ 1 (hStackPerm j (by omega)).1, ?_⟩
    rw [canWrite_of_perm_eq (fun q => (hfgmb_perm0 q).1)]; exact (hStackPerm j (by omega)).2
  have hs9_cr48 : s9.mem.canRead (addr a.validator + 48#64) 1 = true := by
    rw [hs9_mem']; refine canRead_of_perm_mono (fun q => (hfgmb_perm0 q).1) (fun q hq => (hfgmb_perm0 q).2 hq) _ 1 (hadm.readPerm _ ?_)
    left; change Within a.validator 128 _; unfold Within; unfold Fits at hValFit
    rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hs9_cw16 : s9.mem.canWrite (s0.sp - 16#64) 8 = true := by
    rw [hs9_mem', canWrite_of_perm_eq (fun q => (hfgmb_perm0 q).1), ← bv_sub_add_eq s0.sp 64 48 16 rfl]
    exact canWrite8_of_stack (off := 48) hSpRoom64 (by omega) fun j hj => (hStackPerm64 j hj).2
  have hs9_disjVal : ¬Within (s9.sp.toNat - 64) 64 (addr a.validator + 48#64) := by
    intro hw; apply (hadm.stackApart _ (hInStack _ (by
      rw [hs9_sp'] at hw; exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hw (by omega)))).2.1
    left; change Within a.validator 128 _; unfold Within; unfold Fits at hValFit
    rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hs9_disjE : ∀ j < 64, ¬Within (s9.sp.toNat - 64) 64 (execBase + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hExecApart _ (by have hcl := hExecLoad; rw [Arm64.Program.CodeLoaded] at hcl; have hfit : execBase.toNat + 64 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [hExecLen] at this; exact this }; exact bv_within_base_add hfit hj)
    apply hInStack; rw [hs9_sp'] at hw
    exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hw (by omega)
  have hs9_disj1 : ∀ j < 24, ¬Within (s9.sp.toNat - 64) 64 (c1Base + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hC1Apart _ (by have hcl := hC1Load; rw [Arm64.Program.CodeLoaded] at hcl; have hlen1 : (Arm64.Program.ofWords c1Base c1Words.toList).code.length = 24 := ofWords_code_length _ _; have hfit : c1Base.toNat + 24 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [hlen1] at this; exact this }; exact bv_within_base_add hfit hj)
    apply hInStack; rw [hs9_sp'] at hw
    exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hw (by omega)
  have hs9_disj2 : ∀ j < 24, ¬Within (s9.sp.toNat - 64) 64 (c2Base + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hC2Apart _ (by have hcl := hC2Load; rw [Arm64.Program.CodeLoaded] at hcl; have hfit : c2Base.toNat + 24 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [c2_linkedWords_length] at this; exact this }; exact bv_within_base_add hfit hj)
    apply hInStack; rw [hs9_sp'] at hw
    exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hw (by omega)
  have hs9_disj3 : ∀ j < 24, ¬Within (s9.sp.toNat - 64) 64 (c3Base + BitVec.ofNat 64 j) := by
    intro j hj hw; apply hC3Apart _ (by have hcl := hC3Load; rw [Arm64.Program.CodeLoaded] at hcl; have hfit : c3Base.toNat + 24 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [ofWords_code_length] at this; exact this }; exact bv_within_base_add hfit hj)
    apply hInStack; rw [hs9_sp'] at hw
    exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hw (by omega)
  have hs9_disjOS : ∀ p, Within (s9.sp.toNat - 64) 64 p → ¬Within (s0.sp - 16#64).toNat 8 p := by
    intro p hp hw; exact hexecDisjTmp p (by
      unfold stack; dsimp only [eExec]; rw [hs9_sp'] at hp ⊢; unfold Within at hp; have := hs9_spRoom; rw [hs9_sp'] at this; exact ⟨by omega, by omega⟩) (by simpa [tmpCred] using hw)
  have hs9_disjOE : ∀ j < 64, ¬Within (s0.sp - 16#64).toNat 8 (execBase + BitVec.ofNat 64 j) := by
    intro j hj hw; exact hExecApart _ (by have hcl := hExecLoad; rw [Arm64.Program.CodeLoaded] at hcl; have hfit : execBase.toNat + 64 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [hExecLen] at this; exact this }; exact bv_within_base_add hfit hj)
      (hInStack _ (htmpCred_in128 _ (by simpa [tmpCred] using hw)))
  have hs9_disjO1 : ∀ j < 24, ¬Within (s0.sp - 16#64).toNat 8 (c1Base + BitVec.ofNat 64 j) := by
    intro j hj hw; exact hC1Apart _ (by have hcl := hC1Load; rw [Arm64.Program.CodeLoaded] at hcl; have hlen1 : (Arm64.Program.ofWords c1Base c1Words.toList).code.length = 24 := ofWords_code_length _ _; have hfit : c1Base.toNat + 24 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [hlen1] at this; exact this }; exact bv_within_base_add hfit hj)
      (hInStack _ (htmpCred_in128 _ (by simpa [tmpCred] using hw)))
  have hs9_disjO2 : ∀ j < 24, ¬Within (s0.sp - 16#64).toNat 8 (c2Base + BitVec.ofNat 64 j) := by
    intro j hj hw; exact hC2Apart _ (by have hcl := hC2Load; rw [Arm64.Program.CodeLoaded] at hcl; have hfit : c2Base.toNat + 24 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [c2_linkedWords_length] at this; exact this }; exact bv_within_base_add hfit hj)
      (hInStack _ (htmpCred_in128 _ (by simpa [tmpCred] using hw)))
  have hs9_disjO3 : ∀ j < 24, ¬Within (s0.sp - 16#64).toNat 8 (c3Base + BitVec.ofNat 64 j) := by
    intro j hj hw; exact hC3Apart _ (by have hcl := hC3Load; rw [Arm64.Program.CodeLoaded] at hcl; have hfit : c3Base.toNat + 24 ≤ 2 ^ 64 := by { have := hcl.2.1; rw [ofWords_code_length] at this; exact this }; exact bv_within_base_add hfit hj)
      (hInStack _ (htmpCred_in128 _ (by simpa [tmpCred] using hw)))
  obtain ⟨fexec_perm, fexec_low, fexec_len, fexec_tgt, fexec_kb⟩ :=
    exec_trace_info hs9_pc' hReachE1 hReachE2 hReachC3 hexecLoad hC1_s9 hC2_s9 hC3_s9
      hs9_x0 hs9_x1 htmpCred_fit hs9_spMod hs9_spRoom hs9_stackPerm hs9_cr48 hs9_cw16
      hs9_disjVal hs9_disjE hs9_disj1 hs9_disj2 hs9_disj3 hs9_disjOS
      hs9_disjOE hs9_disjO1 hs9_disjO2 hs9_disjO3 hwExec
  have hfexec_run : fexec.status = .Running := hwExec.alive
  have hfexec_pc : fexec.pc = e.base + BitVec.ofNat 64 36 := by
    have hp := hRetExec.1; change fexec.pc = s9.readReg64 (argReg 30) at hp; exact hp.trans hs9_x30'
  have hfexec_sp : fexec.sp = s0.sp - 64#64 := hRetExec.2.1.trans hs9_sp'
  have hfexec_perm0 : ∀ p, fexec.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → fexec.mem.isLazyFree p = false) := by
    intro p; have h1 := fexec_perm p; rw [hs9_mem'] at h1
    exact ⟨h1.1.trans (hfgmb_perm0 p).1, fun hp => h1.2 ((hfgmb_perm0 p).2 hp)⟩
  have hfexec_unch_fgmb : ∀ p, ¬Within (s0.sp - 16#64).toNat 8 p → ¬Within (s0.sp.toNat - 128) 64 p →
      fexec.mem.read8 p = fgmb.mem.read8 p := by
    intro p hnw hnst; rw [← hs9_mem']
    exact hGExec.unchanged p (fun hw => hnw (by change Within tmpCred 8 p at hw; simpa [tmpCred] using hw)) (fun h => h) (fun hw => by
      apply hnst; change stack eExec p at hw; unfold stack at hw; dsimp only [eExec] at hw
      rw [hs9_sp'] at hw
      have hlt := s0.sp.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64)] at hw
      have h1 : (2 ^ 64 - 64 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 64 := by omega
      rw [h1] at hw; unfold Within; omega)
  have hfexec_unch : ∀ p, ¬Within (s0.sp.toNat - 128) 128 p → fexec.mem.read8 p = s0.mem.read8 p := by
    intro p hn128
    exact (hfexec_unch_fgmb p (fun hw => hn128 (htmpCred_in128 p (by simpa [tmpCred] using hw)))
      (fun hw => hn128 (by unfold Within at hw ⊢; omega))).trans (hfgmb_unch p hn128)
  have hfexec_load1 : prog.CodeLoaded fexec.mem := by
    have hlen : prog.code.length = 92 := by dsimp only [prog]; rw [hProg]; exact caller_words1_length e.base gmbBase execBase
    exact codeLoaded_of_mem_eq hLoad1 (fun j hj => by rw [hProgBase]; rw [hlen] at hj; exact hfexec_unch _ (hDisjStack1 j hj))
      (fun p => (hfexec_perm0 p).1) (fun p hp => (hfexec_perm0 p).2 hp)
  have hfexec_stackPerm64 : ∀ j < 64,
      fexec.mem.canRead (s0.sp - 64#64 + BitVec.ofNat 64 j) 1 = true ∧
      fexec.mem.canWrite (s0.sp - 64#64 + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    refine ⟨canRead_of_perm_mono (fun p => (hfexec_perm0 p).1) (fun p hp => (hfexec_perm0 p).2 hp) _ 1 (hStackPerm64 j hj).1, ?_⟩
    rw [canWrite_of_perm_eq (fun p => (hfexec_perm0 p).1)]; exact (hStackPerm64 j hj).2
  have hs9_read_m : ∀ p, ¬stack e p → s9.mem.read8 p = m p := by
    intro p hp; rw [hs9_mem']; exact hfgmb_read_m p hp
  have hs9_eth1_eq : (s9.mem.read8 (addr a.validator + 48#64) == 1#8) =
      HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ := by
    have ha48 : addr a.validator + 48#64 = addr (a.validator + 48) :=
      Mem.addr_add_nat a.validator 48 (by unfold Fits at hValFit; omega)
    rw [ha48, hs9_read_m _ fun hst => (hadm.stackApart _ hst).2.1 (Or.inl (by
      change Within a.validator 128 _; unfold Within; unfold Fits at hValFit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
    rw [HasEth1WithdrawalCredential.hasEth1Bool_eq]; rfl
  have hExecEq : HasExecutionWithdrawalCredential.hasExecutionBool s9.mem.read8 ⟨a.validator, tmpCred⟩ =
      HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ := by
    simp only [HasExecutionWithdrawalCredential.hasExecutionBool_eq]
    rw [hs9_read_m (addr (a.validator + 48)) fun hst => (hadm.stackApart _ hst).2.1 (Or.inl (by
      change Within a.validator 128 _; unfold Within; unfold Fits at hValFit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
  have hfexec_m48 : fexec.mem.read64 (s0.sp - 16#64) =
      if HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ = true then 1#64 else 0#64 := by
    have hu := hGExec.result.2
    change HoldsU64 fexec.mem.read8 tmpCred
      (if HasExecutionWithdrawalCredential.hasExecutionBool s9.mem.read8 ⟨a.validator, tmpCred⟩ then 1 else 0) at hu
    rw [hExecEq] at hu
    have h64 := read64_of_holdsU64 fexec.mem tmpCred _ htmpCred_fit
      (by cases HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ <;> decide) hu
    rw [htmpCred_addr] at h64; rw [h64]
    cases HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ <;> rfl
  have hfexec_unch_slots48 : ∀ p, Within (s0.sp.toNat - 64) 48 p → fexec.mem.read8 p = fgmb.mem.read8 p := by
    intro p hw
    refine hfexec_unch_fgmb p ?_ ?_
    · unfold Within at hw ⊢
      have hlt := s0.sp.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
      have h1 : (2 ^ 64 - 16 + s0.sp.toNat) % 2 ^ 64 = s0.sp.toNat - 16 := by omega
      rw [h1]; omega
    · unfold Within at hw ⊢; omega
  have hfexec_unch_slots40 : ∀ p, Within (s0.sp.toNat - 64) 40 p → fexec.mem.read8 p = s4.mem.read8 p := by
    intro p hw; exact (hfexec_unch_slots48 p (by unfold Within at hw ⊢; omega)).trans (hfgmb_unch_slots p hw)
  have hfexec_m0 : fexec.mem.read64 (s0.sp - 64#64) = s0.readReg64 (.gpr 29#5) := by
    rw [read64_eq_of_read8_eq (fun j hj => hfexec_unch_slots40 _ (bv_within_sub_add_off_sub s0.sp 64 j 40 64 (by omega) (by omega) (by omega) (by omega) (by omega))),
      read64_slot_preserved hSpRoom64 (by omega) (by omega) (by omega) (by omega) (by omega) hs4_unch_s3,
      read64_slot_preserved16 hSpRoom64 (by omega) (by omega) (by omega) (by omega) (by omega) hs3_unch_s1,
      hs1_mem']
    have h8 : ((s0.mem.write64 (s0.sp - 64#64) (s0.readReg64 (.gpr 29#5))).write64 (s0.sp - 56#64)
        (s0.readReg64 (.gpr 30#5))).read64 (s0.sp - 64#64) =
        (s0.mem.write64 (s0.sp - 64#64) (s0.readReg64 (.gpr 29#5))).read64 (s0.sp - 64#64) :=
      read64_eq_of_read8_eq fun j hj => read8_write64_ne_of_forall _ _ _ _ fun k hk =>
        bv_disj_sub_slots s0.sp 64 56 hSpRoom64 (by decide) (by decide) j k hj hk
    rw [h8, read64_write64]
  have hfexec_m8 : fexec.mem.read64 (s0.sp - 56#64) = s0.readReg64 (.gpr 30#5) := by
    rw [read64_eq_of_read8_eq (fun j hj => hfexec_unch_slots40 _ (bv_within_sub_add_off_sub s0.sp 56 j 40 64 (by omega) (by omega) (by omega) (by omega) (by omega))),
      read64_slot_preserved hSpRoom64 (by omega) (by omega) (by omega) (by omega) (by omega) hs4_unch_s3,
      read64_slot_preserved16 hSpRoom64 (by omega) (by omega) (by omega) (by omega) (by omega) hs3_unch_s1,
      hs1_mem', read64_write64]
  have hfexec_m16 : fexec.mem.read64 (s0.sp - 48#64) = addr a.validator := by
    rw [read64_eq_of_read8_eq (fun j hj => hfexec_unch_slots40 _ (bv_within_sub_add_off_sub s0.sp 48 j 40 64 (by omega) (by omega) (by omega) (by omega) (by omega))),
      read64_slot_preserved hSpRoom64 (by omega) (by omega) (by omega) (by omega) (by omega) hs4_unch_s3,
      hs3_mem']
    have h8 : ((s1.mem.write64 (s0.sp - 48#64) (addr a.validator)).write64 (s0.sp - 40#64) (addr a.balance)).read64 (s0.sp - 48#64) =
        (s1.mem.write64 (s0.sp - 48#64) (addr a.validator)).read64 (s0.sp - 48#64) :=
      read64_eq_of_read8_eq fun j hj => read8_write64_ne_of_forall _ _ _ _ fun k hk =>
        bv_disj_sub_slots s0.sp 48 40 (by omega) (by decide) (by decide) j k hj hk
    rw [h8, read64_write64]
  have hfexec_m24 : fexec.mem.read64 (s0.sp - 40#64) = addr a.balance := by
    rw [read64_eq_of_read8_eq (fun j hj => hfexec_unch_slots40 _ (bv_within_sub_add_off_sub s0.sp 40 j 40 64 (by omega) (by omega) (by omega) (by omega) (by omega))),
      read64_slot_preserved hSpRoom64 (by omega) (by omega) (by omega) (by omega) (by omega) hs4_unch_s3,
      hs3_mem', read64_write64]
  have hfexec_m32 : fexec.mem.read64 (s0.sp - 32#64) = addr a.out := by
    rw [read64_eq_of_read8_eq (fun j hj => hfexec_unch_slots40 _ (bv_within_sub_add_off_sub s0.sp 32 j 40 64 (by omega) (by omega) (by omega) (by omega) (by omega))),
      hs4_mem', read64_write64]
  have hfexec_m40 : fexec.mem.read64 (s0.sp - 24#64) =
      BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator) := by
    rw [read64_eq_of_read8_eq (fun j hj => hfexec_unch_slots48 _ (bv_within_sub_add_off_sub s0.sp 24 j 48 64 (by omega) (by omega) (by omega) (by omega) (by omega))),
      hfgmb_m40]
  have hfexec_crEff : fexec.mem.canRead (addr a.validator + 80#64) 8 = true := by
    refine canRead_of_perm_mono (fun p => (hfexec_perm0 p).1) (fun p hp => (hfexec_perm0 p).2 hp) _ 8 ?_
    exact canRead8_of_canRead1 s0.mem (addr a.validator + 80#64) fun j hj => by
      have hw : Within a.validator 128 (addr a.validator + 80#64 + BitVec.ofNat 64 j) := by
        rw [show addr a.validator + 80#64 = addr (a.validator + 80) from by
          apply BitVec.eq_of_toNat_eq; unfold Fits at hValFit
          simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator < 2^64),
            Nat.mod_eq_of_lt (by omega : a.validator + 80 < 2^64)]]
        exact Mem.addr_within_sub hValFit (by omega) hj
      exact hadm.readPerm _ (Or.inl hw)
  have hfexec_crBal : fexec.mem.canRead (addr a.balance) 8 = true := by
    refine canRead_of_perm_mono (fun p => (hfexec_perm0 p).1) (fun p hp => (hfexec_perm0 p).2 hp) _ 8 ?_
    exact canRead8_of_canRead1 s0.mem (addr a.balance) fun j hj =>
      hadm.readPerm _ (Or.inr (by change Within a.balance 8 _; simpa using Mem.addr_within_sub (off := 0) hBalFit (by omega) hj))
  have hfexec_cwOut : fexec.mem.canWrite (addr a.out) 8 = true := by
    rw [canWrite_of_perm_eq (fun p => (hfexec_perm0 p).1)]
    exact canWrite8_of_canWrite1 s0.mem (addr a.out) fun j hj =>
      (hadm.writePerm _ (by change Within a.out 8 _; simpa using Mem.addr_within_sub (off := 0) hOutFit (by omega) hj)).2
  let tailArr : Array Arm64.Instr := #[it0, it1, it2, it3, it4, it5, it6, it7, it8, it9, it10, it11, it12, it13]
  have hfetchTail (idx : Nat) (hi : idx < 14) (mem : Arm64.Memory) (hl : prog.CodeLoaded mem) :
      prog.fetchMem mem (e.base + BitVec.ofNat 64 (36 + 4 * idx)) = some (tailArr[idx]'hi) := by
    have hidx : 9 + idx < 23 := by omega
    have h := hfetch (9 + idx) hidx mem hl
    rw [show 4 * (9 + idx) = 36 + 4 * idx by omega] at h
    rw [h]
    rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | idx
    · exact dec1_9
    · exact dec1_10
    · exact dec1_11
    · exact dec1_12
    · exact dec1_13
    · exact dec1_14
    · exact dec1_15
    · exact dec1_16
    · exact dec1_17
    · exact dec1_18
    · exact dec1_19
    · exact dec1_20
    · exact dec1_21
    · exact dec1_22
    · omega
  obtain ⟨f, evsT, hDwT, hf_run, hf_pc, hf_sp, hf_x0, hf_x29, hf_presT, hf_mem, hf_unchT,
      hf_lowT, hf_lenT, hf_tgtT, hf_kbT⟩ :=
    eval_tail (tailOff := 36) tailArr rfl hfetchTail hfexec_run hfexec_pc hfexec_sp hfexec_load1 hProgBase
      (by change e.prog.code.length = 36 + 56; rw [hProg]; exact caller_words1_length e.base gmbBase execBase)
      hSpMod hSpRoom64 hfexec_stackPerm64 hfexec_m0 hfexec_m8 hfexec_m16 hfexec_m24 hfexec_m32
      hfexec_m40 hfexec_m48 (by cases HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ <;> simp)
      hfexec_crEff hfexec_crBal hfexec_cwOut hOutFit' hDisjOutStackAddr64 hDisjOutCode1
  let evsPost2 := evsExec ++ evsT
  have hDwPost2 : DWalk prog mkEvent 1 s9 f evsPost2 := by
    dsimp only [prog]; rw [hProg]
    dsimp only [prog] at hDwT; rw [hProg] at hDwT
    exact dwalk_compose_call (k := 1) (Nat.le_refl 1) hwExec hDwT
  let evsMid : List Event := [mkEvent i1_6 fgmb, mkEvent i1_7 s7, mkEvent i1_8 s8]
  have dw8 := dwalk_call_step hs8_run' hf8 (by simp [i1_8, isReturn]) (by simp [i1_8, isCall]) hs9 hDwPost2
  have dw7 := dwalk_flat hs7_run' hf7 rfl rfl hs8 dw8
  have hDwPost1 : DWalk prog mkEvent 0 fgmb f (evsMid ++ evsPost2) := dwalk_flat hfgmb_run hf6 rfl rfl hs7 dw7
  have hDwCall1 : DWalk prog mkEvent 1 s6 f (evsGmb ++ (evsMid ++ evsPost2)) := by
    dsimp only [prog]; rw [hProg]
    dsimp only [prog] at hDwPost1; rw [hProg] at hDwPost1
    exact dwalk_compose_call (k := 1) (Nat.le_refl 1) hwGmb hDwPost1
  let evs : List Event :=
    [mkEvent ip0 s0, mkEvent ip1 s1, mkEvent ip2 s2, mkEvent ip3 s3, mkEvent i1_4 s4, mkEvent i1_5 s5] ++
      (evsGmb ++ (evsMid ++ evsPost2))
  have dw5 := dwalk_call_step hs5_run' hf5 (by simp [i1_5, isReturn]) (by simp [i1_5, isCall]) hs6 hDwCall1
  have dw4 := dwalk_flat hs4_run' hf4 rfl rfl hs5 dw5
  have dw3 := dwalk_flat hs3_run' hf3 rfl rfl hs4 dw4
  have dw2 := dwalk_flat hs2_run' hf2 rfl rfl hs3 dw3
  have dw1 := dwalk_flat hs1_run' hf1 rfl rfl hs2 dw2
  have hDw : DWalk e.prog e.mkEvent 0 e.state f evs := by
    dsimp only [prog] at dw1; rw [hMkEv]; exact dwalk_flat hRun hf0 rfl rfl hs1 dw1
  have hRet : Returned e f := by
    refine ⟨hf_pc, hf_sp, fun i hi1 hi2 => ?_, ?_⟩
    · by_cases hi29 : i = 29
      · subst hi29; exact hf_x29
      · have hpT := hf_presT i (by omega) (by omega)
        have h9 : s9.readReg64 (argReg i) = fgmb.readReg64 (argReg i) := by
          have hne : ∀ k : Nat, k = 0 ∨ k = 1 ∨ k = 30 → BitVec.ofNat 5 i ≠ BitVec.ofNat 5 k := by
            intro k hk heq; have hn := congrArg BitVec.toNat heq; simp at hn
            rw [Nat.mod_eq_of_lt (by omega)] at hn; rcases hk with rfl | rfl | rfl <;> omega
          change s9.readReg64 (.gpr (BitVec.ofNat 5 i)) = fgmb.readReg64 (.gpr (BitVec.ofNat 5 i))
          rw [hs9_reg _ (hne 30 (by omega)), hs8_reg _ (hne 1 (by omega)), hs7_reg _ (hne 0 (by omega))]
        have h6 : s6.readReg64 (argReg i) = s0.readReg64 (argReg i) := by
          have hne : ∀ k : Nat, k = 1 ∨ k = 29 ∨ k = 30 → BitVec.ofNat 5 i ≠ BitVec.ofNat 5 k := by
            intro k hk heq; have hn := congrArg BitVec.toNat heq; simp at hn
            rw [Nat.mod_eq_of_lt (by omega)] at hn; rcases hk with rfl | rfl | rfl <;> omega
          change s6.readReg64 (.gpr (BitVec.ofNat 5 i)) = s0.readReg64 (.gpr (BitVec.ofNat 5 i))
          rw [hs6_reg _ (hne 30 (by omega)), hs5_reg _ (hne 1 (by omega)), hs4_reg, hs3_reg,
            hs2_reg _ (by intro heq; have hn := congrArg BitVec.toNat heq; simp at hn; rw [Nat.mod_eq_of_lt (by omega)] at hn; omega), hs1_reg]
        exact hpT.trans ((hRetExec.2.2.1 i hi1 hi2).trans (h9.trans ((hRetGmb.2.2.1 i hi1 hi2).trans h6)))
    · have hpT := hf_presT 18 (by decide) (by decide)
      have h9 : s9.readReg64 (argReg 18) = fgmb.readReg64 (argReg 18) := by
        change s9.readReg64 (.gpr 18#5) = fgmb.readReg64 (.gpr 18#5)
        rw [hs9_reg _ (by decide), hs8_reg _ (by decide), hs7_reg _ (by decide)]
      have h6 : s6.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
        change s6.readReg64 (.gpr 18#5) = s0.readReg64 (.gpr 18#5)
        rw [hs6_reg _ (by decide), hs5_reg _ (by decide), hs4_reg, hs3_reg, hs2_reg _ (by decide), hs1_reg]
      exact hpT.trans (hRetExec.2.2.2.trans (h9.trans (hRetGmb.2.2.2.trans h6)))
  have hOk : (f.readReg64 (argReg 0)).toNat = Status.OK := by
    change (f.readReg64 (.gpr 0#5)).toNat = 0; rw [hf_x0]; rfl
  have hBoolEq :
      ((if HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ = true then 1#64 else 0#64) == 1#64 &&
        decide ((fexec.mem.read64 (addr a.validator + 80#64)).toNat =
          (BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator)).toNat) &&
        decide ((BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator)).toNat <
          (fexec.mem.read64 (addr a.balance)).toNat)) =
      isPartiallyWithdrawableBool m a := by
    rw [isPartiallyWithdrawableBool_eq]
    have hm_exec : ∀ p, ¬stack e p → fexec.mem.read8 p = m p := fun p hp =>
      (hfexec_unch p fun hw => hp (hInStack p hw)).trans (hadm.memory p)
    have hEff : (fexec.mem.read64 (addr a.validator + 80#64)).toNat = u64At m (a.validator + 80) := by
      have ha : addr a.validator + 80#64 = addr (a.validator + 80) :=
        Mem.addr_add_nat a.validator 80 (by unfold Fits at hValFit; omega)
      rw [ha]; exact read64_toNat_eq_u64At_of fexec.mem m (a.validator + 80) fun j hj => hm_exec _ fun hst =>
        (hadm.stackApart _ hst).2.1 (Or.inl (addr_within_add_sub hValFit (by decide) hj))
    have hBal : (fexec.mem.read64 (addr a.balance)).toNat = u64At m a.balance :=
      read64_toNat_eq_u64At_of fexec.mem m a.balance fun j hj => hm_exec _ fun hst =>
        (hadm.stackApart _ hst).2.1 (Or.inr (addr_within_0_sub hBalFit (by decide) hj))
    have hCred : ((if HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ = true then 1#64 else 0#64) == 1#64) =
        credFlag m a := by
      unfold credFlag; simp only [hPost, ↓reduceIte]
      cases HasExecutionWithdrawalCredential.hasExecutionBool m ⟨a.validator, a.out⟩ <;> rfl
    have hMax : (BitVec.ofNat 64 (GetMaxEffectiveBalance.maxEffectiveBalance a.preset m a.validator)).toNat =
        maxEffVal m a := by
      unfold maxEffVal; simp only [hPost, ↓reduceIte, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (GetMaxEffectiveBalance.maxEffectiveBalance_lt a.preset m a.validator)
    rw [hCred, hEff, hBal, hMax]
  have hOut : HoldsU64 f.mem.read8 a.out (if isPartiallyWithdrawableBool m a then 1 else 0) := by
    rw [hf_mem, hBoolEq]
    exact holdsU64_write64_bool fexec.mem a.out (isPartiallyWithdrawableBool m a) hOutFit
  have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p := by
    intro p hnw hnst
    have hnw' : ¬Within (addr a.out).toNat 8 p := fun hw => by
      apply hnw; change Within a.out 8 p; unfold Within at hw ⊢
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)] at hw; exact hw
    exact (hf_unchT p hnw').trans ((hfexec_unch p fun hw => hnst (hInStack p hw)).trans (hadm.memory p))
  let keep := fun p : BitVec 64 => !decide (stack e p) && !decide (image e p)
  have hKeepDrop64 : ∀ p, Within (s0.sp.toNat - 64) 64 p → keep p = false := by
    intro p hp; dsimp only [keep]; simp [hInStack64 p hp]
  have hKeepDrop128 : ∀ p, Within (s0.sp.toNat - 128) 128 p → keep p = false := by
    intro p hp; dsimp only [keep]; simp [hInStack p hp]
  have hKeepDropG : ∀ p, Within (s6.sp.toNat - 48) 48 p → keep p = false := by
    intro p hp; apply hKeepDrop128; rw [hs6_sp'] at hp
    exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hp (by omega)
  have hKeepDropE : ∀ p, Within (s9.sp.toNat - 64) 64 p → keep p = false := by
    intro p hp; apply hKeepDrop128; rw [hs9_sp'] at hp
    exact bv_within_sub_to_big hSpRoom (by omega) (by omega) (by omega) hp (by omega)
  have hKeepPre : ∀ w, keepBytes keep w
      [mkEvent ip0 s0, mkEvent ip1 s1, mkEvent ip2 s2, mkEvent ip3 s3, mkEvent i1_4 s4, mkEvent i1_5 s5] = [] := by
    intro w
    rw [keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
          simp only [mkEvent, ip0, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_cons, List.not_mem_nil, or_false] at hacc
          rcases hacc with rfl | rfl
          · exact filter_stack_drop (n := 64) (a := 64) hKeepDrop64 hSpRoom64 (by omega) (by omega) hsp64_eq rfl
          · exact filter_stack_drop (n := 64) (a := 56) hKeepDrop64 hSpRoom64 (by omega) (by omega)
              (by dsimp only [State.readReg64]; rw [hsp64_eq, bv_sub_add_eq s0.sp 64 8 56 rfl]) rfl),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, ip1, dataAccesses]),
        keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
          simp only [mkEvent, ip2, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_cons, List.not_mem_nil, or_false] at hacc
          rcases hacc with rfl | rfl
          · exact filter_stack_drop (n := 64) (a := 48) hKeepDrop64 hSpRoom64 (by omega) (by omega)
              (by dsimp only [State.readReg64]; rw [hs2_sp', bv_sub_add_eq s0.sp 64 16 48 rfl]) rfl
          · exact filter_stack_drop (n := 64) (a := 40) hKeepDrop64 hSpRoom64 (by omega) (by omega)
              (by dsimp only [State.readReg64]; rw [hs2_sp', bv_sub_add_eq s0.sp 64 16 48 rfl, bv_sub_add_eq s0.sp 48 8 40 rfl]) rfl),
        keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
          simp only [mkEvent, ip3, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
          subst hacc; exact filter_stack_drop (n := 64) (a := 32) hKeepDrop64 hSpRoom64 (by omega) (by omega)
            (by dsimp only [State.readReg64]; rw [hs3_sp', bv_sub_add_eq s0.sp 64 32 32 rfl]) rfl),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, i1_4, dataAccesses]),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, i1_5, dataAccesses]),
        keepBytes_nil]
  have hKeepMid : ∀ w, keepBytes keep w evsMid = [] := by
    intro w; dsimp only [evsMid]
    rw [keepBytes_cons_skip _ _ _ _ (fun acc hacc _ => by
          simp only [mkEvent, i1_6, dataAccesses, evalAddrMode, MemWidth.bytes, List.mem_singleton] at hacc
          subst hacc; exact filter_stack_drop (n := 64) (a := 48) hKeepDrop64 hSpRoom64 (by omega) (by omega)
            (by dsimp only [State.readReg64]; rw [hfgmb_sp, bv_sub_add_eq s0.sp 64 16 48 rfl]) rfl),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, i1_7, dataAccesses]),
        keepBytes_cons_empty _ _ _ _ (by simp [mkEvent, i1_8, dataAccesses]),
        keepBytes_nil]
  have hDropTmpG : keepBytes keep true evsGmb = [] := by
    rw [(fgmb_kb keep hKeepDropG).2, List.filter_eq_nil_iff]
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [hKeepDrop64 _ (bv_within_sub_add_off s0.sp 24 j 64 hSpRoom64 (by omega) (by omega) (by omega))]; decide
  have hDropTmpE : keepBytes keep true evsExec = [] := by
    rw [(fexec_kb keep hKeepDropE).2, List.filter_eq_nil_iff]
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [hKeepDrop64 _ (bv_within_sub_add_off s0.sp 16 j 64 hSpRoom64 (by omega) (by omega) (by omega))]; decide
  have hDataR : dataBytes e false evs =
      ([addr (a.validator + 48)] ++
       (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then [addr (a.validator + 48)]
        else [addr (a.validator + 48), addr (a.validator + 48)]) ++
       (DataAccess.addresses { write := false, address := addr a.validator + 80#64, bytes := 8 }) ++
       (DataAccess.addresses { write := false, address := addr a.balance, bytes := 8 })).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    change keepBytes keep false evs = _
    dsimp only [evs, evsPost2]
    rw [keepBytes_append, keepBytes_append, keepBytes_append, keepBytes_append,
      hKeepPre false, (fgmb_kb keep hKeepDropG).1, hKeepMid false, (fexec_kb keep hKeepDropE).1,
      (hf_kbT keep hKeepDrop64).1, hs9_eth1_eq]
    have ha48 : addr a.validator + 48#64 = addr (a.validator + 48) :=
      Mem.addr_add_nat a.validator 48 (by unfold Fits at hValFit; omega)
    rw [ha48]
    cases hEth : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;>
      simp only [keep, List.filter_append, List.nil_append, List.append_assoc, ite_true, ite_false, Bool.false_eq_true]
  have hDataW : dataBytes e true evs =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    change keepBytes keep true evs = _
    dsimp only [evs, evsPost2]
    rw [keepBytes_append, keepBytes_append, keepBytes_append, keepBytes_append,
      hKeepPre true, hDropTmpG, hKeepMid true, hDropTmpE, (hf_kbT keep hKeepDrop64).2]
    rfl
  have hReadsMem : ∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p := by
    intro p hp; rw [hDataR] at hp
    simp only [List.mem_filter, List.mem_append, DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨((h48a | h48b) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, _⟩
    · simp only [List.mem_singleton] at h48a; subst h48a
      left; left; change Within a.validator 128 _; unfold Within; unfold Fits at hValFit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · left; left; change Within a.validator 128 p
      have hp48 : p = addr (a.validator + 48) := by
        cases hEth : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> simp [hEth] at h48b <;>
          first | exact h48b | (rcases h48b with rfl | rfl <;> rfl)
      subst hp48; unfold Within; unfold Fits at hValFit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · left; left; rw [Mem.addr_add_nat a.validator 80 (by unfold Fits at hValFit; omega)]
      exact Mem.addr_within_sub hValFit (by omega) hj
    · left; right; simpa using Mem.addr_within_sub (off := 0) hBalFit (by omega) hj
  have hWritesMem : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
    intro p hp; rw [hDataW] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    change Within a.out 8 _; simpa using Mem.addr_within_sub (off := 0) hOutFit (by omega) hj
  have hCallsEq : calls e evs =
      (["lantern_get_max_effective_balance",
        "lantern_has_compounding_withdrawal_credential",
        "lantern_is_compounding_withdrawal_credential",
        "lantern_has_execution_withdrawal_credential"] ++
       (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          ["lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential",
           "lantern_has_compounding_withdrawal_credential",
           "lantern_is_compounding_withdrawal_credential"])) := by
    rw [calls_eq_map_targets]
    dsimp only [evs, evsPost2]
    rw [List.filterMap_append, List.filterMap_append, List.filterMap_append, List.filterMap_append,
      fgmb_tgt, fexec_tgt, hf_tgtT, hs9_eth1_eq]
    have htPre : ([mkEvent ip0 s0, mkEvent ip1 s1, mkEvent ip2 s2, mkEvent ip3 s3, mkEvent i1_4 s4,
       mkEvent i1_5 s5]).filterMap Event.target = [gmbBase] := by
      have ht5 : (mkEvent i1_5 s5).target = some gmbBase := by
        simp only [mkEvent, i1_5]
        rw [hs5_pc', show e.base + BitVec.ofNat 64 (4 * 5) = e.base + 20#64 from rfl]
        exact congrArg some (call_target_of_reach _ _ hReachG)
      have ht0 : (mkEvent ip0 s0).target = none := rfl
      have ht1 : (mkEvent ip1 s1).target = none := rfl
      have ht2 : (mkEvent ip2 s2).target = none := rfl
      have ht3 : (mkEvent ip3 s3).target = none := rfl
      have ht4 : (mkEvent i1_4 s4).target = none := rfl
      dsimp only [List.filterMap]
      rw [ht0, ht1, ht2, ht3, ht4, ht5]
    have htMid : evsMid.filterMap Event.target = [execBase] := by
      dsimp only [evsMid]
      have ht8 : (mkEvent i1_8 s8).target = some execBase := by
        simp only [mkEvent, i1_8]
        rw [hs8_pc', show e.base + BitVec.ofNat 64 (4 * 8) = e.base + 32#64 from rfl]
        exact congrArg some (call_target_of_reach _ _ hReachE)
      have ht6 : (mkEvent i1_6 fgmb).target = none := rfl
      have ht7 : (mkEvent i1_7 s7).target = none := rfl
      dsimp only [List.filterMap]
      rw [ht6, ht7, ht8]
    rw [htPre, htMid]
    cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;>
      simp [hGmbName, hExecName, hC1Name, hC2Name, hC3Name]
  have hStackUse : stackUse e evs ≤ 128 := by
    apply stackUse_le_of_all
    intro ev hev; dsimp only [evs, evsPost2] at hev
    rcases List.mem_append.mp hev with hevPre | hevRest
    · rcases List.mem_cons.mp hevPre with rfl | hevPre; · dsimp only [mkEvent]; rw [BitVec.sub_self]; simp
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs1_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs2_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs3_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs4_sp' (by omega) (by decide)
      rcases List.mem_cons.mp hevPre with rfl | hevPre; · exact bv_sub_low_le s0.sp _ 64 128 hs5_sp' (by omega) (by decide)
      cases hevPre
    · rcases List.mem_append.mp hevRest with hevG | hevRest2
      · have hg := fgmb_low ev hevG; rw [hs6_sp'] at hg
        exact bv_sub_frame_le s0.sp ev.low 64 48 128 hg (by omega) (by omega)
      · rcases List.mem_append.mp hevRest2 with hevM | hevRest3
        · dsimp only [evsMid] at hevM
          rcases List.mem_cons.mp hevM with rfl | hevM; · exact bv_sub_low_le s0.sp _ 64 128 hfgmb_sp (by omega) (by decide)
          rcases List.mem_cons.mp hevM with rfl | hevM; · exact bv_sub_low_le s0.sp _ 64 128 hs7_sp' (by omega) (by decide)
          rcases List.mem_cons.mp hevM with rfl | hevM; · exact bv_sub_low_le s0.sp _ 64 128 hs8_sp' (by omega) (by decide)
          cases hevM
        · rcases List.mem_append.mp hevRest3 with hevE | hevT
          · have he := fexec_low ev hevE; rw [hs9_sp'] at he
            exact bv_sub_frame_le s0.sp ev.low 64 64 128 he hSpRoom (by omega)
          · exact Nat.le_trans (hf_lowT ev hevT) (by omega)
  have hLenEq : evs.length = stepBound m a := by
    dsimp only [evs, evsPost2, evsMid, stepBound]
    simp [hPost, fgmb_len, fexec_len, hf_lenT, hs9_eth1_eq]
    cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> rfl
  exact ⟨f, evs, hDw, hRet, hOk, hOut, hUnch, hReadsMem, hWritesMem,
    fun c hc => by
      rw [hCallsEq] at hc
      cases hEth : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;>
        simp [hEth] at hc <;>
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
    hStackUse, Nat.le_of_eq hLenEq, hDataR, hDataW, hCallsEq, hLenEq⟩

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hVM : VariantMatch e a.preset a.fork)
    (hadm : Admissible (argsList a) 128 (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Returned e f ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      HoldsU64 f.mem.read8 a.out (if isPartiallyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p) ∧
      (∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p) ∧
      (∀ p ∈ dataBytes e true evs, spec.writable m a p) ∧
      (∀ c ∈ calls e evs, c ∈ spec.callees) ∧
      stackUse e evs ≤ 128 ∧
      evs.length ≤ stepBound m a ∧
      dataBytes e false evs =
        (if 5 ≤ a.fork.number then
          ([addr (a.validator + 48)] ++
           (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then [addr (a.validator + 48)]
            else [addr (a.validator + 48), addr (a.validator + 48)]) ++
           (DataAccess.addresses { write := false, address := addr a.validator + 80#64, bytes := 8 }) ++
           (DataAccess.addresses { write := false, address := addr a.balance, bytes := 8 }))
        else
          ([addr (a.validator + 48)] ++
           (DataAccess.addresses { write := false, address := addr a.validator + 80#64, bytes := 8 }) ++
           (DataAccess.addresses { write := false, address := addr a.balance, bytes := 8 }))).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      calls e evs =
        (if 5 ≤ a.fork.number then
          (["lantern_get_max_effective_balance",
            "lantern_has_compounding_withdrawal_credential",
            "lantern_is_compounding_withdrawal_credential",
            "lantern_has_execution_withdrawal_credential"] ++
           (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
              ["lantern_has_eth1_withdrawal_credential"]
            else
              ["lantern_has_eth1_withdrawal_credential",
               "lantern_has_compounding_withdrawal_credential",
               "lantern_is_compounding_withdrawal_credential"]))
        else ["lantern_has_eth1_withdrawal_credential"]) ∧
      evs.length = stepBound m a := by
  rcases hVM with ⟨v, hv, _, hfk, hImg⟩
  have hidx := variant_imageIdx hv a.fork hfk
  by_cases h5 : 5 ≤ a.fork.number
  · simp only [h5, ↓reduceIte] at hidx ⊢
    rcases hImg with ⟨hi0, _⟩ | ⟨_, hi1⟩
    · rw [hi0] at hidx; cases hidx
    · exact eval_branch1 e m a hi1 hadm hEnt h5
  · simp only [h5, ↓reduceIte] at hidx ⊢
    rcases hImg with ⟨_, hi0⟩ | ⟨hi1, _⟩
    · exact eval_branch0 e m a hi0 hadm hEnt h5
    · rw [hi1] at hidx; cases hidx

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hEnt hAdm
  rcases hAdm with ⟨⟨_, hAdmBase⟩, hVM⟩
  obtain ⟨f, evs, hw, hRet, hOk, hOut, hUnch, hReads, hWrites, hCalls, hStack, hLen, _, _, _, _⟩ :=
    eval_fn e m a hVM hAdmBase hEnt
  refine ⟨⟨f, project e f evs, evs, hw, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨evs', hw', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw' hw
  refine ⟨?_, hRet⟩
  exact
    { result := ⟨hOk, hOut⟩
      writes := fun p hp => Or.inl (hWrites p hp)
      reads := fun p hp => match hReads p hp with | Or.inl h => Or.inl h | Or.inr h => Or.inr (Or.inl h)
      unchanged := fun p hnw _ hnst => hUnch p hnw hnst
      rollback := fun h => absurd hOk h
      noFailedEffects := fun _ => rfl
      calls := hCalls
      stack := hStack
      steps := hLen
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 he1 he2 hadm1 hadm2 hpub hmemPub hex1 hex2
  change Contract.Env at e1 e2
  rcases hadm1 with ⟨⟨_, hadm1_base⟩, hvm1⟩
  rcases hadm2 with ⟨⟨_, hadm2_base⟩, hvm2⟩
  obtain ⟨f1', evs1, hw1, _, _, _, _, _, _, _, _, _, hAccR1, hAccW1, hCalls1, hLen1⟩ :=
    eval_fn e1 m1 a hvm1 hadm1_base he1
  obtain ⟨f2', evs2, hw2, _, _, _, _, _, _, _, _, _, hAccR2, hAccW2, hCalls2, hLen2⟩ :=
    eval_fn e2 m2 a hvm2 hadm2_base he2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1' hw1
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw2' hw2
  rcases hpub with ⟨hbase, htext, _, hstackB, _, hsp, _⟩
  have hfilt : ∀ (xs : List Lantern.Reference.Address),
      xs.filter (fun p => !decide (stack e1 p) && !decide (image e1 p)) =
      xs.filter (fun p => !decide (stack e2 p) && !decide (image e2 p)) := by
    intro xs
    congr 1; funext p
    have hs : decide (stack e1 p) = decide (stack e2 p) := by
      rw [decide_eq_decide]; simp [stack, hsp, hstackB]
    have hi : decide (image e1 p) = decide (image e2 p) := by
      rw [decide_eq_decide]; simp [image, hbase, htext]
    rw [hs, hi]
  have hm48 : m1 (addr (a.validator + 48)) = m2 (addr (a.validator + 48)) := by
    apply hmemPub
    · left; change Within a.validator 128 (addr (a.validator + 48))
      unfold Within; have := he1.2.2.1; unfold Fits at this
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · intro h; cases h
  have heth_eq : HasEth1WithdrawalCredential.hasEth1Bool m1 ⟨a.validator, a.out⟩ =
      HasEth1WithdrawalCredential.hasEth1Bool m2 ⟨a.validator, a.out⟩ := by
    simp only [HasEth1WithdrawalCredential.hasEth1Bool_eq, hm48]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, hAccR1, hAccR2, heth_eq]
    exact hfilt _
  · simp only [project, hAccW1, hAccW2]
    exact hfilt _
  · simp [project, hCalls1, hCalls2, heth_eq]
  · simp [project, hLen1, hLen2, stepBound, heth_eq]

section Witness

private def wBase : BitVec 64 := 0x1000#64
private def wC1Base : BitVec 64 := 0x2000#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨.mainnet, .capella, 0x200000, 0x200200, 0x200100⟩

private def wArr : Array (BitVec 32) :=
  #[words0[0], words0[1], words0[2], words0[3], words0[4], words0[5], words0[6], words0[7],
    words0[8], words0[9], blWord (callImm (wBase + 40#64) wC1Base),
    words0[11], words0[12], words0[13], words0[14], words0[15], words0[16], words0[17],
    words0[18], words0[19], words0[20], words0[21], words0[22], words0[23], words0[24]]

private def wProg : Arm64.Program := Arm64.Program.ofWords wBase (linkedWords0 wBase wC1Base)
private def wC1Prog : Arm64.Program :=
  Arm64.Program.ofWords wC1Base Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if Within wArgs.validator 128 p then some (some Perm.rw, 0#8)
      else if Within wArgs.balance 8 p then some (some Perm.rw, 0#8)
      else if Within wArgs.out 8 p then some (some Perm.rw, 0#8)
      else if Within (wSp.toNat - 128) 128 p then some (some Perm.rw, 0#8)
      else if Within wC1Base.toNat
          Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size p then
        (mkCodeMem wC1Base wC1Prog).cells p
      else (mkCodeMem wBase wProg).cells p }

private def wState : Arm64.State :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr wArgs.validator)
  let s2 := s1.writeReg64 (argReg 1) (addr wArgs.balance)
  let s3 := s2.writeReg64 (argReg 2) (addr wArgs.out)
  let s4 := s3.writeReg64 (argReg 30) 0x5000#64
  let s5 := s4.writeReg64 .sp wSp
  { s5 with pc := wBase, mem := wMem, status := .Running }

private def wEnv : Contract.Env where
  state := wState
  prog := wProg
  base := wBase
  textBytes := bytes0.size
  calleeName := fun p =>
    if p = wC1Base then "lantern_has_eth1_withdrawal_credential" else ""
  mkEvent := mkEvent
  stackBytes := 128
  entryOffset := 0

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded wBase wArr (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wBase wArr.toList = wProg := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi100 : i < 100 := by
    have hlen : wProg.code.length = 100 := caller_words0_length wBase wC1Base
    rwa [hlen] at hi
  have haddr : (wProg.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    change (wBase + BitVec.ofNat 64 i).toNat = 0x1000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wBase.toNat = 0x1000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.validator 128 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.balance 8 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within wArgs.out 8 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc4 : ¬Within (wSp.toNat - 128) 128 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc5 : ¬Within wC1Base.toNat
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size
      (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x2000 from rfl]; omega
  have hpt := hbaseLoad.2.2 i hi
  have hcell : wMem.cells (wProg.base + BitVec.ofNat 64 i) =
      (mkCodeMem wBase wProg).cells (wProg.base + BitVec.ofNat 64 i) := by
    simp [wMem, hc1, hc2, hc3, hc4, hc5]
  change wMem.read8 (wProg.base + BitVec.ofNat 64 i) = wProg.code[i] ∧
    wMem.perm (wProg.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (wProg.base + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

private theorem wC1Prog_loaded : wC1Prog.CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded wC1Base
    Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0 (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wC1Base
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList = wC1Prog := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi24 : i < 24 := by
    have hlen : wC1Prog.code.length = 24 := by rw [wC1Prog, ofWords_code_length]; rfl
    rwa [hlen] at hi
  have haddr : (wC1Prog.base + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
    change (wC1Base + BitVec.ofNat 64 i).toNat = 0x2000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wC1Base.toNat = 0x2000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.validator 128 (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.balance 8 (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within wArgs.out 8 (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc4 : ¬Within (wSp.toNat - 128) 128 (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc5 : Within wC1Base.toNat
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size
      (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x2000 from rfl, show Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size = 24 from rfl]; exact ⟨by omega, by omega⟩
  have hpt := hbaseLoad.2.2 i hi
  have hcell : wMem.cells (wC1Prog.base + BitVec.ofNat 64 i) =
      (mkCodeMem wC1Base wC1Prog).cells (wC1Prog.base + BitVec.ofNat 64 i) := by
    simp [wMem, hc1, hc2, hc3, hc4, hc5]
  change wMem.read8 (wC1Prog.base + BitVec.ofNat 64 i) = wC1Prog.code[i] ∧
    wMem.perm (wC1Prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (wC1Prog.base + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

private theorem wMem_rw_of_within {p : BitVec 64}
    (h : Within wArgs.validator 128 p ∨ Within wArgs.balance 8 p ∨
      Within wArgs.out 8 p ∨ Within (wSp.toNat - 128) 128 p) :
    wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
  have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
    dsimp only [wMem]
    rcases h with h1 | h2 | h3 | h4
    · simp [h1]
    · have nh1 : ¬Within wArgs.validator 128 p := by unfold Within wArgs at h2 ⊢; dsimp only at h2 ⊢; omega
      simp [nh1, h2]
    · have nh1 : ¬Within wArgs.validator 128 p := by unfold Within wArgs at h3 ⊢; dsimp only at h3 ⊢; omega
      have nh2 : ¬Within wArgs.balance 8 p := by unfold Within wArgs at h3 ⊢; dsimp only at h3 ⊢; omega
      simp [nh1, nh2, h3]
    · have nh1 : ¬Within wArgs.validator 128 p := by
        unfold Within wArgs; unfold Within at h4; dsimp only; rw [show wSp.toNat = 0x400000 from rfl] at h4; omega
      have nh2 : ¬Within wArgs.balance 8 p := by
        unfold Within wArgs; unfold Within at h4; dsimp only; rw [show wSp.toNat = 0x400000 from rfl] at h4; omega
      have nh3 : ¬Within wArgs.out 8 p := by
        unfold Within wArgs; unfold Within at h4; dsimp only; rw [show wSp.toNat = 0x400000 from rfl] at h4; omega
      simp [nh1, nh2, nh3, h4]
  exact ⟨by rw [Arm64.Memory.perm, hcell]; rfl, by rw [Arm64.Memory.isLazyFree, hcell]; rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hwImg0 : HasImage0 wEnv :=
    ⟨rfl, rfl, rfl, wC1Base, rfl, by unfold CallReach callImm; decide, rfl, wC1Prog_loaded, fun p hp hst => by
      unfold stack at hst; rw [show wEnv.stackBytes = 128 from rfl, show wEnv.state.sp.toNat = 0x400000 from rfl] at hst; unfold Within at hp
      rw [show wC1Base.toNat = 0x2000 from rfl,
        show Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size = 24 from rfl] at *; omega⟩
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ⟨⟨⟨none, .mainnet, some .capella, 0⟩, by decide,
      Or.inl ⟨rfl, hwImg0⟩⟩, ?_⟩,
      ⟨⟨none, .mainnet, some .capella, 0⟩, by decide, rfl, rfl, Or.inl ⟨rfl, hwImg0⟩⟩⟩
  · refine ⟨rfl, ?_⟩
    unfold Fits Apart wArgs; decide
  · refine
      { loaded := wProg_loaded
        placed := by simp [wEnv]; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := by
          intro i hi
          match i with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | n + 3 => exfalso; exact Nat.not_lt_of_ge (Nat.le_add_left 3 n) (by simpa [argsList] using hi)
        argFit := by simp [argsList, wArgs]
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          unfold stack at hp; rw [show wEnv.stackBytes = 128 from rfl, show wEnv.state.sp.toNat = 0x400000 from rfl] at hp
          refine ⟨fun hi => ?_, fun hr => ?_, fun hw => ?_⟩
          · unfold image at hi; dsimp only [wEnv] at hi; unfold Within at hi
            rw [show wBase.toNat = 0x1000 from rfl, show bytes0.size = 100 from rfl] at hi; omega
          · rcases hr with h1 | h2 <;> (unfold Within wArgs at *; dsimp only at *; omega)
          · change Within wArgs.out 8 p at hw; unfold Within wArgs at hw; dsimp only at hw; omega
        dataApart := fun p hw hi => by
          unfold image at hi; dsimp only [wEnv] at hi; unfold Within at hi
          change Within wArgs.out 8 p at hw; unfold Within wArgs at hw; dsimp only at hw
          rw [show wBase.toNat = 0x1000 from rfl, show bytes0.size = 100 from rfl] at hi; omega
        stackPerm := fun p hp => by
          unfold stack at hp
          rw [show wEnv.stackBytes = 128 from rfl, show wEnv.state.sp = wSp from rfl] at hp
          have hmemRw := wMem_rw_of_within (p := p) (Or.inr (Or.inr (Or.inr hp)))
          change wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true
          simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, hmemRw.1, hmemRw.2]; exact ⟨rfl, rfl⟩
        readPerm := fun p hr => by
          have hmemRw := wMem_rw_of_within (p := p) (match hr with | Or.inl h => Or.inl h | Or.inr h => Or.inr (Or.inl h))
          change wMem.canRead p 1 = true
          simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, hmemRw.1, hmemRw.2]; rfl
        writePerm := fun p hw => by
          have hmemRw := wMem_rw_of_within (p := p) (Or.inr (Or.inr (Or.inl hw)))
          change wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true
          simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, hmemRw.1, hmemRw.2]; exact ⟨rfl, rfl⟩ }

end Witness

end Lantern.Proofs.ARM64.lantern_is_partially_withdrawable_validator

namespace Lantern.ARM64.lantern_is_partially_withdrawable_validator

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsPartiallyWithdrawableValidator.Args :=
  Lantern.Proofs.ARM64.lantern_is_partially_withdrawable_validator.machine

abbrev stepBound : Lantern.Reference.Memory →
    Lantern.Reference.IsPartiallyWithdrawableValidator.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_is_partially_withdrawable_validator.stepBound

abbrev equal :
    Lantern.Reference.IsPartiallyWithdrawableValidator.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_partially_withdrawable_validator.equal

abbrev publicTrace :
    Lantern.Reference.IsPartiallyWithdrawableValidator.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_partially_withdrawable_validator.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.IsPartiallyWithdrawableValidator.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_partially_withdrawable_validator.nonVacuity

end Lantern.ARM64.lantern_is_partially_withdrawable_validator
