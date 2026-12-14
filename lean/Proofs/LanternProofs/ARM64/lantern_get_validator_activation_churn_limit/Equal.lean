import LanternReference.GetValidatorChurnLimit
import LanternReference.GetValidatorActivationChurnLimit
import LanternModels.ARM64.lantern_get_validator_churn_limitImage
import LanternModels.ARM64.lantern_get_validator_activation_churn_limitImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_get_validator_churn_limit.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_get_validator_activation_churn_limit`.

Composes the pre-verified `Lantern.ARM64.lantern_get_validator_churn_limit`
contract across the single `bl` call at `+0x10` (`words0[4]`), then compares
the result against `config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT` (`+168`)
with `cmp x9, x10; csel x9, x9, x10, ls`, stores to `*out`, and returns `0`.
-/
namespace Lantern.Proofs.ARM64.lantern_get_validator_activation_churn_limit

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_validator_activation_churn_limit
open Lantern.Reference
open Lantern.Reference.GetValidatorActivationChurnLimit
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetValidatorActivationChurnLimit.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetValidatorActivationChurnLimit.argsList a

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  14 + Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.stepBound m (toChurnArgs a)

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def callImm (pc target : BitVec 64) : BitVec 26 :=
  ((target - pc) >>> 2).extractLsb' 0 26

def blWord (imm : BitVec 26) : BitVec 32 :=
  0b100101#6 ++ imm

def CallReach (pc target : BitVec 64) : Prop :=
  pc + ((callImm pc target).signExtend 64 <<< 2) = target

def linkedWords (base cBase : BitVec 64) : List (BitVec 32) :=
  [words0[0], words0[1], words0[2], words0[3],
   blWord (callImm (base + 16#64) cBase),
   words0[5], words0[6], words0[7], words0[8], words0[9],
   words0[10], words0[11], words0[12], words0[13]]

private def linkedArr (base cBase : BitVec 64) : Array (BitVec 32) :=
  (linkedWords base cBase).toArray

def fixEnv (e : Contract.Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  ∃ cBase : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords e.base cBase) ∧
    CallReach (e.base + 16#64) cBase ∧
    e.calleeName cBase = "lantern_get_validator_churn_limit" ∧
    (Arm64.Program.ofWords cBase
      (Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.presetWords p).toList).CodeLoaded e.state.mem ∧
    (∀ q, Within cBase.toNat
      (4 * (Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.presetWords p).size) q →
      ¬stack e q)

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ### Decoded Caller Instructions -/

@[reducible] private def i0  : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
@[reducible] private def i1  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
@[reducible] private def i2  : Arm64.Instr := .stp .W64 (.gpr 1#5) (.gpr 2#5) (.Offset .sp 16#64)
@[reducible] private def i3  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 2#5) .sp 32#12 false
@[reducible] private def i5  : Arm64.Instr := .ldp .W64 false (.gpr 1#5) (.gpr 2#5) (.Offset .sp 16#64)
@[reducible] private def i6  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset .sp 32#64)
@[reducible] private def i7  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 1#5) 168#64)
@[reducible] private def i8  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 10#5) .LSL 0
@[reducible] private def i9  : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .CC
@[reducible] private def i10 : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 2#5) 0#64)
@[reducible] private def i11 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def i12 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
@[reducible] private def i13 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : decode words0[0]  = some i0  := by decide
private theorem dec1  : decode words0[1]  = some i1  := by decide
private theorem dec2  : decode words0[2]  = some i2  := by decide
private theorem dec3  : decode words0[3]  = some i3  := by decide
private theorem dec5  : decode words0[5]  = some i5  := by decide
private theorem dec6  : decode words0[6]  = some i6  := by decide
private theorem dec7  : decode words0[7]  = some i7  := by decide
private theorem dec8  : decode words0[8]  = some i8  := by decide
private theorem dec9  : decode words0[9]  = some i9  := by decide
private theorem dec10 : decode words0[10] = some i10 := by decide
private theorem dec11 : decode words0[11] = some i11 := by decide
private theorem dec12 : decode words0[12] = some i12 := by decide
private theorem dec13 : decode words0[13] = some i13 := by decide

/-! ### Bitvector, Memory, Decode & Composition Helpers -/

private theorem bv64_sub48_add8 (sp : BitVec 64) : sp - 48#64 + 8#64 = sp - 40#64 := by bv_omega
private theorem bv64_sub48_add16 (sp : BitVec 64) : sp - 48#64 + 16#64 = sp - 32#64 := by bv_omega
private theorem bv64_sub32_add8 (sp : BitVec 64) : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
private theorem bv64_sub48_add32 (sp : BitVec 64) : sp - 48#64 + 32#64 = sp - 16#64 := by bv_omega
private theorem bv64_sub48_add48 (sp : BitVec 64) : sp - 48#64 + 48#64 = sp := by bv_omega
private theorem bv64_sub48_toNat (sp : BitVec 64) (h : 48 ≤ sp.toNat) :
    (sp - 48#64).toNat = sp.toNat - 48 := by bv_omega
private theorem bv64_sub16_toNat (sp : BitVec 64) (h : 48 ≤ sp.toNat) :
    (sp - 16#64).toNat = sp.toNat - 16 := by bv_omega
private theorem bv64_sub_toNat (sp : BitVec 64) (n : Nat) (hn : n ≤ 48) (h : 48 ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 n).toNat = sp.toNat - n := by bv_omega

private theorem bv64_sub_add_j (x : BitVec 64) (a b c j : Nat) (h : b + c = a) :
    x - BitVec.ofNat 64 b + BitVec.ofNat 64 j = x - BitVec.ofNat 64 a + BitVec.ofNat 64 (c + j) := by
  have h1 : BitVec.ofNat 64 (c + j) = BitVec.ofNat 64 c + BitVec.ofNat 64 j := by bv_omega
  have h2 : x - BitVec.ofNat 64 a + BitVec.ofNat 64 c = x - BitVec.ofNat 64 b := by
    subst h; simp [BitVec.ofNat_add]; bv_omega
  rw [h1, ← BitVec.add_assoc, h2]

private theorem bv64_sub48_add_j_toNat (sp : BitVec 64) (h : 48 ≤ sp.toNat) (j : Nat) (hj : j < 48) :
    (sp - 48#64 + BitVec.ofNat 64 j).toNat = sp.toNat - 48 + j := by bv_omega

private theorem bv64_sub48_sub_self (sp : BitVec 64) : (sp - (sp - 48#64)).toNat = 48 := by bv_omega
private theorem bv64_sub_self (sp : BitVec 64) : (sp - sp).toNat = 0 := by bv_omega

private theorem bv64_add_add (base a b c : BitVec 64) (h : a + b = c) :
    base + a + b = base + c := by
  rw [BitVec.add_assoc, h]

private theorem bv64_sub48_aligned (sp : BitVec 64) (h48 : 48 ≤ sp.toNat) (hal : sp.toNat % 16 = 0) :
    ((sp - 48#64) &&& 15#64 == 0#64) = true := by
  apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, bv64_sub48_toNat sp h48]
  change (sp.toNat - 48) % 16 = 0
  omega

private theorem bv64_sub16_aligned8 (sp : BitVec 64) (h48 : 48 ≤ sp.toNat) (hal : sp.toNat % 16 = 0) :
    (sp - 16#64).toNat % 8 = 0 := by
  rw [bv64_sub16_toNat sp h48]; omega

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem pc_step (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (4 * i) + 4#64 = base + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc]
  apply congrArg (base + ·)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem pc_jump (base : BitVec 64) (lb j : Nat) :
    base + BitVec.ofNat 64 (4 * lb) + BitVec.ofNat 64 (4 * j) =
      base + BitVec.ofNat 64 (4 * (lb + j)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem pc_loop_back (base : BitVec 64) (lb : Nat) (_hlb : lb ≤ 10) :
    base + BitVec.ofNat 64 (4 * (lb + 8)) + 0xffffffffffffffe0#64 =
      base + BitVec.ofNat 64 (4 * lb) := by
  have h1 : BitVec.ofNat 64 (4 * (lb + 8)) = BitVec.ofNat 64 (4 * lb) + 32#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have h2 : (32#64 : BitVec 64) + 0xffffffffffffffe0#64 = 0#64 := by decide
  rw [BitVec.add_assoc, h1, BitVec.add_assoc, h2, BitVec.add_zero]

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

private theorem churn_mkEv_eq_mkEvent {i : Arm64.Instr} {s : Arm64.State} (hnc : isCall i = false) :
    Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv i s = mkEvent i s := by
  cases i <;> simp [isCall] at hnc <;> rfl

private theorem dwalk_dual_last {P : Arm64.Program}
    {s f : Arm64.State} {i : Arm64.Instr}
    (hrun : s.status = .Running) (hfetch : P.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = true) (hf : f = P.evalInst i s)
    (halive : f.status = .Running) (hnc : isCall i = false) :
    DWalk P Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv 0 s f
      [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv i s] ∧
    DWalk P mkEvent 0 s f [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv i s] := by
  subst hf
  have hmkeq : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv i s = mkEvent i s :=
    churn_mkEv_eq_mkEvent hnc
  exact ⟨.last hrun hfetch hret halive, hmkeq ▸ .last hrun hfetch hret halive⟩

private theorem dwalk_dual_step {P : Arm64.Program}
    {s t f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : P.fetchMem s.mem s.pc = some i)
    (hnr : isReturn i = false) (hnc : isCall i = false)
    (ht : t = P.evalInst i s)
    (hrest : DWalk P Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv 0 t f evs ∧
      DWalk P mkEvent 0 t f evs) :
    DWalk P Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv 0 s f
      (Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv i s :: evs) ∧
    DWalk P mkEvent 0 s f (Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv i s :: evs) := by
  subst ht
  have hmkeq : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv i s = mkEvent i s :=
    churn_mkEv_eq_mkEvent hnc
  exact ⟨dwalk_flat_step hrun hfetch hnr hnc hrest.1,
    hmkeq ▸ dwalk_flat_step hrun hfetch hnr hnc hrest.2⟩

private theorem dwalk_flat_step_state {P : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s t f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : P.fetchMem s.mem s.pc = some i)
    (hnr : isReturn i = false) (hnc : isCall i = false)
    (ht : t = P.evalInst i s) (hrest : DWalk P mkEv 0 t f evs) :
    DWalk P mkEv 0 s f (mkEv i s :: evs) :=
  dwalk_flat_step hrun hfetch hnr hnc (ht ▸ hrest)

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
    (hcl : prog.CodeLoaded m1)
    (hread : ∀ i < prog.code.length, m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i))
    (hperm : ∀ p, m2.perm p = m1.perm p)
    (hlazy : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  unfold Arm64.Program.CodeLoaded at hcl ⊢
  rcases hcl with ⟨hb, hn, hbytes⟩
  refine ⟨hb, hn, fun i hi => ?_⟩
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨(hread i hi).trans hr, (hperm _).trans hp, hlazy _ hl⟩

private theorem read8_write64_ne_of_forall (m : Arm64.Memory) (a v p : BitVec 64)
    (hne : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 p = m.read8 p := by
  rw [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (hne 7 (by omega)),
      read8_write8_ne _ _ (hne 6 (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega)),
      read8_write8_ne _ _ (hne 4 (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega)),
      read8_write8_ne _ _ (hne 2 (by omega)),
      read8_write8_ne _ _ (hne 1 (by omega)),
      read8_write8_ne _ _ (hne 0 (by omega))]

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

private theorem u64At_eq_of_agree {m1 m2 : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a := by
  simp only [u64At, readLE, byteAt]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem read8_write64_byte_bv (m : Arm64.Memory) (a v : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hne : ∀ k < 8, k ≠ j → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k := by
    intro k hk hkj heq; apply hkj; bv_omega
  simp only [Arm64.Memory.write64]
  have h07 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h07 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega)), read8_write8_ne _ _ (hne 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega) (by omega)), read8_write8_ne _ _ (hne 2 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 1 (by omega) (by omega))]
    simpa [BitVec.add_zero] using read8_write8_eq (m) a (v.extractLsb' 0 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega)), read8_write8_ne _ _ (hne 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega) (by omega)), read8_write8_ne _ _ (hne 2 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 1#64) (v.extractLsb' 8 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega)), read8_write8_ne _ _ (hne 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 2#64) (v.extractLsb' 16 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega)), read8_write8_ne _ _ (hne 4 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 3#64) (v.extractLsb' 24 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 4#64) (v.extractLsb' 32 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 5#64) (v.extractLsb' 40 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 6#64) (v.extractLsb' 48 8)
  · exact read8_write8_eq _ (a + 7#64) (v.extractLsb' 56 8)

private theorem read64_write64 (m : Arm64.Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64
  dsimp only
  have hb (j : Nat) (hj : j < 8) := read8_write64_byte_bv m a v j hj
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

private theorem holdsU64_write64 (m : Arm64.Memory) (a v : Nat) (hfit : Fits a 8) (hv : v < 2 ^ 64) :
    HoldsU64 (m.write64 (addr a) (BitVec.ofNat 64 v)).read8 a v := by
  refine ⟨hv, ?_⟩
  rw [readLE_write64 m a (BitVec.ofNat 64 v) hfit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

private theorem bv64_sub_off_add_j_toNat (sp : BitVec 64) (h48 : 48 ≤ sp.toNat)
    (off : Nat) (ho8 : 8 ≤ off) (hoff : off ≤ 48) (j : Nat) (hj : j < 8) :
    (sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = sp.toNat - off + j := by
  bv_omega

private theorem bv64_sub_slot_disj (sp : BitVec 64) (h48 : 48 ≤ sp.toNat)
    (off1 off2 : Nat) (ho1_8 : 8 ≤ off1) (ho1 : off1 ≤ 48) (ho2_8 : 8 ≤ off2) (ho2 : off2 ≤ 48)
    (hapart : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    ∀ j < 8, ∀ k < 8,
      sp - BitVec.ofNat 64 off1 + BitVec.ofNat 64 j ≠ sp - BitVec.ofNat 64 off2 + BitVec.ofNat 64 k := by
  intro j hj k hk heq
  have ht := congrArg BitVec.toNat heq
  rw [bv64_sub_off_add_j_toNat sp h48 off1 ho1_8 ho1 j hj,
    bv64_sub_off_add_j_toNat sp h48 off2 ho2_8 ho2 k hk] at ht
  omega

private theorem bv64_succ_sub_one (n : Nat) (_hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 n := by
  bv_omega

private theorem bv64_add_128_eq (base : Nat) :
    BitVec.ofNat 64 base + (0x80#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (base + 128) := by
  bv_omega

private theorem within_of_add {a : Nat} (hfit : Fits a 8) {k : Nat} (hk : k < 8) :
    Within a 8 (addr a + BitVec.ofNat 64 k) := by
  unfold Fits at hfit
  rw [addr_add_nat a k (by omega)]
  unfold Within
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a + k < 2 ^ 64)]
  omega

private theorem read64_write64_disjoint (m : Arm64.Memory) (a b v : BitVec 64)
    (hdisj : ∀ j < 8, ∀ k < 8, a + BitVec.ofNat 64 j ≠ b + BitVec.ofNat 64 k) :
    (m.write64 b v).read64 a = m.read64 a := by
  unfold Arm64.Memory.read64; dsimp only
  have h0 : (m.write64 b v).read8 (a + 0#64) = m.read8 (a + 0#64) :=
    read8_write64_ne_of_forall m b v (a + 0#64) (fun k hk => hdisj 0 (by omega) k hk)
  rw [h0,
    read8_write64_ne_of_forall m b v (a + 1#64) (fun k hk => hdisj 1 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 2#64) (fun k hk => hdisj 2 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 3#64) (fun k hk => hdisj 3 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 4#64) (fun k hk => hdisj 4 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 5#64) (fun k hk => hdisj 5 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 6#64) (fun k hk => hdisj 6 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 7#64) (fun k hk => hdisj 7 (by omega) k hk)]

private theorem callerLinkedArr_size (base cBase : BitVec 64) :
    (linkedArr base cBase).size = 14 := rfl

private theorem caller_fetchAt {e : Contract.Env} {cBase : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base cBase))
    (k : Fin 14) (mem : Arm64.Memory)
    (hloadM : (Arm64.Program.ofWords e.base (linkedWords e.base cBase)).CodeLoaded mem)
    (inst : Arm64.Instr)
    (hdec : Arm64.decode ((linkedArr e.base cBase)[k.val]'(by rw [callerLinkedArr_size]; exact k.isLt)) = some inst) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k.val)) = some inst := by
  have hwords : linkedWords e.base cBase = (linkedArr e.base cBase).toList := rfl
  have hlt : k.val < (linkedArr e.base cBase).size := by
    rw [callerLinkedArr_size]; exact k.isLt
  rw [hProg, ← hdec]
  exact fetch_word_at e.base (linkedArr e.base cBase) mem (hwords ▸ hloadM) ⟨k.val, hlt⟩

private theorem apart_of_not_both_within {a n b k : Nat}
    (ha : Fits a n) (hb : Fits b k) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ p, Within a n p → ¬Within b k p) : Apart a n b k := by
  by_cases hap : a + n ≤ b ∨ b + k ≤ a
  · exact hap
  · exfalso
    have hlt1 : b < a + n := by omega
    have hlt2 : a < b + k := by omega
    have hlt_a : a < 2 ^ 64 := by unfold Fits at ha; omega
    have hlt_b : b < 2 ^ 64 := by unfold Fits at hb; omega
    by_cases hle : a ≤ b
    · apply h (addr b)
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_b]; omega
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_b]; omega
    · apply h (addr a)
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_a]; omega
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_a]; omega

private theorem apart_zero_of_mod8 {a b : Nat} (ha : a % 8 = 0) (hb : b % 8 = 0) :
    Apart a 8 b 0 := by
  unfold Apart; omega

/-! ### Step Lemmas -/

private theorem step_movz (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) (sh : Nat) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 sh) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = imm16.zeroExtend 64 <<< sh ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 sh) s =
      (s.writeReg64 (.gpr rd) (imm16.zeroExtend 64 <<< sh)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_movk (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) (sh : Nat) (v : BitVec 64)
    (hcur : s.readReg64 (.gpr rd) = v) :
    let s' := prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm16 sh) s
    let mask := ~~~((BitVec.ofNat 64 0xFFFF) <<< sh)
    let nv := (v &&& mask) ||| (imm16.zeroExtend 64 <<< sh)
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = nv ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm16 sh) s =
      (s.writeReg64 (.gpr rd)
        ((v &&& ~~~((BitVec.ofNat 64 0xFFFF) <<< sh)) ||| (imm16.zeroExtend 64 <<< sh))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.readReg, Arm64.State.writeReg, hcur]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (hrt : rt ≠ 31#5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
      hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ldr_sp (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (hrt : rt ≠ 31#5) (off ea : BitVec 64)
    (hspA : checkAddrSPAligned s (.Offset .sp off) = true)
    (hea : s.sp + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset .sp off) = (ea, none) := by
    dsimp only [evalAddrMode, State.readReg64]; rw [hea]
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, hspA, hmode,
      MemWidth.bytes, Arm64.Memory.readSized, hcan, Bool.not_true, Bool.false_eq_true,
      ite_false, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ldr_reg (prog : Arm64.Program) (s : Arm64.State)
    (rt rn rm : BitVec 5) (hrt : rt ≠ 31#5) (ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0) = (ea, none) := by
    dsimp only [evalAddrMode, extendVal]; rw [BitVec.shiftLeft_zero, hea]
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
      hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ubfm_lsr (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (immr : Nat) :
    let s' := prog.evalInst (.bitfield .W64 .UBFM (.gpr rd) (.gpr rn) immr 63) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) >>> (immr % 64) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hbit : evalBitfield .W64 .UBFM (s.readReg .W64 (.gpr rd)) (s.readReg .W64 (.gpr rn)) immr 63 =
      s.readReg64 (.gpr rn) >>> (immr % 64) := by
    simp only [evalBitfield]
    have h1 : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
    rw [h1]; simp [Arm64.State.readReg]
  have heq : prog.evalInst (.bitfield .W64 .UBFM (.gpr rd) (.gpr rn) immr 63) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) >>> (immr % 64))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execBitfield, hbit, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_add_shift (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) (sh : Nat) :
    let s' := prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL sh) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + (s.readReg64 (.gpr rm) <<< (sh % 64)) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL sh) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + (s.readReg64 (.gpr rm) <<< (sh % 64)))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Bool.false_eq_true, ite_false, addWithCarry64_false_res,
      Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_add_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (imm12 : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + imm12.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm12 false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + imm12.zeroExtend 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_sub_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (imm12 : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - imm12.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsub : (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(imm12.zeroExtend 64)) true).1 =
      s.readReg64 (.gpr rn) - imm12.zeroExtend 64 := by
    unfold AddWithCarry64
    dsimp only
    apply BitVec.eq_of_toNat_eq
    have hx := (s.readReg64 (.gpr rn)).isLt
    have hy := (imm12.zeroExtend 64).isLt
    have hnot : (~~~(imm12.zeroExtend 64)).toNat = 2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat := BitVec.toNat_not
    have hy65 : ((~~~(imm12.zeroExtend 64)).setWidth 65).toNat =
        2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat := by
      rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
    have hx65 : ((s.readReg64 (.gpr rn)).setWidth 65).toNat = (s.readReg64 (.gpr rn)).toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hlt1 : 2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat + (s.readReg64 (.gpr rn)).toNat < 2 ^ 65 := by omega
    have hlt2 : 1 + (2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat + (s.readReg64 (.gpr rn)).toNat) < 2 ^ 65 := by omega
    rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, hy65, hx65,
      show (if true = true then 1#65 else 0#65).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, BitVec.toNat_sub]
    by_cases hle : (imm12.zeroExtend 64).toNat ≤ (s.readReg64 (.gpr rn)).toNat
    · have hlt_diff : (s.readReg64 (.gpr rn)).toNat - (imm12.zeroExtend 64).toNat < 2 ^ 64 := by omega
      have h1 : (1 + (2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat + (s.readReg64 (.gpr rn)).toNat)) =
          2 ^ 64 + ((s.readReg64 (.gpr rn)).toNat - (imm12.zeroExtend 64).toNat) := by omega
      have h2 : (2 ^ 64 - (imm12.zeroExtend 64).toNat + (s.readReg64 (.gpr rn)).toNat) =
          2 ^ 64 + ((s.readReg64 (.gpr rn)).toNat - (imm12.zeroExtend 64).toNat) := by omega
      rw [h1, h2, Nat.add_mod, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt hlt_diff, Nat.mod_eq_of_lt hlt_diff]
    · have h1 : (1 + (2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat + (s.readReg64 (.gpr rn)).toNat)) =
          2 ^ 64 - (imm12.zeroExtend 64).toNat + (s.readReg64 (.gpr rn)).toNat := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
  have heq : prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm12 false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - imm12.zeroExtend 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, ite_true, Arm64.State.readReg, Arm64.State.writeReg]
    rw [hsub]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem subs64_c_eq (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  dsimp only [AddWithCarry64, ↓reduceIte]
  simp only [BitVec.msb_eq_toNat, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_not, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65)]
  have hlt1 : 2 ^ 64 - 1 - y.toNat + x.toNat < 2 ^ 65 := by omega
  have hlt2 : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65 := by omega
  simp only [Nat.mod_eq_of_lt hlt1]
  change decide ((1 + (2 ^ 64 - 1 - y.toNat + x.toNat)) % 2 ^ 65 ≥ 2 ^ 64) = _
  simp only [Nat.mod_eq_of_lt hlt2]
  by_cases hle : y.toNat ≤ x.toNat <;> simp [hle] <;> omega

private theorem subs64_z_eq (x y : BitVec 64) :
    ((AddWithCarry64 x (~~~y) true).1 == 0#64) = decide (x.toNat = y.toNat) := by
  dsimp only [AddWithCarry64, ↓reduceIte]
  have hval : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_sub,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65)]
    have h1 : (1#65 : BitVec 65).toNat = 1 := rfl
    rw [h1]
    omega
  change ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 == 0#64) = _
  rw [hval]
  by_cases heq : x = y
  · subst heq; simp
  · have hne : x - y ≠ 0#64 := fun h => heq (by
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      simp [BitVec.toNat_sub] at ht
      omega)
    have hnat : x.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
    simp [hne, hnat]

private theorem cmp_hi_flag (x y : BitVec 64) :
    ((AddWithCarry64 x (~~~y) true).2.c && !((AddWithCarry64 x (~~~y) true).1 == 0#64)) =
      decide (y.toNat < x.toNat) := by
  rw [subs64_c_eq, subs64_z_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem step_cmp (prog : Arm64.Program) (s : Arm64.State) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (s'.pstate.c && !s'.pstate.z) = decide ((s.readReg64 (.gpr rm)).toNat < (s.readReg64 (.gpr rn)).toNat) ∧
    ConditionHolds .CC s'.pstate = decide ((s.readReg64 (.gpr rn)).toNat < (s.readReg64 (.gpr rm)).toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, ite_true,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · change ((AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2.c &&
      !((AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2.z)) = _
    exact cmp_hi_flag (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm))
  · simp only [ConditionHolds, Arm64.State.advancePC, Arm64.State.setPState]
    rw [subs64_c_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega

private theorem step_csel_cc (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .CC) s
    let res := if ConditionHolds .CC s.pstate then s.readReg64 (.gpr rn) else s.readReg64 (.gpr rm)
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = res ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .CC) s =
      (s.writeReg64 (.gpr rd)
        (if ConditionHolds .CC s.pstate then s.readReg64 (.gpr rn) else s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect,
      Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_ccmp_ls_reg (prog : Arm64.Program) (s : Arm64.State)
    (rn rm : BitVec 5) :
    let s' := prog.evalInst (.condCompareReg .W64 true (.gpr rn) (.gpr rm) 0x2#4 .LS) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondCompare]
  refine ⟨by split <;> rfl, by split <;> rfl, by split <;> rfl, by split <;> rfl,
    fun _ => by split <;> rfl⟩

private theorem step_cinc_lo_same (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (_hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.condSelect .W64 .CSINC (.gpr rd) (.gpr rd) (.gpr rd) .CS) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.condSelect .W64 .CSINC (.gpr rd) (.gpr rd) (.gpr rd) .CS) s =
      (s.writeReg64 (.gpr rd)
        (if !(ConditionHolds .CS s.pstate) then s.readReg64 (.gpr rd) + 1#64 else s.readReg64 (.gpr rd))).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc execCondSelect
    simp [ConditionHolds, Arm64.State.writeReg, Arm64.State.readReg]
    by_cases hc : s.pstate.c <;> simp [hc]
  rw [heval]
  exact ⟨rfl, rfl, rfl, rfl, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩

private theorem step_udiv (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (_hrd : rd ≠ 31#5) (hrm : s.readReg64 (.gpr rm) ≠ 0#64) :
    let s' := prog.evalInst (.dataProc2 .W64 .UDIV (.gpr rd) (.gpr rn) (.gpr rm)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hne : (s.readReg64 (.gpr rm) == 0#64) = false := beq_eq_false_iff_ne.mpr hrm
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc2,
    Arm64.State.readReg, Arm64.State.writeReg, hne, Bool.false_eq_true, ↓reduceIte,
    Arm64.State.advancePC]
  exact ⟨rfl, rfl, rfl, rfl, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩

private theorem step_csel_hi (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (_hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .HI) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .HI) s =
      (s.writeReg64 (.gpr rd)
        (if (s.pstate.c && !s.pstate.z) then s.readReg64 (.gpr rn) else s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect, ConditionHolds,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩

private theorem step_cbz (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (off : BitVec 64) :
    let s' := prog.evalInst (.cbz .W64 false (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) == 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : (s.readReg64 (.gpr rt) == 0#64) = true
  · have heq : prog.evalInst (.cbz .W64 false (.gpr rt) off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst (.cbz .W64 false (.gpr rt) off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_b (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.b off) s
    s'.pc = s.pc + off ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.b off) s = s.setPC (s.pc + off) := by
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc]
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea v : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hrt : s.readReg64 (.gpr rt) = v)
    (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea v ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, hrt, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.advancePC,
    Arm64.State.setMem]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i13 s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

/-! ### Callee (`lantern_get_validator_churn_limit`) Trace & Composition -/

@[reducible] private def cLdrSlot    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0x30#64)
@[reducible] private def cAddBase    : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 4#5) .LSL 0
@[reducible] private def cMovZeroAcc : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 6#5) 0#16 0
@[reducible] private def cmLsrSlot   : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 3#5) 5 63
@[reducible] private def cmMovzOff   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x128#16 0
@[reducible] private def cmMovk      : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
@[reducible] private def cmLdrPtr    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def cmMovzCnt   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x130#16 0
@[reducible] private def cmLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def cnLsrSlot   : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 3#5) 3 63
@[reducible] private def cnLdrPtr    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x1128#64)
@[reducible] private def cnLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x1130#64)
@[reducible] private def cCbzExit    : Arm64.Instr := .cbz .W64 false (.gpr 5#5) 0x24#64
@[reducible] private def cLdrAct     : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 4#5) 0x68#64)
@[reducible] private def cLdrExit    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 4#5) 0x70#64)
@[reducible] private def cCmpAct     : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 3#5) .LSL 0
@[reducible] private def cCcmpExit   : Arm64.Instr := .condCompareReg .W64 true (.gpr 3#5) (.gpr 10#5) 0x2#4 .LS
@[reducible] private def cCincAcc    : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 6#5) (.gpr 6#5) (.gpr 6#5) .CS
@[reducible] private def cAddCur     : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 0x80#12 false
@[reducible] private def cSubRem     : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 5#5) (.gpr 5#5) 1#12 false
@[reducible] private def cLoopB      : Arm64.Instr := .b 0xffffffffffffffe0#64
@[reducible] private def cLdrQuot    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 1#5) 0xa0#64)
@[reducible] private def cUdiv       : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 6#5) (.gpr 6#5) (.gpr 9#5)
@[reducible] private def cLdrMin     : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 1#5) 0x98#64)
@[reducible] private def cCmpMin     : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 9#5) .LSL 0
@[reducible] private def cCsel       : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 6#5) (.gpr 6#5) (.gpr 9#5) .HI
@[reducible] private def cStrOut     : Arm64.Instr := .str .X64 (.gpr 6#5) (.Offset (.gpr 2#5) 0#64)
@[reducible] private def cRetMov0    : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def cRet        : Arm64.Instr := .ret (.gpr 30#5)

private def cLoopBase : Preset → Nat
  | .mainnet => 10
  | .minimal => 6

private abbrev cPresetWords : Preset → Array (BitVec 32) :=
  Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.presetWords

private theorem cPresetWords_size (p : Preset) :
    (cPresetWords p).size = match p with | .mainnet => 27 | .minimal => 23 := by
  cases p <;> decide

private theorem cDec_m0 : decode (cPresetWords .mainnet)[0] = some cLdrSlot    := by decide
private theorem cDec_m1 : decode (cPresetWords .mainnet)[1] = some cmLsrSlot   := by decide
private theorem cDec_m2 : decode (cPresetWords .mainnet)[2] = some cmMovzOff   := by decide
private theorem cDec_m3 : decode (cPresetWords .mainnet)[3] = some cmMovk      := by decide
private theorem cDec_m4 : decode (cPresetWords .mainnet)[4] = some cmLdrPtr    := by decide
private theorem cDec_m5 : decode (cPresetWords .mainnet)[5] = some cmMovzCnt   := by decide
private theorem cDec_m6 : decode (cPresetWords .mainnet)[6] = some cmMovk      := by decide
private theorem cDec_m7 : decode (cPresetWords .mainnet)[7] = some cmLdrCnt    := by decide
private theorem cDec_m8 : decode (cPresetWords .mainnet)[8] = some cAddBase    := by decide
private theorem cDec_m9 : decode (cPresetWords .mainnet)[9] = some cMovZeroAcc := by decide

private theorem cDec_n0 : decode (cPresetWords .minimal)[0] = some cLdrSlot    := by decide
private theorem cDec_n1 : decode (cPresetWords .minimal)[1] = some cnLsrSlot   := by decide
private theorem cDec_n2 : decode (cPresetWords .minimal)[2] = some cnLdrPtr    := by decide
private theorem cDec_n3 : decode (cPresetWords .minimal)[3] = some cnLdrCnt    := by decide
private theorem cDec_n4 : decode (cPresetWords .minimal)[4] = some cAddBase    := by decide
private theorem cDec_n5 : decode (cPresetWords .minimal)[5] = some cMovZeroAcc := by decide

private theorem cDec_lt0  (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 0]'(by cases p <;> decide))  = some cCbzExit  := by cases p <;> decide
private theorem cDec_lt1  (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 1]'(by cases p <;> decide))  = some cLdrAct   := by cases p <;> decide
private theorem cDec_lt2  (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 2]'(by cases p <;> decide))  = some cLdrExit  := by cases p <;> decide
private theorem cDec_lt3  (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 3]'(by cases p <;> decide))  = some cCmpAct   := by cases p <;> decide
private theorem cDec_lt4  (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 4]'(by cases p <;> decide))  = some cCcmpExit := by cases p <;> decide
private theorem cDec_lt5  (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 5]'(by cases p <;> decide))  = some cCincAcc  := by cases p <;> decide
private theorem cDec_lt6  (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 6]'(by cases p <;> decide))  = some cAddCur   := by cases p <;> decide
private theorem cDec_lt7  (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 7]'(by cases p <;> decide))  = some cSubRem   := by cases p <;> decide
private theorem cDec_lt8  (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 8]'(by cases p <;> decide))  = some cLoopB    := by cases p <;> decide
private theorem cDec_lt9  (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 9]'(by cases p <;> decide))  = some cLdrQuot  := by cases p <;> decide
private theorem cDec_lt10 (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 10]'(by cases p <;> decide)) = some cUdiv     := by cases p <;> decide
private theorem cDec_lt11 (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 11]'(by cases p <;> decide)) = some cLdrMin   := by cases p <;> decide
private theorem cDec_lt12 (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 12]'(by cases p <;> decide)) = some cCmpMin   := by cases p <;> decide
private theorem cDec_lt13 (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 13]'(by cases p <;> decide)) = some cCsel     := by cases p <;> decide
private theorem cDec_lt14 (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 14]'(by cases p <;> decide)) = some cStrOut   := by cases p <;> decide
private theorem cDec_lt15 (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 15]'(by cases p <;> decide)) = some cRetMov0  := by cases p <;> decide
private theorem cDec_lt16 (p : Preset) : decode ((cPresetWords p)[cLoopBase p + 16]'(by cases p <;> decide)) = some cRet      := by cases p <;> decide

def cLoopAccesses (m : Lantern.Reference.Memory) (a : GetValidatorChurnLimit.Args) :
    Nat → Nat → List DataAccess
  | _, 0 => []
  | idx, rem + 1 =>
    ⟨false, addr (GetValidatorChurnLimit.validatorAddr m a idx + GetValidatorChurnLimit.validatorActivationEpochOffset), 8⟩ ::
    ⟨false, addr (GetValidatorChurnLimit.validatorAddr m a idx + GetValidatorChurnLimit.validatorExitEpochOffset), 8⟩ ::
    cLoopAccesses m a (idx + 1) rem

def cFullAccesses (m : Lantern.Reference.Memory) (a : GetValidatorChurnLimit.Args) : List DataAccess :=
  [⟨false, addr (a.state + GetValidatorChurnLimit.beaconStateSlotOffset), 8⟩,
   ⟨false, addr (a.state + GetValidatorChurnLimit.validatorsOffset a.preset), 8⟩,
   ⟨false, addr (a.state + GetValidatorChurnLimit.validatorsCountOffset a.preset), 8⟩] ++
    cLoopAccesses m a 0 (GetValidatorChurnLimit.validatorsCount m a) ++
    [⟨false, addr (a.config + GetValidatorChurnLimit.churnLimitQuotientOffset), 8⟩,
     ⟨false, addr (a.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset), 8⟩,
     ⟨true, addr a.out, 8⟩]

private theorem cFetchAt (cBase : BitVec 64) (p : Preset) (mem : Arm64.Memory)
    (hlod : (Arm64.Program.ofWords cBase (cPresetWords p).toList).CodeLoaded mem)
    (k : Nat) (hk : k < (cPresetWords p).size) :
    (Arm64.Program.ofWords cBase (cPresetWords p).toList).fetchMem mem (cBase + BitVec.ofNat 64 (4 * k)) =
      decode (cPresetWords p)[k] := by
  have h1 := fetch_word_at cBase (cPresetWords p) mem hlod ⟨k, hk⟩
  simpa [getElem!_pos (c := cPresetWords p) k hk] using h1

private theorem cFetchAt0 (cBase : BitVec 64) (p : Preset) (mem : Arm64.Memory)
    (hlod : (Arm64.Program.ofWords cBase (cPresetWords p).toList).CodeLoaded mem) :
    (Arm64.Program.ofWords cBase (cPresetWords p).toList).fetchMem mem cBase =
      decode ((cPresetWords p)[0]'(by cases p <;> decide)) := by
  have h1 := cFetchAt cBase p mem hlod 0 (by cases p <;> decide)
  simpa using h1

private theorem cTail_eval (cBase : BitVec 64) (m : Lantern.Reference.Memory)
    (cArgs : GetValidatorChurnLimit.Args) (s0 : Arm64.State)
    (hfit_cfg : Fits cArgs.config GetValidatorChurnLimit.configSize)
    (hq_pos : 0 < GetValidatorChurnLimit.churnLimitQuotient m cArgs)
    (hfit_out : Fits cArgs.out 8)
    (hmem0 : ∀ p, s0.mem.read8 p = m p)
    (hcanR_cfg : ∀ p, Within cArgs.config GetValidatorChurnLimit.configSize p → s0.mem.canRead p 1 = true)
    (hcanW_out : s0.mem.canWrite (addr cArgs.out) 8 = true)
    (hlod : (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList).CodeLoaded s0.mem)
    (hdataApart : ∀ p, Within cArgs.out 8 p →
      ¬Within cBase.toNat (4 * (cPresetWords cArgs.preset).size) p)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 9)))
    (hmem : s.mem = s0.mem)
    (hx1 : s.readReg64 (.gpr 1#5) = addr cArgs.config)
    (hx2 : s.readReg64 (.gpr 2#5) = addr cArgs.out) :
    ∃ f evs,
      (DWalk (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList)
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv 0 s f evs ∧
       DWalk (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList) mkEvent 0 s f evs) ∧
      evs.length = 8 ∧
      evs.flatMap Event.accesses =
        [⟨false, addr (cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset), 8⟩,
         ⟨false, addr (cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset), 8⟩,
         ⟨true, addr cArgs.out, 8⟩] ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.low = s.sp) ∧
      f.status = .Running ∧
      (∀ p, f.mem.perm p = s0.mem.perm p) ∧
      (∀ p, s0.mem.isLazyFree p = false → f.mem.isLazyFree p = false) := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList
  have hq_lt : GetValidatorChurnLimit.churnLimitQuotient m cArgs < 2 ^ 64 :=
    GetValidatorChurnLimit.u64At_lt m _
  -- +9: ldr x9, [x1, #0xa0]
  have hf9 : cProg.fetchMem s.mem s.pc = some cLdrQuot := by
    rw [hpc, hmem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 9)
      (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
    exact cDec_lt9 cArgs.preset
  have hea9 : s.readReg64 (.gpr 1#5) + 0xa0#64 = addr (cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset) := by
    rw [hx1]
    have hsum : cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset < 2 ^ 64 := by
      unfold Fits at hfit_cfg; unfold GetValidatorChurnLimit.churnLimitQuotientOffset GetValidatorChurnLimit.configSize at *; omega
    exact addr_add_nat cArgs.config GetValidatorChurnLimit.churnLimitQuotientOffset hsum
  have hcan9 : s.mem.canRead (addr (cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset)) 8 = true := by
    rw [hmem]
    exact canRead8_of_canRead1 _ _ (fun j hj => by
      have hk : cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset + j < 2 ^ 64 := by
        unfold Fits at hfit_cfg; unfold GetValidatorChurnLimit.churnLimitQuotientOffset GetValidatorChurnLimit.configSize at *; omega
      rw [addr_add_nat _ j hk]
      apply hcanR_cfg
      unfold Within; unfold Fits at hfit_cfg; unfold GetValidatorChurnLimit.churnLimitQuotientOffset GetValidatorChurnLimit.configSize at *
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; omega)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cLdrQuot s := ⟨_, rfl⟩
  have hs1_st := step_ldr_off cProg s 9#5 1#5 (by decide) 0xa0#64 (addr (cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset)) hea9 hcan9
  rw [← hs1] at hs1_st
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, _, hs1_x9_0, hs1_reg⟩ := hs1_st
  have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 10)) := by
    rw [hs1_pc0, hpc]; exact pc_step cBase (cLoopBase cArgs.preset + 9)
  have hs1_mem : s1.mem = s0.mem := hs1_mem0.trans hmem
  have hs1_run : s1.status = .Running := hs1_run0.trans hrun
  have hs1_sp : s1.sp = s.sp := hs1_sp0
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr cArgs.config := by rw [hs1_reg 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs1_reg 2#5 (by decide), hx2]
  have hs1_x9 : s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (GetValidatorChurnLimit.churnLimitQuotient m cArgs) := by
    rw [hs1_x9_0, hmem]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s0.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt]; rfl
  have hs1_x9_nz : s1.readReg64 (.gpr 9#5) ≠ 0#64 := by
    rw [hs1_x9]; intro hz
    have h0 := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt, BitVec.toNat_zero] at h0; omega
  -- +10: udiv x6, x6, x9
  have hf10 : cProg.fetchMem s1.mem s1.pc = some cUdiv := by
    rw [hs1_pc, hs1_mem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 10)
      (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
    exact cDec_lt10 cArgs.preset
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cUdiv s1 := ⟨_, rfl⟩
  have hs2_st := step_udiv cProg s1 6#5 6#5 9#5 (by decide) hs1_x9_nz
  rw [← hs2] at hs2_st
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_reg⟩ := hs2_st
  have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 11)) := by
    rw [hs2_pc0, hs1_pc]; exact pc_step cBase (cLoopBase cArgs.preset + 10)
  have hs2_mem : s2.mem = s0.mem := hs2_mem0.trans hs1_mem
  have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
  have hs2_sp : s2.sp = s.sp := hs2_sp0.trans hs1_sp
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr cArgs.config := by rw [hs2_reg 1#5 (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs2_reg 2#5 (by decide), hs1_x2]
  -- +11: ldr x9, [x1, #0x98]
  have hf11 : cProg.fetchMem s2.mem s2.pc = some cLdrMin := by
    rw [hs2_pc, hs2_mem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 11)
      (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
    exact cDec_lt11 cArgs.preset
  have hea11 : s2.readReg64 (.gpr 1#5) + 0x98#64 = addr (cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset) := by
    rw [hs2_x1]
    have hsum : cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset < 2 ^ 64 := by
      unfold Fits at hfit_cfg; unfold GetValidatorChurnLimit.minPerEpochChurnLimitOffset GetValidatorChurnLimit.configSize at *; omega
    exact addr_add_nat cArgs.config GetValidatorChurnLimit.minPerEpochChurnLimitOffset hsum
  have hcan11 : s2.mem.canRead (addr (cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset)) 8 = true := by
    rw [hs2_mem]
    exact canRead8_of_canRead1 _ _ (fun j hj => by
      have hk : cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset + j < 2 ^ 64 := by
        unfold Fits at hfit_cfg; unfold GetValidatorChurnLimit.minPerEpochChurnLimitOffset GetValidatorChurnLimit.configSize at *; omega
      rw [addr_add_nat _ j hk]
      apply hcanR_cfg
      unfold Within; unfold Fits at hfit_cfg; unfold GetValidatorChurnLimit.minPerEpochChurnLimitOffset GetValidatorChurnLimit.configSize at *
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cProg.evalInst cLdrMin s2 := ⟨_, rfl⟩
  have hs3_st := step_ldr_off cProg s2 9#5 1#5 (by decide) 0x98#64 (addr (cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset)) hea11 hcan11
  rw [← hs3] at hs3_st
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, _, _, hs3_reg⟩ := hs3_st
  have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 12)) := by
    rw [hs3_pc0, hs2_pc]; exact pc_step cBase (cLoopBase cArgs.preset + 11)
  have hs3_mem : s3.mem = s0.mem := hs3_mem0.trans hs2_mem
  have hs3_run : s3.status = .Running := hs3_run0.trans hs2_run
  have hs3_sp : s3.sp = s.sp := hs3_sp0.trans hs2_sp
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs3_reg 2#5 (by decide), hs2_x2]
  -- +12: cmp x6, x9
  have hf12 : cProg.fetchMem s3.mem s3.pc = some cCmpMin := by
    rw [hs3_pc, hs3_mem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 12)
      (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
    exact cDec_lt12 cArgs.preset
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cProg.evalInst cCmpMin s3 := ⟨_, rfl⟩
  have hs4_st := step_cmp cProg s3 6#5 9#5
  rw [← hs4] at hs4_st
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, _, _, hs4_reg⟩ := hs4_st
  have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 13)) := by
    rw [hs4_pc0, hs3_pc]; exact pc_step cBase (cLoopBase cArgs.preset + 12)
  have hs4_mem : s4.mem = s0.mem := hs4_mem0.trans hs3_mem
  have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
  have hs4_sp : s4.sp = s.sp := hs4_sp0.trans hs3_sp
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs4_reg 2#5, hs3_x2]
  -- +13: csel x6, x6, x9, hi
  have hf13 : cProg.fetchMem s4.mem s4.pc = some cCsel := by
    rw [hs4_pc, hs4_mem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 13)
      (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
    exact cDec_lt13 cArgs.preset
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cProg.evalInst cCsel s4 := ⟨_, rfl⟩
  have hs5_st := step_csel_hi cProg s4 6#5 6#5 9#5 (by decide)
  rw [← hs5] at hs5_st
  obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_reg⟩ := hs5_st
  have hs5_pc : s5.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 14)) := by
    rw [hs5_pc0, hs4_pc]; exact pc_step cBase (cLoopBase cArgs.preset + 13)
  have hs5_mem : s5.mem = s0.mem := hs5_mem0.trans hs4_mem
  have hs5_run : s5.status = .Running := hs5_run0.trans hs4_run
  have hs5_sp : s5.sp = s.sp := hs5_sp0.trans hs4_sp
  have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs5_reg 2#5 (by decide), hs4_x2]
  -- +14: str x6, [x2]
  have hf14 : cProg.fetchMem s5.mem s5.pc = some cStrOut := by
    rw [hs5_pc, hs5_mem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 14)
      (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
    exact cDec_lt14 cArgs.preset
  have hea14 : s5.readReg64 (.gpr 2#5) + 0#64 = addr cArgs.out := by rw [hs5_x2, BitVec.add_zero]
  have hcan14 : s5.mem.canWrite (addr cArgs.out) 8 = true := by rw [hs5_mem]; exact hcanW_out
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cProg.evalInst cStrOut s5 := ⟨_, rfl⟩
  have hs6_st := step_str_off cProg s5 6#5 2#5 0#64 (addr cArgs.out) (s5.readReg64 (.gpr 6#5)) hea14 rfl hcan14
  rw [← hs6] at hs6_st
  obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, _⟩ := hs6_st
  have hs6_pc : s6.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 15)) := by
    rw [hs6_pc0, hs5_pc]; exact pc_step cBase (cLoopBase cArgs.preset + 14)
  have hs6_mem : s6.mem = s0.mem.write64 (addr cArgs.out) (s5.readReg64 (.gpr 6#5)) := by
    rw [hs6_mem0, hs5_mem]
  have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
  have hs6_sp : s6.sp = s.sp := hs6_sp0.trans hs5_sp
  have hs6_lod : cProg.CodeLoaded s6.mem := by
    rw [hs6_mem]
    unfold Arm64.Program.CodeLoaded at hlod ⊢
    rcases hlod with ⟨hb, hn, hbytes⟩
    refine ⟨hb, hn, fun i hi => ?_⟩
    have hlen : cProg.code.length = 4 * (cPresetWords cArgs.preset).size := by
      simp [cProg, ofWords_code_length]
    have hnot : ¬Within cArgs.out 8 (cProg.base + BitVec.ofNat 64 i) := by
      intro hw; apply hdataApart _ hw
      have hbl : cProg.base = cBase := rfl
      rw [hbl] at *; unfold Within
      have hfit : cBase.toNat + 4 * (cPresetWords cArgs.preset).size ≤ 2 ^ 64 := by
        rw [← hlen]; exact hn
      have hi_lt : i < 4 * (cPresetWords cArgs.preset).size := by rwa [← hlen]
      have hto : (cBase + BitVec.ofNat 64 i).toNat = cBase.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hto]; omega
    obtain ⟨hr, hp, hl⟩ := hbytes i hi
    exact ⟨by rw [read8_write64_outside _ _ hfit_out _ _ hnot, hr],
      by rw [perm_write64, hp], isLazyFree_write64_false _ _ _ _ hl⟩
  -- +15: mov x0, #0
  have hf15 : cProg.fetchMem s6.mem s6.pc = some cRetMov0 := by
    rw [hs6_pc, cFetchAt cBase cArgs.preset s6.mem hs6_lod (cLoopBase cArgs.preset + 15)
      (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
    exact cDec_lt15 cArgs.preset
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cProg.evalInst cRetMov0 s6 := ⟨_, rfl⟩
  have hs7_st := step_movz cProg s6 0#5 (by decide) 0#16 0
  rw [← hs7] at hs7_st
  obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, _, _, _⟩ := hs7_st
  have hs7_pc : s7.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 16)) := by
    rw [hs7_pc0, hs6_pc]; exact pc_step cBase (cLoopBase cArgs.preset + 15)
  have hs7_mem : s7.mem = s6.mem := hs7_mem0
  have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
  have hs7_sp : s7.sp = s.sp := hs7_sp0.trans hs6_sp
  -- +16: ret
  have hf16 : cProg.fetchMem s7.mem s7.pc = some cRet := by
    rw [hs7_pc, hs7_mem, cFetchAt cBase cArgs.preset s6.mem hs6_lod (cLoopBase cArgs.preset + 16)
      (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
    exact cDec_lt16 cArgs.preset
  obtain ⟨f, hf⟩ : ∃ f, f = cProg.evalInst cRet s7 := ⟨_, rfl⟩
  have hf_st := step_ret cProg s7
  rw [← hf] at hf_st
  obtain ⟨_, hf_mem, hf_run0, _, _⟩ := hf_st
  have hf_run : f.status = .Running := hf_run0.trans hs7_run
  have hw7 : DWalk cProg Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv 0 s7 f
      [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cRet s7] ∧
      DWalk cProg mkEvent 0 s7 f [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cRet s7] :=
    dwalk_dual_last hs7_run hf16 rfl hf hf_run rfl
  have hw0 :=
    dwalk_dual_step hrun hf9 rfl rfl hs1
    (dwalk_dual_step hs1_run hf10 rfl rfl hs2
    (dwalk_dual_step hs2_run hf11 rfl rfl hs3
    (dwalk_dual_step hs3_run hf12 rfl rfl hs4
    (dwalk_dual_step hs4_run hf13 rfl rfl hs5
    (dwalk_dual_step hs5_run hf14 rfl rfl hs6
    (dwalk_dual_step hs6_run hf15 rfl rfl hs7 hw7))))))
  have hev0 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cLdrQuot s =
      ⟨s.pc, s.sp, [⟨false, addr (cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset), 8⟩], none⟩ := by
    dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses, evalAddrMode,
      Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]
    rw [hea9]
  have hev1 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cUdiv s1 = ⟨s1.pc, s.sp, [], none⟩ := by
    dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
      Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]
    rw [hs1_sp]
  have hev2 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cLdrMin s2 =
      ⟨s2.pc, s.sp, [⟨false, addr (cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset), 8⟩], none⟩ := by
    dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses, evalAddrMode,
      Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]
    rw [hea11, hs2_sp]
  have hev3 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cCmpMin s3 = ⟨s3.pc, s.sp, [], none⟩ := by
    dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
      Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]
    rw [hs3_sp]
  have hev4 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cCsel s4 = ⟨s4.pc, s.sp, [], none⟩ := by
    dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
      Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]
    rw [hs4_sp]
  have hev5 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cStrOut s5 =
      ⟨s5.pc, s.sp, [⟨true, addr cArgs.out, 8⟩], none⟩ := by
    dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses, evalAddrMode,
      Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]
    rw [hea14, hs5_sp]
  have hev6 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cRetMov0 s6 = ⟨s6.pc, s.sp, [], none⟩ := by
    dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
      Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]
    rw [hs6_sp]
  have hev7 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cRet s7 = ⟨s7.pc, s.sp, [], none⟩ := by
    dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
      Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]
    rw [hs7_sp]
  refine ⟨f, _, hw0, rfl, ?_, fun ev hev => ?_, hf_run, ?_, ?_⟩
  · simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7]
  · intro q; rw [hf_mem, hs7_mem, hs6_mem, perm_write64]
  · intro q hq; rw [hf_mem, hs7_mem, hs6_mem]; exact isLazyFree_write64_false _ _ _ _ hq

private theorem cLoop_eval (cBase : BitVec 64) (m : Lantern.Reference.Memory)
    (cArgs : GetValidatorChurnLimit.Args) (s0 : Arm64.State)
    (hfit_part : Fits (cArgs.state + GetValidatorChurnLimit.validatorsPartOffset m cArgs)
      (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m cArgs))
    (hfit_cfg : Fits cArgs.config GetValidatorChurnLimit.configSize)
    (hq_pos : 0 < GetValidatorChurnLimit.churnLimitQuotient m cArgs)
    (hfit_out : Fits cArgs.out 8)
    (hmem0 : ∀ p, s0.mem.read8 p = m p)
    (hcanR_part : ∀ p, Within (cArgs.state + GetValidatorChurnLimit.validatorsPartOffset m cArgs)
      (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m cArgs) p → s0.mem.canRead p 1 = true)
    (hcanR_cfg : ∀ p, Within cArgs.config GetValidatorChurnLimit.configSize p → s0.mem.canRead p 1 = true)
    (hcanW_out : s0.mem.canWrite (addr cArgs.out) 8 = true)
    (hlod : (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList).CodeLoaded s0.mem)
    (hdataApart : ∀ p, Within cArgs.out 8 p →
      ¬Within cBase.toNat (4 * (cPresetWords cArgs.preset).size) p) :
    ∀ rem idx (s : Arm64.State),
      idx + rem = GetValidatorChurnLimit.validatorsCount m cArgs →
      s.status = .Running →
      s.pc = cBase + BitVec.ofNat 64 (4 * cLoopBase cArgs.preset) →
      s.mem = s0.mem →
      s.readReg64 (.gpr 1#5) = addr cArgs.config →
      s.readReg64 (.gpr 2#5) = addr cArgs.out →
      s.readReg64 (.gpr 4#5) = addr (GetValidatorChurnLimit.validatorAddr m cArgs idx) →
      s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem →
      ∃ f evs,
        (DWalk (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList)
          Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv 0 s f evs ∧
         DWalk (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList) mkEvent 0 s f evs) ∧
        evs.flatMap Event.accesses =
          cLoopAccesses m cArgs idx rem ++
          [⟨false, addr (cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset), 8⟩,
           ⟨false, addr (cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset), 8⟩,
           ⟨true, addr cArgs.out, 8⟩] ∧
        evs.length = 9 * rem + 9 ∧
        (∀ ev ∈ evs, ev.target = none ∧ ev.low = s.sp) ∧
        f.status = .Running ∧
        (∀ p, f.mem.perm p = s0.mem.perm p) ∧
        (∀ p, s0.mem.isLazyFree p = false → f.mem.isLazyFree p = false) := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList
  intro rem
  induction rem with
  | zero =>
    intro idx s _ hrun hpc hmem hx1 hx2 _ hx5
    have hf0 : cProg.fetchMem s.mem s.pc = some cCbzExit := by
      dsimp only [cProg]; rw [hpc, hmem]
      rw [← Nat.add_zero (cLoopBase cArgs.preset), cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 0)
        (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
      exact cDec_lt0 cArgs.preset
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cCbzExit s := ⟨_, rfl⟩
    have hs1_st := step_cbz cProg s 5#5 0x24#64
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_reg⟩ := hs1_st
    have hz : (s.readReg64 (.gpr 5#5) == 0#64) = true := by rw [hx5]; rfl
    have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 9)) := by
      rw [hs1_pc0, hz]; simp only [ite_true, hpc]; exact pc_jump cBase (cLoopBase cArgs.preset) 9
    have hs1_mem : s1.mem = s0.mem := hs1_mem0.trans hmem
    have hs1_run : s1.status = .Running := hs1_run0.trans hrun
    have hs1_sp : s1.sp = s.sp := hs1_sp0
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr cArgs.config := by rw [hs1_reg 1#5, hx1]
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs1_reg 2#5, hx2]
    obtain ⟨f, evs_tl, hw_tl, hlen_tl, hacc_tl, hinfo_tl, hfrun_tl, hperm_tl, hlazy_tl⟩ :=
      cTail_eval cBase m cArgs s0 hfit_cfg hq_pos hfit_out hmem0 hcanR_cfg hcanW_out hlod hdataApart
        s1 hs1_run hs1_pc hs1_mem hs1_x1 hs1_x2
    have hwalk := dwalk_dual_step hrun hf0 rfl rfl hs1 hw_tl
    have hev0 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cCbzExit s = ⟨s.pc, s.sp, [], none⟩ := rfl
    refine ⟨f, _, hwalk, ?_, ?_, fun ev hev => ?_, hfrun_tl, hperm_tl, hlazy_tl⟩
    · simp [cLoopAccesses, hev0, hacc_tl]
    · simp [hlen_tl]
    · rcases List.mem_cons.mp hev with rfl | hrest
      · exact ⟨rfl, rfl⟩
      · exact ⟨(hinfo_tl ev hrest).1, (hinfo_tl ev hrest).2.trans hs1_sp⟩
  | succ rem ih =>
    intro idx s hidx_rem hrun hpc hmem hx1 hx2 hx4 hx5
    have hidx_v : idx < GetValidatorChurnLimit.validatorsCount m cArgs := by omega
    have hrem_lt : rem + 1 < 2 ^ 64 := by
      have hv_lt : GetValidatorChurnLimit.validatorsCount m cArgs < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
      omega
    have hf0 : cProg.fetchMem s.mem s.pc = some cCbzExit := by
      dsimp only [cProg]; rw [hpc, hmem]
      rw [← Nat.add_zero (cLoopBase cArgs.preset), cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 0)
        (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
      exact cDec_lt0 cArgs.preset
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cCbzExit s := ⟨_, rfl⟩
    have hs1_st := step_cbz cProg s 5#5 0x24#64
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_reg⟩ := hs1_st
    have hnz : (s.readReg64 (.gpr 5#5) == 0#64) = false := by
      rw [hx5]; apply beq_eq_false_iff_ne.mpr
      intro h0; have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt, BitVec.toNat_zero] at ht; omega
    have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 1)) := by
      rw [hs1_pc0, hnz]; simp only [Bool.false_eq_true, ite_false, hpc]; exact pc_step cBase (cLoopBase cArgs.preset)
    have hs1_mem : s1.mem = s0.mem := hs1_mem0.trans hmem
    have hs1_run : s1.status = .Running := hs1_run0.trans hrun
    have hs1_sp : s1.sp = s.sp := hs1_sp0
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr cArgs.config := by rw [hs1_reg 1#5, hx1]
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs1_reg 2#5, hx2]
    have hs1_x4 : s1.readReg64 (.gpr 4#5) = addr (GetValidatorChurnLimit.validatorAddr m cArgs idx) := by rw [hs1_reg 4#5, hx4]
    have hs1_x5 : s1.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem + 1) := by rw [hs1_reg 5#5, hx5]
    -- +1: ldr x9, [x4, #0x68]
    have hf1 : cProg.fetchMem s1.mem s1.pc = some cLdrAct := by
      rw [hs1_pc, hs1_mem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 1)
        (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
      exact cDec_lt1 cArgs.preset
    have hin_part : ∀ (off : Nat) (hoff : off + 8 ≤ GetValidatorChurnLimit.validatorMemBytes),
        (∀ j < 8, Within (cArgs.state + GetValidatorChurnLimit.validatorsPartOffset m cArgs)
          (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m cArgs)
          (addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + off + j))) ∧
        GetValidatorChurnLimit.validatorAddr m cArgs idx + off + 8 ≤ 2 ^ 64 := by
      intro off hoff
      have hmul : 128 * (idx + 1) ≤ 128 * GetValidatorChurnLimit.validatorsCount m cArgs := Nat.mul_le_mul_left 128 hidx_v
      unfold Fits at hfit_part
      unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
      unfold GetValidatorChurnLimit.validatorsPartOffset GetValidatorChurnLimit.validatorMemBytes at hfit_part hoff ⊢
      refine ⟨fun j hj => ?_, by omega⟩
      unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
    have hea1 : s1.readReg64 (.gpr 4#5) + 0x68#64 =
        addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + GetValidatorChurnLimit.validatorActivationEpochOffset) := by
      rw [hs1_x4]
      have h1 := hin_part GetValidatorChurnLimit.validatorActivationEpochOffset (by decide)
      unfold GetValidatorChurnLimit.validatorActivationEpochOffset at h1 ⊢
      exact addr_add_nat _ _ (by omega)
    have hcan1 : s1.mem.canRead (addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + GetValidatorChurnLimit.validatorActivationEpochOffset)) 8 = true := by
      rw [hs1_mem]
      exact canRead8_of_canRead1 _ _ (fun j hj => by
        have h1 := hin_part GetValidatorChurnLimit.validatorActivationEpochOffset (by decide)
        rw [addr_add_nat _ j (by omega)]
        exact hcanR_part _ (h1.1 j hj))
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cLdrAct s1 := ⟨_, rfl⟩
    have hs2_st := step_ldr_off cProg s1 9#5 4#5 (by decide) 0x68#64
      (addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + GetValidatorChurnLimit.validatorActivationEpochOffset)) hea1 hcan1
    rw [← hs2] at hs2_st
    obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, _, _, hs2_reg⟩ := hs2_st
    have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 2)) := by
      rw [hs2_pc0, hs1_pc]; exact pc_step cBase (cLoopBase cArgs.preset + 1)
    have hs2_mem : s2.mem = s0.mem := hs2_mem0.trans hs1_mem
    have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
    have hs2_sp : s2.sp = s.sp := hs2_sp0.trans hs1_sp
    have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr cArgs.config := by rw [hs2_reg 1#5 (by decide), hs1_x1]
    have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs2_reg 2#5 (by decide), hs1_x2]
    have hs2_x4 : s2.readReg64 (.gpr 4#5) = addr (GetValidatorChurnLimit.validatorAddr m cArgs idx) := by rw [hs2_reg 4#5 (by decide), hs1_x4]
    have hs2_x5 : s2.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem + 1) := by rw [hs2_reg 5#5 (by decide), hs1_x5]
    -- +2: ldr x10, [x4, #0x70]
    have hf2 : cProg.fetchMem s2.mem s2.pc = some cLdrExit := by
      rw [hs2_pc, hs2_mem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 2)
        (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
      exact cDec_lt2 cArgs.preset
    have hea2 : s2.readReg64 (.gpr 4#5) + 0x70#64 =
        addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + GetValidatorChurnLimit.validatorExitEpochOffset) := by
      rw [hs2_x4]
      have h1 := hin_part GetValidatorChurnLimit.validatorExitEpochOffset (by decide)
      unfold GetValidatorChurnLimit.validatorExitEpochOffset at h1 ⊢
      exact addr_add_nat _ _ (by omega)
    have hcan2 : s2.mem.canRead (addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + GetValidatorChurnLimit.validatorExitEpochOffset)) 8 = true := by
      rw [hs2_mem]
      exact canRead8_of_canRead1 _ _ (fun j hj => by
        have h1 := hin_part GetValidatorChurnLimit.validatorExitEpochOffset (by decide)
        rw [addr_add_nat _ j (by omega)]
        exact hcanR_part _ (h1.1 j hj))
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cProg.evalInst cLdrExit s2 := ⟨_, rfl⟩
    have hs3_st := step_ldr_off cProg s2 10#5 4#5 (by decide) 0x70#64
      (addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + GetValidatorChurnLimit.validatorExitEpochOffset)) hea2 hcan2
    rw [← hs3] at hs3_st
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, _, _, hs3_reg⟩ := hs3_st
    have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 3)) := by
      rw [hs3_pc0, hs2_pc]; exact pc_step cBase (cLoopBase cArgs.preset + 2)
    have hs3_mem : s3.mem = s0.mem := hs3_mem0.trans hs2_mem
    have hs3_run : s3.status = .Running := hs3_run0.trans hs2_run
    have hs3_sp : s3.sp = s.sp := hs3_sp0.trans hs2_sp
    have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr cArgs.config := by rw [hs3_reg 1#5 (by decide), hs2_x1]
    have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs3_reg 2#5 (by decide), hs2_x2]
    have hs3_x4 : s3.readReg64 (.gpr 4#5) = addr (GetValidatorChurnLimit.validatorAddr m cArgs idx) := by rw [hs3_reg 4#5 (by decide), hs2_x4]
    have hs3_x5 : s3.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem + 1) := by rw [hs3_reg 5#5 (by decide), hs2_x5]
    -- +3: cmp x9, x3
    have hf3 : cProg.fetchMem s3.mem s3.pc = some cCmpAct := by
      rw [hs3_pc, hs3_mem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 3)
        (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
      exact cDec_lt3 cArgs.preset
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cProg.evalInst cCmpAct s3 := ⟨_, rfl⟩
    have hs4_st := step_cmp cProg s3 9#5 3#5
    rw [← hs4] at hs4_st
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, _, _, hs4_reg⟩ := hs4_st
    have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 4)) := by
      rw [hs4_pc0, hs3_pc]; exact pc_step cBase (cLoopBase cArgs.preset + 3)
    have hs4_mem : s4.mem = s0.mem := hs4_mem0.trans hs3_mem
    have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
    have hs4_sp : s4.sp = s.sp := hs4_sp0.trans hs3_sp
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr cArgs.config := by rw [hs4_reg 1#5, hs3_x1]
    have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs4_reg 2#5, hs3_x2]
    have hs4_x4 : s4.readReg64 (.gpr 4#5) = addr (GetValidatorChurnLimit.validatorAddr m cArgs idx) := by rw [hs4_reg 4#5, hs3_x4]
    have hs4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem + 1) := by rw [hs4_reg 5#5, hs3_x5]
    -- +4: ccmp x3, x10, #2, ls
    have hf4 : cProg.fetchMem s4.mem s4.pc = some cCcmpExit := by
      rw [hs4_pc, hs4_mem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 4)
        (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
      exact cDec_lt4 cArgs.preset
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cProg.evalInst cCcmpExit s4 := ⟨_, rfl⟩
    have hs5_st := step_ccmp_ls_reg cProg s4 3#5 10#5
    rw [← hs5] at hs5_st
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_reg⟩ := hs5_st
    have hs5_pc : s5.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 5)) := by
      rw [hs5_pc0, hs4_pc]; exact pc_step cBase (cLoopBase cArgs.preset + 4)
    have hs5_mem : s5.mem = s0.mem := hs5_mem0.trans hs4_mem
    have hs5_run : s5.status = .Running := hs5_run0.trans hs4_run
    have hs5_sp : s5.sp = s.sp := hs5_sp0.trans hs4_sp
    have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr cArgs.config := by rw [hs5_reg 1#5, hs4_x1]
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs5_reg 2#5, hs4_x2]
    have hs5_x4 : s5.readReg64 (.gpr 4#5) = addr (GetValidatorChurnLimit.validatorAddr m cArgs idx) := by rw [hs5_reg 4#5, hs4_x4]
    have hs5_x5 : s5.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem + 1) := by rw [hs5_reg 5#5, hs4_x5]
    -- +5: cinc x6, x6, lo
    have hf5 : cProg.fetchMem s5.mem s5.pc = some cCincAcc := by
      rw [hs5_pc, hs5_mem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 5)
        (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
      exact cDec_lt5 cArgs.preset
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cProg.evalInst cCincAcc s5 := ⟨_, rfl⟩
    have hs6_st := step_cinc_lo_same cProg s5 6#5 (by decide)
    rw [← hs6] at hs6_st
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_reg⟩ := hs6_st
    have hs6_pc : s6.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 6)) := by
      rw [hs6_pc0, hs5_pc]; exact pc_step cBase (cLoopBase cArgs.preset + 5)
    have hs6_mem : s6.mem = s0.mem := hs6_mem0.trans hs5_mem
    have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
    have hs6_sp : s6.sp = s.sp := hs6_sp0.trans hs5_sp
    have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr cArgs.config := by rw [hs6_reg 1#5 (by decide), hs5_x1]
    have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs6_reg 2#5 (by decide), hs5_x2]
    have hs6_x4 : s6.readReg64 (.gpr 4#5) = addr (GetValidatorChurnLimit.validatorAddr m cArgs idx) := by rw [hs6_reg 4#5 (by decide), hs5_x4]
    have hs6_x5 : s6.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem + 1) := by rw [hs6_reg 5#5 (by decide), hs5_x5]
    -- +6: add x4, x4, #0x80
    have hf6 : cProg.fetchMem s6.mem s6.pc = some cAddCur := by
      rw [hs6_pc, hs6_mem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 6)
        (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
      exact cDec_lt6 cArgs.preset
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cProg.evalInst cAddCur s6 := ⟨_, rfl⟩
    have hs7_st := step_add_imm cProg s6 4#5 4#5 (by decide) 0x80#12
    rw [← hs7] at hs7_st
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, _, hs7_x4_0, hs7_reg⟩ := hs7_st
    have hs7_pc : s7.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 7)) := by
      rw [hs7_pc0, hs6_pc]; exact pc_step cBase (cLoopBase cArgs.preset + 6)
    have hs7_mem : s7.mem = s0.mem := hs7_mem0.trans hs6_mem
    have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
    have hs7_sp : s7.sp = s.sp := hs7_sp0.trans hs6_sp
    have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr cArgs.config := by rw [hs7_reg 1#5 (by decide), hs6_x1]
    have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs7_reg 2#5 (by decide), hs6_x2]
    have hs7_x5 : s7.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem + 1) := by rw [hs7_reg 5#5 (by decide), hs6_x5]
    have hs7_x4 : s7.readReg64 (.gpr 4#5) = addr (GetValidatorChurnLimit.validatorAddr m cArgs (idx + 1)) := by
      rw [hs7_x4_0, hs6_x4]
      have heq_nat : GetValidatorChurnLimit.validatorAddr m cArgs (idx + 1) =
          GetValidatorChurnLimit.validatorAddr m cArgs idx + 128 := by
        unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
        have h128 : GetValidatorChurnLimit.validatorMemBytes = 128 := rfl
        rw [h128]; omega
      rw [bv64_add_128_eq _, heq_nat]
    -- +7: sub x5, x5, #1
    have hf7 : cProg.fetchMem s7.mem s7.pc = some cSubRem := by
      rw [hs7_pc, hs7_mem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 7)
        (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
      exact cDec_lt7 cArgs.preset
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cProg.evalInst cSubRem s7 := ⟨_, rfl⟩
    have hs8_st := step_sub_imm cProg s7 5#5 5#5 (by decide) 1#12
    rw [← hs8] at hs8_st
    obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, _, hs8_x5_0, hs8_reg⟩ := hs8_st
    have hs8_pc : s8.pc = cBase + BitVec.ofNat 64 (4 * (cLoopBase cArgs.preset + 8)) := by
      rw [hs8_pc0, hs7_pc]; exact pc_step cBase (cLoopBase cArgs.preset + 7)
    have hs8_mem : s8.mem = s0.mem := hs8_mem0.trans hs7_mem
    have hs8_run : s8.status = .Running := hs8_run0.trans hs7_run
    have hs8_sp : s8.sp = s.sp := hs8_sp0.trans hs7_sp
    have hs8_x1 : s8.readReg64 (.gpr 1#5) = addr cArgs.config := by rw [hs8_reg 1#5 (by decide), hs7_x1]
    have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs8_reg 2#5 (by decide), hs7_x2]
    have hs8_x4 : s8.readReg64 (.gpr 4#5) = addr (GetValidatorChurnLimit.validatorAddr m cArgs (idx + 1)) := by
      rw [hs8_reg 4#5 (by decide), hs7_x4]
    have hs8_x5 : s8.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem := by
      rw [hs8_x5_0, hs7_x5]
      exact bv64_succ_sub_one rem hrem_lt
    -- +8: b -0x20
    have hf8 : cProg.fetchMem s8.mem s8.pc = some cLoopB := by
      rw [hs8_pc, hs8_mem, cFetchAt cBase cArgs.preset s0.mem hlod (cLoopBase cArgs.preset + 8)
        (by cases cArgs.preset <;> simp [cLoopBase, cPresetWords_size])]
      exact cDec_lt8 cArgs.preset
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cProg.evalInst cLoopB s8 := ⟨_, rfl⟩
    have hs9_st := step_b cProg s8 0xffffffffffffffe0#64
    rw [← hs9] at hs9_st
    obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, hs9_reg⟩ := hs9_st
    have hs9_pc : s9.pc = cBase + BitVec.ofNat 64 (4 * cLoopBase cArgs.preset) := by
      rw [hs9_pc0, hs8_pc]; exact pc_loop_back cBase (cLoopBase cArgs.preset) (by cases cArgs.preset <;> simp [cLoopBase])
    have hs9_mem : s9.mem = s0.mem := hs9_mem0.trans hs8_mem
    have hs9_run : s9.status = .Running := hs9_run0.trans hs8_run
    have hs9_sp : s9.sp = s.sp := hs9_sp0.trans hs8_sp
    have hs9_x1 : s9.readReg64 (.gpr 1#5) = addr cArgs.config := by rw [hs9_reg 1#5, hs8_x1]
    have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr cArgs.out := by rw [hs9_reg 2#5, hs8_x2]
    have hs9_x4 : s9.readReg64 (.gpr 4#5) = addr (GetValidatorChurnLimit.validatorAddr m cArgs (idx + 1)) := by rw [hs9_reg 4#5, hs8_x4]
    have hs9_x5 : s9.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem := by rw [hs9_reg 5#5, hs8_x5]
    obtain ⟨f, evs_tl, hwalk_tl, hacc_tl, hlen_tl, hinfo_tl, hfrun_tl, hperm_tl, hlazy_tl⟩ :=
      ih (idx + 1) s9 (by omega) hs9_run hs9_pc hs9_mem hs9_x1 hs9_x2 hs9_x4 hs9_x5
    have hwalk :=
      dwalk_dual_step hrun hf0 rfl rfl hs1
      (dwalk_dual_step hs1_run hf1 rfl rfl hs2
      (dwalk_dual_step hs2_run hf2 rfl rfl hs3
      (dwalk_dual_step hs3_run hf3 rfl rfl hs4
      (dwalk_dual_step hs4_run hf4 rfl rfl hs5
      (dwalk_dual_step hs5_run hf5 rfl rfl hs6
      (dwalk_dual_step hs6_run hf6 rfl rfl hs7
      (dwalk_dual_step hs7_run hf7 rfl rfl hs8
      (dwalk_dual_step hs8_run hf8 rfl rfl hs9 hwalk_tl))))))))
    have hev0 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cCbzExit s = ⟨s.pc, s.sp, [], none⟩ := rfl
    have hev1 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cLdrAct s1 =
        ⟨s1.pc, s.sp, [⟨false, addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + GetValidatorChurnLimit.validatorActivationEpochOffset), 8⟩], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses, evalAddrMode,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]
      rw [hea1, hs1_sp]
    have hev2 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cLdrExit s2 =
        ⟨s2.pc, s.sp, [⟨false, addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + GetValidatorChurnLimit.validatorExitEpochOffset), 8⟩], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses, evalAddrMode,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]
      rw [hea2, hs2_sp]
    have hev3 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cCmpAct s3 = ⟨s3.pc, s.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs3_sp]
    have hev4 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cCcmpExit s4 = ⟨s4.pc, s.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs4_sp]
    have hev5 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cCincAcc s5 = ⟨s5.pc, s.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs5_sp]
    have hev6 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cAddCur s6 = ⟨s6.pc, s.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs6_sp]
    have hev7 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cSubRem s7 = ⟨s7.pc, s.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs7_sp]
    have hev8 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cLoopB s8 = ⟨s8.pc, s.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs8_sp]
    refine ⟨f, _, hwalk, ?_, ?_, fun ev hev => ?_, hfrun_tl, hperm_tl, hlazy_tl⟩
    · simp only [List.flatMap_cons,
        hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hacc_tl, cLoopAccesses,
        List.cons_append, List.nil_append]
    · simp only [List.length_cons, hlen_tl]
      omega
    · simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | htl
      · simp [hev0]
      · simp [hev1]
      · simp [hev2]
      · simp [hev3]
      · simp [hev4]
      · simp [hev5]
      · simp [hev6]
      · simp [hev7]
      · simp [hev8]
      · exact ⟨(hinfo_tl ev htl).1, (hinfo_tl ev htl).2.trans hs9_sp⟩

private theorem cPrologue_eval (cBase : BitVec 64) (m : Lantern.Reference.Memory)
    (cArgs : GetValidatorChurnLimit.Args) (s0 : Arm64.State)
    (hfit_st : Fits cArgs.state (GetValidatorChurnLimit.beaconStateMinBytes cArgs.preset))
    (hmem0 : ∀ p, s0.mem.read8 p = m p)
    (hcanR_st : ∀ p, Within cArgs.state (GetValidatorChurnLimit.beaconStateMinBytes cArgs.preset) p → s0.mem.canRead p 1 = true)
    (hlod : (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList).CodeLoaded s0.mem)
    (hrun0 : s0.status = .Running)
    (hpc0 : s0.pc = cBase)
    (hx0 : s0.readReg64 (.gpr 0#5) = addr cArgs.state)
    (hx1 : s0.readReg64 (.gpr 1#5) = addr cArgs.config)
    (hx2 : s0.readReg64 (.gpr 2#5) = addr cArgs.out) :
    ∃ s_lp evs_pre,
      (∀ f evsTail,
        (DWalk (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList)
          Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv 0 s_lp f evsTail ∧
         DWalk (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList) mkEvent 0 s_lp f evsTail) →
        (DWalk (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList)
          Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv 0 s0 f (evs_pre ++ evsTail) ∧
         DWalk (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList) mkEvent 0 s0 f (evs_pre ++ evsTail))) ∧
      evs_pre.flatMap Event.accesses =
        [⟨false, addr (cArgs.state + GetValidatorChurnLimit.beaconStateSlotOffset), 8⟩,
         ⟨false, addr (cArgs.state + GetValidatorChurnLimit.validatorsOffset cArgs.preset), 8⟩,
         ⟨false, addr (cArgs.state + GetValidatorChurnLimit.validatorsCountOffset cArgs.preset), 8⟩] ∧
      evs_pre.length = cLoopBase cArgs.preset ∧
      (∀ ev ∈ evs_pre, ev.target = none ∧ ev.low = s0.sp) ∧
      s_lp.status = .Running ∧
      s_lp.pc = cBase + BitVec.ofNat 64 (4 * cLoopBase cArgs.preset) ∧
      s_lp.mem = s0.mem ∧
      s_lp.sp = s0.sp ∧
      s_lp.readReg64 (.gpr 1#5) = addr cArgs.config ∧
      s_lp.readReg64 (.gpr 2#5) = addr cArgs.out ∧
      s_lp.readReg64 (.gpr 4#5) = addr (GetValidatorChurnLimit.validatorAddr m cArgs 0) ∧
      s_lp.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsCount m cArgs) := by
  let cProg := Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList
  have hpo_lt : GetValidatorChurnLimit.validatorsPartOffset m cArgs < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
  have hvc_lt : GetValidatorChurnLimit.validatorsCount m cArgs < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
  have hwithin_st : ∀ {off : Nat}, off + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes cArgs.preset →
      (∀ j < 8, Within cArgs.state (GetValidatorChurnLimit.beaconStateMinBytes cArgs.preset) (addr (cArgs.state + off + j))) ∧
      cArgs.state + off + 8 ≤ 2 ^ 64 := by
    intro off hoff
    unfold Fits at hfit_st
    refine ⟨fun j hj => ?_, by omega⟩
    unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
  have hea_slot : s0.readReg64 (.gpr 0#5) + 0x30#64 = addr (cArgs.state + GetValidatorChurnLimit.beaconStateSlotOffset) := by
    rw [hx0]
    have h1 := hwithin_st (off := GetValidatorChurnLimit.beaconStateSlotOffset) (by cases cArgs.preset <;> decide)
    unfold GetValidatorChurnLimit.beaconStateSlotOffset at h1 ⊢
    exact addr_add_nat _ _ (by omega)
  have hcan_slot : s0.mem.canRead (addr (cArgs.state + GetValidatorChurnLimit.beaconStateSlotOffset)) 8 = true :=
    canRead8_of_canRead1 _ _ (fun j hj => by
      have h1 := hwithin_st (off := GetValidatorChurnLimit.beaconStateSlotOffset) (by cases cArgs.preset <;> decide)
      rw [addr_add_nat _ j (by omega)]
      exact hcanR_st _ (h1.1 j hj))
  cases hpr : cArgs.preset with
  | mainnet =>
    have hf0 : cProg.fetchMem s0.mem s0.pc = some cLdrSlot := by
      dsimp only [cProg]; rw [hpc0, cFetchAt0 cBase cArgs.preset s0.mem hlod]
      simp only [hpr]; exact cDec_m0
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cLdrSlot s0 := ⟨_, rfl⟩
    have hs1_st := step_ldr_off cProg s0 3#5 0#5 (by decide) 0x30#64 _ hea_slot hcan_slot
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp, _, _, hs1_reg⟩ := hs1_st
    have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * 1) := by
      rw [hs1_pc0, hpc0]
    have hs1_run : s1.status = .Running := hs1_run0.trans hrun0
    -- 1: lsr x3, x3, #5
    have hf1 : cProg.fetchMem s1.mem s1.pc = some cmLsrSlot := by
      rw [hs1_pc, hs1_mem, cFetchAt cBase cArgs.preset s0.mem hlod 1 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_m1
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cmLsrSlot s1 := ⟨_, rfl⟩
    have hs2_st := step_ubfm_lsr cProg s1 3#5 3#5 (by decide) 5
    rw [← hs2] at hs2_st
    obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, _, _, hs2_reg⟩ := hs2_st
    have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc0, hs1_pc]; exact pc_step cBase 1
    have hs2_mem : s2.mem = s0.mem := hs2_mem0.trans hs1_mem
    have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
    have hs2_sp : s2.sp = s0.sp := hs2_sp0.trans hs1_sp
    -- 2: movz x16, #0x128
    have hf2 : cProg.fetchMem s2.mem s2.pc = some cmMovzOff := by
      rw [hs2_pc, hs2_mem, cFetchAt cBase cArgs.preset s0.mem hlod 2 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_m2
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cProg.evalInst cmMovzOff s2 := ⟨_, rfl⟩
    have hs3_st := step_movz cProg s2 16#5 (by decide) 0x128#16 0
    rw [← hs3] at hs3_st
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, _, hs3_x16_0, hs3_reg⟩ := hs3_st
    have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc0, hs2_pc]; exact pc_step cBase 2
    have hs3_mem : s3.mem = s0.mem := hs3_mem0.trans hs2_mem
    have hs3_run : s3.status = .Running := hs3_run0.trans hs2_run
    have hs3_sp : s3.sp = s0.sp := hs3_sp0.trans hs2_sp
    -- 3: movk x16, #0x8, lsl #16
    have hf3 : cProg.fetchMem s3.mem s3.pc = some cmMovk := by
      rw [hs3_pc, hs3_mem, cFetchAt cBase cArgs.preset s0.mem hlod 3 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_m3
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cProg.evalInst cmMovk s3 := ⟨_, rfl⟩
    have hs4_st := step_movk cProg s3 16#5 (by decide) 0x8#16 16 0x128#64
      (by rw [hs3_x16_0]; decide)
    rw [← hs4] at hs4_st
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, _, hs4_x16_0, hs4_reg⟩ := hs4_st
    have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc0, hs3_pc]; exact pc_step cBase 3
    have hs4_mem : s4.mem = s0.mem := hs4_mem0.trans hs3_mem
    have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
    have hs4_sp : s4.sp = s0.sp := hs4_sp0.trans hs3_sp
    have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr cArgs.state := by
      rw [hs4_reg 0#5 (by decide), hs3_reg 0#5 (by decide), hs2_reg 0#5 (by decide), hs1_reg 0#5 (by decide), hx0]
    have hs4_x16 : s4.readReg64 (.gpr 16#5) = 0x80128#64 := by
      rw [hs4_x16_0]; decide
    -- 4: ldr x4, [x0, x16]
    have hf4 : cProg.fetchMem s4.mem s4.pc = some cmLdrPtr := by
      rw [hs4_pc, hs4_mem, cFetchAt cBase cArgs.preset s0.mem hlod 4 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_m4
    have hea4 : s4.readReg64 (.gpr 0#5) + s4.readReg64 (.gpr 16#5) =
        addr (cArgs.state + GetValidatorChurnLimit.validatorsOffset cArgs.preset) := by
      rw [hs4_x0, hs4_x16, hpr]
      have hsum : cArgs.state + GetValidatorChurnLimit.validatorsOffset .mainnet < 2 ^ 64 := by
        unfold Fits at hfit_st
        simp only [GetValidatorChurnLimit.validatorsOffset, GetValidatorChurnLimit.beaconStateMinBytes, hpr] at hfit_st ⊢
        omega
      exact addr_add_nat _ _ hsum
    have hcan4 : s4.mem.canRead (addr (cArgs.state + GetValidatorChurnLimit.validatorsOffset cArgs.preset)) 8 = true := by
      rw [hs4_mem]
      exact canRead8_of_canRead1 _ _ (fun j hj => by
        have h1 := hwithin_st (off := GetValidatorChurnLimit.validatorsOffset cArgs.preset) (by cases cArgs.preset <;> decide)
        rw [addr_add_nat _ j (by omega)]
        exact hcanR_st _ (h1.1 j hj))
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cProg.evalInst cmLdrPtr s4 := ⟨_, rfl⟩
    have hs5_st := step_ldr_reg cProg s4 4#5 0#5 16#5 (by decide) _ hea4 hcan4
    rw [← hs5] at hs5_st
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_x4_0, hs5_reg⟩ := hs5_st
    have hs5_pc : s5.pc = cBase + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc0, hs4_pc]; exact pc_step cBase 4
    have hs5_mem : s5.mem = s0.mem := hs5_mem0.trans hs4_mem
    have hs5_run : s5.status = .Running := hs5_run0.trans hs4_run
    have hs5_sp : s5.sp = s0.sp := hs5_sp0.trans hs4_sp
    have hs5_x4 : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsPartOffset m cArgs) := by
      rw [hs5_x4_0, hs4_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At s0.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpo_lt]; rfl
    -- 5: movz x16, #0x130
    have hf5 : cProg.fetchMem s5.mem s5.pc = some cmMovzCnt := by
      rw [hs5_pc, hs5_mem, cFetchAt cBase cArgs.preset s0.mem hlod 5 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_m5
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cProg.evalInst cmMovzCnt s5 := ⟨_, rfl⟩
    have hs6_st := step_movz cProg s5 16#5 (by decide) 0x130#16 0
    rw [← hs6] at hs6_st
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, _, hs6_x16_0, hs6_reg⟩ := hs6_st
    have hs6_pc : s6.pc = cBase + BitVec.ofNat 64 (4 * 6) := by rw [hs6_pc0, hs5_pc]; exact pc_step cBase 5
    have hs6_mem : s6.mem = s0.mem := hs6_mem0.trans hs5_mem
    have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
    have hs6_sp : s6.sp = s0.sp := hs6_sp0.trans hs5_sp
    -- 6: movk x16, #0x8, lsl #16
    have hf6 : cProg.fetchMem s6.mem s6.pc = some cmMovk := by
      rw [hs6_pc, hs6_mem, cFetchAt cBase cArgs.preset s0.mem hlod 6 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_m6
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = cProg.evalInst cmMovk s6 := ⟨_, rfl⟩
    have hs7_st := step_movk cProg s6 16#5 (by decide) 0x8#16 16 0x130#64
      (by rw [hs6_x16_0]; decide)
    rw [← hs7] at hs7_st
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, _, hs7_x16_0, hs7_reg⟩ := hs7_st
    have hs7_pc : s7.pc = cBase + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc0, hs6_pc]; exact pc_step cBase 6
    have hs7_mem : s7.mem = s0.mem := hs7_mem0.trans hs6_mem
    have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
    have hs7_sp : s7.sp = s0.sp := hs7_sp0.trans hs6_sp
    have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr cArgs.state := by
      rw [hs7_reg 0#5 (by decide), hs6_reg 0#5 (by decide), hs5_reg 0#5 (by decide), hs4_x0]
    have hs7_x16 : s7.readReg64 (.gpr 16#5) = 0x80130#64 := by rw [hs7_x16_0]; decide
    -- 7: ldr x5, [x0, x16]
    have hf7 : cProg.fetchMem s7.mem s7.pc = some cmLdrCnt := by
      rw [hs7_pc, hs7_mem, cFetchAt cBase cArgs.preset s0.mem hlod 7 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_m7
    have hea7 : s7.readReg64 (.gpr 0#5) + s7.readReg64 (.gpr 16#5) =
        addr (cArgs.state + GetValidatorChurnLimit.validatorsCountOffset cArgs.preset) := by
      rw [hs7_x0, hs7_x16, hpr]
      have hsum : cArgs.state + GetValidatorChurnLimit.validatorsCountOffset .mainnet < 2 ^ 64 := by
        unfold Fits at hfit_st
        simp only [GetValidatorChurnLimit.validatorsCountOffset, GetValidatorChurnLimit.validatorsOffset, GetValidatorChurnLimit.beaconStateMinBytes, hpr] at hfit_st ⊢
        omega
      exact addr_add_nat _ _ hsum
    have hcan7 : s7.mem.canRead (addr (cArgs.state + GetValidatorChurnLimit.validatorsCountOffset cArgs.preset)) 8 = true := by
      rw [hs7_mem]
      exact canRead8_of_canRead1 _ _ (fun j hj => by
        have h1 := hwithin_st (off := GetValidatorChurnLimit.validatorsCountOffset cArgs.preset) (by cases cArgs.preset <;> decide)
        rw [addr_add_nat _ j (by omega)]
        exact hcanR_st _ (h1.1 j hj))
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = cProg.evalInst cmLdrCnt s7 := ⟨_, rfl⟩
    have hs8_st := step_ldr_reg cProg s7 5#5 0#5 16#5 (by decide) _ hea7 hcan7
    rw [← hs8] at hs8_st
    obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, _, hs8_x5_0, hs8_reg⟩ := hs8_st
    have hs8_pc : s8.pc = cBase + BitVec.ofNat 64 (4 * 8) := by rw [hs8_pc0, hs7_pc]; exact pc_step cBase 7
    have hs8_mem : s8.mem = s0.mem := hs8_mem0.trans hs7_mem
    have hs8_run : s8.status = .Running := hs8_run0.trans hs7_run
    have hs8_sp : s8.sp = s0.sp := hs8_sp0.trans hs7_sp
    have hs8_x5 : s8.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsCount m cArgs) := by
      rw [hs8_x5_0, hs7_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At s0.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvc_lt]; rfl
    -- 8: add x4, x0, x4
    have hf8 : cProg.fetchMem s8.mem s8.pc = some cAddBase := by
      rw [hs8_pc, hs8_mem, cFetchAt cBase cArgs.preset s0.mem hlod 8 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_m8
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = cProg.evalInst cAddBase s8 := ⟨_, rfl⟩
    have hs9_st := step_add_shift cProg s8 4#5 0#5 4#5 (by decide) 0
    rw [← hs9] at hs9_st
    obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, _, hs9_x4_0, hs9_reg⟩ := hs9_st
    have hs9_pc : s9.pc = cBase + BitVec.ofNat 64 (4 * 9) := by rw [hs9_pc0, hs8_pc]; exact pc_step cBase 8
    have hs9_mem : s9.mem = s0.mem := hs9_mem0.trans hs8_mem
    have hs9_run : s9.status = .Running := hs9_run0.trans hs8_run
    have hs9_sp : s9.sp = s0.sp := hs9_sp0.trans hs8_sp
    have hs9_x4 : s9.readReg64 (.gpr 4#5) = addr (GetValidatorChurnLimit.validatorAddr m cArgs 0) := by
      rw [hs9_x4_0, hs8_reg 0#5 (by decide), hs7_x0,
        hs8_reg 4#5 (by decide), hs7_reg 4#5 (by decide), hs6_reg 4#5 (by decide), hs5_x4]
      apply BitVec.eq_of_toNat_eq
      unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
      rw [addr, addr, BitVec.shiftLeft_zero, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      simp [GetValidatorChurnLimit.validatorsPartOffset, Nat.add_mod]
    -- 9: movz x6, #0
    have hf9 : cProg.fetchMem s9.mem s9.pc = some cMovZeroAcc := by
      rw [hs9_pc, hs9_mem, cFetchAt cBase cArgs.preset s0.mem hlod 9 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_m9
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = cProg.evalInst cMovZeroAcc s9 := ⟨_, rfl⟩
    have hs10_st := step_movz cProg s9 6#5 (by decide) 0#16 0
    rw [← hs10] at hs10_st
    obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, _, _, hs10_reg⟩ := hs10_st
    have hs10_pc : s10.pc = cBase + BitVec.ofNat 64 (4 * cLoopBase cArgs.preset) := by
      rw [hs10_pc0, hs9_pc, hpr]; exact pc_step cBase 9
    have hs10_mem : s10.mem = s0.mem := hs10_mem0.trans hs9_mem
    have hs10_run : s10.status = .Running := hs10_run0.trans hs9_run
    have hs10_sp : s10.sp = s0.sp := hs10_sp0.trans hs9_sp
    have hw : ∀ f evsTail,
        (DWalk cProg Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv 0 s10 f evsTail ∧
         DWalk cProg mkEvent 0 s10 f evsTail) →
        (DWalk cProg Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv 0 s0 f
          ([Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cLdrSlot s0,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmLsrSlot s1,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovzOff s2,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovk s3,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmLdrPtr s4,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovzCnt s5,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovk s6,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmLdrCnt s7,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cAddBase s8,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cMovZeroAcc s9] ++ evsTail) ∧
         DWalk cProg mkEvent 0 s0 f
          ([Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cLdrSlot s0,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmLsrSlot s1,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovzOff s2,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovk s3,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmLdrPtr s4,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovzCnt s5,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovk s6,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmLdrCnt s7,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cAddBase s8,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cMovZeroAcc s9] ++ evsTail)) :=
      fun _ _ htail =>
        dwalk_dual_step hrun0 hf0 rfl rfl hs1
        (dwalk_dual_step hs1_run hf1 rfl rfl hs2
        (dwalk_dual_step hs2_run hf2 rfl rfl hs3
        (dwalk_dual_step hs3_run hf3 rfl rfl hs4
        (dwalk_dual_step hs4_run hf4 rfl rfl hs5
        (dwalk_dual_step hs5_run hf5 rfl rfl hs6
        (dwalk_dual_step hs6_run hf6 rfl rfl hs7
        (dwalk_dual_step hs7_run hf7 rfl rfl hs8
        (dwalk_dual_step hs8_run hf8 rfl rfl hs9
        (dwalk_dual_step hs9_run hf9 rfl rfl hs10 htail)))))))))
    have hev0 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cLdrSlot s0 =
        ⟨s0.pc, s0.sp, [⟨false, addr (cArgs.state + GetValidatorChurnLimit.beaconStateSlotOffset), 8⟩], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses, evalAddrMode,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hea_slot]
    have hev1 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmLsrSlot s1 = ⟨s1.pc, s0.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs1_sp]
    have hev2 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovzOff s2 = ⟨s2.pc, s0.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs2_sp]
    have hev3 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovk s3 = ⟨s3.pc, s0.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs3_sp]
    have hev4 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmLdrPtr s4 =
        ⟨s4.pc, s0.sp, [⟨false, addr (cArgs.state + GetValidatorChurnLimit.validatorsOffset cArgs.preset), 8⟩], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses, evalAddrMode, extendVal,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]
      rw [BitVec.shiftLeft_zero, hea4, hs4_sp]
    have hev5 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovzCnt s5 = ⟨s5.pc, s0.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs5_sp]
    have hev6 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovk s6 = ⟨s6.pc, s0.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs6_sp]
    have hev7 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmLdrCnt s7 =
        ⟨s7.pc, s0.sp, [⟨false, addr (cArgs.state + GetValidatorChurnLimit.validatorsCountOffset cArgs.preset), 8⟩], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses, evalAddrMode, extendVal,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]
      rw [BitVec.shiftLeft_zero, hea7, hs7_sp]
    have hev8 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cAddBase s8 = ⟨s8.pc, s0.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs8_sp]
    have hev9 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cMovZeroAcc s9 = ⟨s9.pc, s0.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs9_sp]
    have hlen_m : [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cLdrSlot s0,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmLsrSlot s1,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovzOff s2,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovk s3,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmLdrPtr s4,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovzCnt s5,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmMovk s6,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cmLdrCnt s7,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cAddBase s8,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cMovZeroAcc s9].length = cLoopBase cArgs.preset := by
      rw [hpr]; rfl
    rw [← hpr]
    refine ⟨s10, _, hw, ?_, hlen_m, fun ev hev => ?_, hs10_run, hs10_pc, hs10_mem, hs10_sp,
      ?_, ?_, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9,
        List.cons_append, List.nil_append]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
    · rw [hs10_reg 1#5 (by decide), hs9_reg 1#5 (by decide), hs8_reg 1#5 (by decide),
        hs7_reg 1#5 (by decide), hs6_reg 1#5 (by decide), hs5_reg 1#5 (by decide),
        hs4_reg 1#5 (by decide), hs3_reg 1#5 (by decide), hs2_reg 1#5 (by decide),
        hs1_reg 1#5 (by decide), hx1]
    · rw [hs10_reg 2#5 (by decide), hs9_reg 2#5 (by decide), hs8_reg 2#5 (by decide),
        hs7_reg 2#5 (by decide), hs6_reg 2#5 (by decide), hs5_reg 2#5 (by decide),
        hs4_reg 2#5 (by decide), hs3_reg 2#5 (by decide), hs2_reg 2#5 (by decide),
        hs1_reg 2#5 (by decide), hx2]
    · rw [hs10_reg 4#5 (by decide), hs9_x4]
    · rw [hs10_reg 5#5 (by decide), hs9_reg 5#5 (by decide), hs8_x5]
  | minimal =>
    have hf0 : cProg.fetchMem s0.mem s0.pc = some cLdrSlot := by
      dsimp only [cProg]; rw [hpc0, cFetchAt0 cBase cArgs.preset s0.mem hlod]
      simp only [hpr]; exact cDec_n0
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = cProg.evalInst cLdrSlot s0 := ⟨_, rfl⟩
    have hs1_st := step_ldr_off cProg s0 3#5 0#5 (by decide) 0x30#64 _ hea_slot hcan_slot
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp, _, _, hs1_reg⟩ := hs1_st
    have hs1_pc : s1.pc = cBase + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hpc0]
    have hs1_run : s1.status = .Running := hs1_run0.trans hrun0
    -- 1: lsr x3, x3, #3
    have hf1 : cProg.fetchMem s1.mem s1.pc = some cnLsrSlot := by
      rw [hs1_pc, hs1_mem, cFetchAt cBase cArgs.preset s0.mem hlod 1 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_n1
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = cProg.evalInst cnLsrSlot s1 := ⟨_, rfl⟩
    have hs2_st := step_ubfm_lsr cProg s1 3#5 3#5 (by decide) 3
    rw [← hs2] at hs2_st
    obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, _, _, hs2_reg⟩ := hs2_st
    have hs2_pc : s2.pc = cBase + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc0, hs1_pc]; exact pc_step cBase 1
    have hs2_mem : s2.mem = s0.mem := hs2_mem0.trans hs1_mem
    have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
    have hs2_sp : s2.sp = s0.sp := hs2_sp0.trans hs1_sp
    have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr cArgs.state := by
      rw [hs2_reg 0#5 (by decide), hs1_reg 0#5 (by decide), hx0]
    -- 2: ldr x4, [x0, #0x1128]
    have hf2 : cProg.fetchMem s2.mem s2.pc = some cnLdrPtr := by
      rw [hs2_pc, hs2_mem, cFetchAt cBase cArgs.preset s0.mem hlod 2 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_n2
    have hea2 : s2.readReg64 (.gpr 0#5) + 0x1128#64 =
        addr (cArgs.state + GetValidatorChurnLimit.validatorsOffset cArgs.preset) := by
      rw [hs2_x0, hpr]
      have hsum : cArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal < 2 ^ 64 := by
        unfold Fits at hfit_st
        simp only [GetValidatorChurnLimit.validatorsOffset, GetValidatorChurnLimit.beaconStateMinBytes, hpr] at hfit_st ⊢
        omega
      exact addr_add_nat _ _ hsum
    have hcan2 : s2.mem.canRead (addr (cArgs.state + GetValidatorChurnLimit.validatorsOffset cArgs.preset)) 8 = true := by
      rw [hs2_mem]
      exact canRead8_of_canRead1 _ _ (fun j hj => by
        have h1 := hwithin_st (off := GetValidatorChurnLimit.validatorsOffset cArgs.preset) (by cases cArgs.preset <;> decide)
        unfold GetValidatorChurnLimit.validatorsOffset at h1 ⊢
        rw [addr_add_nat _ j (by omega)]
        exact hcanR_st _ (h1.1 j hj))
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = cProg.evalInst cnLdrPtr s2 := ⟨_, rfl⟩
    have hs3_st := step_ldr_off cProg s2 4#5 0#5 (by decide) 0x1128#64 _ hea2 hcan2
    rw [← hs3] at hs3_st
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, _, hs3_x4_0, hs3_reg⟩ := hs3_st
    have hs3_pc : s3.pc = cBase + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc0, hs2_pc]; exact pc_step cBase 2
    have hs3_mem : s3.mem = s0.mem := hs3_mem0.trans hs2_mem
    have hs3_run : s3.status = .Running := hs3_run0.trans hs2_run
    have hs3_sp : s3.sp = s0.sp := hs3_sp0.trans hs2_sp
    have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr cArgs.state := by rw [hs3_reg 0#5 (by decide), hs2_x0]
    have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsPartOffset m cArgs) := by
      rw [hs3_x4_0, hs2_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At s0.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpo_lt]; rfl
    -- 3: ldr x5, [x0, #0x1130]
    have hf3 : cProg.fetchMem s3.mem s3.pc = some cnLdrCnt := by
      rw [hs3_pc, hs3_mem, cFetchAt cBase cArgs.preset s0.mem hlod 3 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_n3
    have hea3 : s3.readReg64 (.gpr 0#5) + 0x1130#64 =
        addr (cArgs.state + GetValidatorChurnLimit.validatorsCountOffset cArgs.preset) := by
      rw [hs3_x0, hpr]
      have hsum : cArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal < 2 ^ 64 := by
        unfold Fits at hfit_st
        simp only [GetValidatorChurnLimit.validatorsCountOffset, GetValidatorChurnLimit.validatorsOffset, GetValidatorChurnLimit.beaconStateMinBytes, hpr] at hfit_st ⊢
        omega
      exact addr_add_nat _ _ hsum
    have hcan3 : s3.mem.canRead (addr (cArgs.state + GetValidatorChurnLimit.validatorsCountOffset cArgs.preset)) 8 = true := by
      rw [hs3_mem]
      exact canRead8_of_canRead1 _ _ (fun j hj => by
        have h1 := hwithin_st (off := GetValidatorChurnLimit.validatorsCountOffset cArgs.preset) (by cases cArgs.preset <;> decide)
        unfold GetValidatorChurnLimit.validatorsCountOffset at h1 ⊢
        rw [addr_add_nat _ j (by omega)]
        exact hcanR_st _ (h1.1 j hj))
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = cProg.evalInst cnLdrCnt s3 := ⟨_, rfl⟩
    have hs4_st := step_ldr_off cProg s3 5#5 0#5 (by decide) 0x1130#64 _ hea3 hcan3
    rw [← hs4] at hs4_st
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, _, hs4_x5_0, hs4_reg⟩ := hs4_st
    have hs4_pc : s4.pc = cBase + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc0, hs3_pc]; exact pc_step cBase 3
    have hs4_mem : s4.mem = s0.mem := hs4_mem0.trans hs3_mem
    have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
    have hs4_sp : s4.sp = s0.sp := hs4_sp0.trans hs3_sp
    have hs4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsCount m cArgs) := by
      rw [hs4_x5_0, hs3_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At s0.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvc_lt]; rfl
    -- 4: add x4, x0, x4
    have hf4 : cProg.fetchMem s4.mem s4.pc = some cAddBase := by
      rw [hs4_pc, hs4_mem, cFetchAt cBase cArgs.preset s0.mem hlod 4 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_n4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = cProg.evalInst cAddBase s4 := ⟨_, rfl⟩
    have hs5_st := step_add_shift cProg s4 4#5 0#5 4#5 (by decide) 0
    rw [← hs5] at hs5_st
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_x4_0, hs5_reg⟩ := hs5_st
    have hs5_pc : s5.pc = cBase + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc0, hs4_pc]; exact pc_step cBase 4
    have hs5_mem : s5.mem = s0.mem := hs5_mem0.trans hs4_mem
    have hs5_run : s5.status = .Running := hs5_run0.trans hs4_run
    have hs5_sp : s5.sp = s0.sp := hs5_sp0.trans hs4_sp
    have hs5_x4 : s5.readReg64 (.gpr 4#5) = addr (GetValidatorChurnLimit.validatorAddr m cArgs 0) := by
      rw [hs5_x4_0, hs4_reg 0#5 (by decide), hs3_x0, hs4_reg 4#5 (by decide), hs3_x4]
      apply BitVec.eq_of_toNat_eq
      unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
      rw [addr, addr, BitVec.shiftLeft_zero, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      simp [GetValidatorChurnLimit.validatorsPartOffset, Nat.add_mod]
    -- 5: movz x6, #0
    have hf5 : cProg.fetchMem s5.mem s5.pc = some cMovZeroAcc := by
      rw [hs5_pc, hs5_mem, cFetchAt cBase cArgs.preset s0.mem hlod 5 (by rw [hpr]; decide)]
      simp only [hpr]; exact cDec_n5
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = cProg.evalInst cMovZeroAcc s5 := ⟨_, rfl⟩
    have hs6_st := step_movz cProg s5 6#5 (by decide) 0#16 0
    rw [← hs6] at hs6_st
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, _, _, hs6_reg⟩ := hs6_st
    have hs6_pc : s6.pc = cBase + BitVec.ofNat 64 (4 * cLoopBase cArgs.preset) := by
      rw [hs6_pc0, hs5_pc, hpr]; exact pc_step cBase 5
    have hs6_mem : s6.mem = s0.mem := hs6_mem0.trans hs5_mem
    have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
    have hs6_sp : s6.sp = s0.sp := hs6_sp0.trans hs5_sp
    have hw : ∀ f evsTail,
        (DWalk cProg Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv 0 s6 f evsTail ∧
         DWalk cProg mkEvent 0 s6 f evsTail) →
        (DWalk cProg Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv 0 s0 f
          ([Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cLdrSlot s0,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cnLsrSlot s1,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cnLdrPtr s2,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cnLdrCnt s3,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cAddBase s4,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cMovZeroAcc s5] ++ evsTail) ∧
         DWalk cProg mkEvent 0 s0 f
          ([Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cLdrSlot s0,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cnLsrSlot s1,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cnLdrPtr s2,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cnLdrCnt s3,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cAddBase s4,
            Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cMovZeroAcc s5] ++ evsTail)) :=
      fun _ _ htail =>
        dwalk_dual_step hrun0 hf0 rfl rfl hs1
        (dwalk_dual_step hs1_run hf1 rfl rfl hs2
        (dwalk_dual_step hs2_run hf2 rfl rfl hs3
        (dwalk_dual_step hs3_run hf3 rfl rfl hs4
        (dwalk_dual_step hs4_run hf4 rfl rfl hs5
        (dwalk_dual_step hs5_run hf5 rfl rfl hs6 htail)))))
    have hev0 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cLdrSlot s0 =
        ⟨s0.pc, s0.sp, [⟨false, addr (cArgs.state + GetValidatorChurnLimit.beaconStateSlotOffset), 8⟩], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses, evalAddrMode,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hea_slot]
    have hev1 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cnLsrSlot s1 = ⟨s1.pc, s0.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs1_sp]
    have hev2 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cnLdrPtr s2 =
        ⟨s2.pc, s0.sp, [⟨false, addr (cArgs.state + GetValidatorChurnLimit.validatorsOffset cArgs.preset), 8⟩], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses, evalAddrMode,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hea2, hs2_sp]
    have hev3 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cnLdrCnt s3 =
        ⟨s3.pc, s0.sp, [⟨false, addr (cArgs.state + GetValidatorChurnLimit.validatorsCountOffset cArgs.preset), 8⟩], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses, evalAddrMode,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hea3, hs3_sp]
    have hev4 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cAddBase s4 = ⟨s4.pc, s0.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs4_sp]
    have hev5 : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cMovZeroAcc s5 = ⟨s5.pc, s0.sp, [], none⟩ := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv, dataAccesses,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.callTarget]; rw [hs5_sp]
    have hlen_n : [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cLdrSlot s0,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cnLsrSlot s1,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cnLdrPtr s2,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cnLdrCnt s3,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cAddBase s4,
        Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv cMovZeroAcc s5].length = cLoopBase cArgs.preset := by
      rw [hpr]; rfl
    rw [← hpr]
    refine ⟨s6, _, hw, ?_, hlen_n, fun ev hev => ?_, hs6_run, hs6_pc, hs6_mem, hs6_sp,
      ?_, ?_, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, hev0, hev1, hev2, hev3, hev4, hev5,
        List.cons_append, List.nil_append]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hev0, hev1, hev2, hev3, hev4, hev5]
    · rw [hs6_reg 1#5 (by decide), hs5_reg 1#5 (by decide), hs4_reg 1#5 (by decide),
        hs3_reg 1#5 (by decide), hs2_reg 1#5 (by decide), hs1_reg 1#5 (by decide), hx1]
    · rw [hs6_reg 2#5 (by decide), hs5_reg 2#5 (by decide), hs4_reg 2#5 (by decide),
        hs3_reg 2#5 (by decide), hs2_reg 2#5 (by decide), hs1_reg 2#5 (by decide), hx2]
    · rw [hs6_reg 4#5 (by decide), hs5_x4]
    · rw [hs6_reg 5#5 (by decide), hs5_reg 5#5 (by decide), hs4_x5]

private theorem callee_trace_info {cBase : BitVec 64} {m : Lantern.Reference.Memory}
    {cArgs : GetValidatorChurnLimit.Args} {s0 f : Arm64.State} {evs : List Event}
    (hent : GetValidatorChurnLimit.entry m cArgs)
    (hmem0 : ∀ p, s0.mem.read8 p = m p)
    (hcanR_st : ∀ p, Within cArgs.state (GetValidatorChurnLimit.beaconStateMinBytes cArgs.preset) p → s0.mem.canRead p 1 = true)
    (hcanR_part : ∀ p, Within (cArgs.state + GetValidatorChurnLimit.validatorsPartOffset m cArgs)
      (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m cArgs) p → s0.mem.canRead p 1 = true)
    (hcanR_cfg : ∀ p, Within cArgs.config GetValidatorChurnLimit.configSize p → s0.mem.canRead p 1 = true)
    (hcanW_out : s0.mem.canWrite (addr cArgs.out) 8 = true)
    (hlod : (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList).CodeLoaded s0.mem)
    (hdataApart : ∀ p, Within cArgs.out 8 p →
      ¬Within cBase.toNat (4 * (cPresetWords cArgs.preset).size) p)
    (hrun0 : s0.status = .Running)
    (hpc0 : s0.pc = cBase)
    (hx0 : s0.readReg64 (.gpr 0#5) = addr cArgs.state)
    (hx1 : s0.readReg64 (.gpr 1#5) = addr cArgs.config)
    (hx2 : s0.readReg64 (.gpr 2#5) = addr cArgs.out)
    (hwalk : DWalk (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList)
      Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv 0 s0 f evs) :
    DWalk (Arm64.Program.ofWords cBase (cPresetWords cArgs.preset).toList) mkEvent 0 s0 f evs ∧
    evs.flatMap Event.accesses = cFullAccesses m cArgs ∧
    evs.length = cLoopBase cArgs.preset + 9 + 9 * GetValidatorChurnLimit.validatorsCount m cArgs ∧
    (∀ ev ∈ evs, ev.target = none ∧ ev.low = s0.sp) ∧
    f.status = .Running ∧
    (∀ p, f.mem.perm p = s0.mem.perm p) ∧
    (∀ p, s0.mem.isLazyFree p = false → f.mem.isLazyFree p = false) := by
  rcases hent with ⟨_, hfit_st, _, _, hfit_part, _, hfit_cfg, hq_pos, _, hfit_out, _, _, _⟩
  obtain ⟨s_lp, evs_pre, hw_pre, hacc_pre, hlen_pre, hinfo_pre, hlp_run, hlp_pc, hlp_mem, hlp_sp,
      hlp_x1, hlp_x2, hlp_x4, hlp_x5⟩ :=
    cPrologue_eval cBase m cArgs s0 hfit_st hmem0 hcanR_st hlod hrun0 hpc0 hx0 hx1 hx2
  obtain ⟨f', evs_lp, hw_lp, hacc_lp, hlen_lp, hinfo_lp, hfrun_lp, hperm_lp, hlazy_lp⟩ :=
    cLoop_eval cBase m cArgs s0 hfit_part hfit_cfg hq_pos hfit_out hmem0 hcanR_part hcanR_cfg hcanW_out
      hlod hdataApart (GetValidatorChurnLimit.validatorsCount m cArgs) 0 s_lp (Nat.zero_add _)
      hlp_run hlp_pc hlp_mem hlp_x1 hlp_x2 hlp_x4 hlp_x5
  have hw_both := hw_pre f' evs_lp hw_lp
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw_both.1
  refine ⟨hw_both.2, ?_, ?_, ?_, hfrun_lp, hperm_lp, hlazy_lp⟩
  · simp only [List.flatMap_append, hacc_pre, hacc_lp, cFullAccesses, List.append_assoc]
  · simp only [List.length_append, hlen_pre, hlen_lp]; omega
  · intro ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact hinfo_pre ev h1
    · exact ⟨(hinfo_lp ev h2).1, (hinfo_lp ev h2).2.trans hlp_sp⟩

/-! ### Caller Prefix & Full Function Evaluation -/

private structure CallerPre (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) where
  cBase : BitVec 64
  s1 : Arm64.State
  s2 : Arm64.State
  s3 : Arm64.State
  s4 : Arm64.State
  fc : Arm64.State
  evsPre : List Event
  hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base cBase)
  hReach : CallReach (e.base + 16#64) cBase
  hCName : e.calleeName cBase = "lantern_get_validator_churn_limit"
  hText : e.textBytes = bytes0.size
  hMkEv : e.mkEvent = mkEvent
  hsp48 : 48 ≤ e.state.sp.toNat
  hspAligned : ((e.state.sp - 48#64) &&& 15#64 == 0#64) = true
  hfc_run : fc.status = .Running
  hfc_pc : fc.pc = e.base + 20#64
  hfc_sp : fc.sp = e.state.sp - 48#64
  hfc_perm : ∀ p, fc.mem.perm p = e.state.mem.perm p
  hfc_lazy : ∀ p, e.state.mem.isLazyFree p = false → fc.mem.isLazyFree p = false
  hfc_mem_outside : ∀ p, ¬stack e p → fc.mem.read8 p = m p
  hfc_load : e.prog.CodeLoaded fc.mem
  hfc_read_x29 : fc.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29)
  hfc_read_x30 : fc.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 30)
  hfc_read_cfg : fc.mem.read64 (e.state.sp - 32#64) = addr a.config
  hfc_read_out : fc.mem.read64 (e.state.sp - 24#64) = addr a.out
  hfc_read_tmp : fc.mem.read64 (e.state.sp - 16#64) = BitVec.ofNat 64 (expectedChurnLimit m a)
  hfc_saved : ∀ k, 18 ≤ k → k ≤ 28 → fc.readReg64 (argReg k) = e.state.readReg64 (argReg k)
  hw_lift : ∀ f evsTail, DWalk e.prog e.mkEvent 0 fc f evsTail → DWalk e.prog e.mkEvent 0 e.state f (evsPre ++ evsTail)
  hPre_len : evsPre.length = 5 + (cLoopBase a.preset + 9 + 9 * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a))
  hPre_accesses : evsPre.flatMap Event.accesses =
    [⟨true, e.state.sp - 48#64, 8⟩, ⟨true, e.state.sp - 40#64, 8⟩,
     ⟨true, e.state.sp - 32#64, 8⟩, ⟨true, e.state.sp - 24#64, 8⟩] ++
    cFullAccesses m (toChurnArgs a (e.state.sp - 16#64).toNat)
  hPre_calls : evsPre.filterMap (fun ev => ev.target.map e.calleeName) = ["lantern_get_validator_churn_limit"]
  hPre_low : ∀ ev ∈ evsPre, (e.state.sp - ev.low).toNat ≤ 48

private theorem caller_pre (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFix : fixEnv e)
    (hcp : HasCalleePreset e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    Nonempty (CallerPre e m a) := by
  have hEnt_orig := hEnt
  rcases hEnt with ⟨_, hfit_st, _, _, hfit_part, _, hfit_cfg, hq_pos, _, hfit_out, _, _, _⟩
  change Fits a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) at hfit_st
  change Fits (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a))
    (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) at hfit_part
  change Fits a.config GetValidatorChurnLimit.configSize at hfit_cfg
  have hfit_cfg_nat : a.config + 1928 ≤ 2 ^ 64 := hfit_cfg
  change Fits a.out 8 at hfit_out
  rcases hFix with ⟨hText, hEntry, hMkEv⟩
  rcases hcp with ⟨cBase, hProg, hReach, hCName, hCLoad0, hCApartStack⟩
  have hfetchAt := caller_fetchAt hProg
  have hsp48 : 48 ≤ e.state.sp.toNat := hadm.stackRoom
  have hspAligned_chk : checkRegSPAligned e.state .sp = true := by
    unfold checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hadm.spAligned]; rfl
  have hsp48_aligned : ((e.state.sp - 48#64) &&& 15#64 == 0#64) = true :=
    bv64_sub48_aligned e.state.sp hsp48 hadm.spAligned
  have hstackBytes : e.stackBytes = 48 := hadm.stackBytes
  have hstackIn : ∀ j < 48, stack e (e.state.sp - 48#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hstackBytes]
    rw [bv64_sub48_add_j_toNat e.state.sp hsp48 j hj]; omega
  let s0 := e.state
  have hpc0 : s0.pc = e.base := by simpa [hEntry] using hadm.pc
  have hx0_0 : s0.readReg64 (argReg 0) = addr a.state := by
    simpa [argsList, GetValidatorActivationChurnLimit.argsList] using hadm.argRegs 0 (by simp [argsList, GetValidatorActivationChurnLimit.argsList])
  have hx1_0 : s0.readReg64 (argReg 1) = addr a.config := by
    simpa [argsList, GetValidatorActivationChurnLimit.argsList] using hadm.argRegs 1 (by simp [argsList, GetValidatorActivationChurnLimit.argsList])
  have hx2_0 : s0.readReg64 (argReg 2) = addr a.out := by
    simpa [argsList, GetValidatorActivationChurnLimit.argsList] using hadm.argRegs 2 (by simp [argsList, GetValidatorActivationChurnLimit.argsList])
  -- Step 0: stp x29, x30, [sp, #-48]!
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0, ← BitVec.add_zero e.base]; exact hfetchAt ⟨0, by omega⟩ s0.mem (hProg ▸ hadm.loaded) i0 dec0
  have hcw0_a : s0.mem.canWrite (s0.sp - 48#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 48#64) fun j hj => by
      have ha : s0.sp - 48#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (0 + j) := by simp
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (0 + j) (by omega))).2
  have hcw0_b : s0.mem.canWrite (s0.sp - 40#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 40#64) fun j hj => by
      have ha : s0.sp - 40#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (8 + j) := bv64_sub_add_j s0.sp 48 40 8 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (8 + j) (by omega))).2
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)))).writeReg64 .sp (s0.sp - 48#64)).advancePC) := by
    rw [hs1_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i0, execStp]
    have hspA : checkAddrSPAligned s0 (.PreIndex .sp (-48#64)) = true := hspAligned_chk
    have hea : evalAddrMode s0 (.PreIndex .sp (-48#64)) = (s0.sp - 48#64, some (.sp, s0.sp - 48#64)) := by
      dsimp only [evalAddrMode, State.readReg64]; rw [show s0.sp + -48#64 = s0.sp - 48#64 from by bv_omega]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      bv64_sub48_add8, hcw0_a, hcw0_b, Arm64.Memory.writeSized]
    rfl
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hadm.running
  have hs1_pc : s1.pc = e.base + 4#64 := by rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem, hpc0]
  have hs1_sp : s1.sp = s0.sp - 48#64 := by rw [hs1_eq]; rfl
  have hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)) := by rw [hs1_eq]; rfl
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs1_mem_eq, perm_write64, perm_write64]
  have hs1_lazy : ∀ p, s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := by
    intro p hp; rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hs1_mem_outside : ∀ p, ¬stack e p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne1 : ∀ k < 8, p ≠ s0.sp - 48#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by rw [heq]; exact hstackIn k (by omega))
    have hne2 : ∀ k < 8, p ≠ s0.sp - 40#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by
        have ha : s0.sp - 40#64 + BitVec.ofNat 64 k = s0.sp - 48#64 + BitVec.ofNat 64 (8 + k) := bv64_sub_add_j s0.sp 48 40 8 k rfl
        rw [heq, ha]; exact hstackIn (8 + k) (by omega))
    rw [hs1_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne2, read8_write64_ne_of_forall _ _ _ _ hne1]
  have hs1_load : e.prog.CodeLoaded s1.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hs1_perm hs1_lazy
    apply hs1_mem_outside
    have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
      have hb : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen : e.prog.code.length = bytes0.size := by rw [hProg, ofWords_code_length]; rfl
      unfold image Within; rw [hb]
      have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        have hpl := hadm.placed; rw [hText] at hpl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
      rw [htoNat, hText]; rw [hlen] at hi; omega
    exact fun hst => (hadm.stackApart _ hst).1 himg
  -- Step 1: mov x29, sp
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc]; exact hfetchAt ⟨1, by omega⟩ s1.mem (hProg ▸ hs1_load) i1 dec1
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
    rw [hs2_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by
    rw [hs2_eq]; simp only [State.advancePC, State.writeReg64, hs1_pc]; exact bv64_add_add e.base 4#64 4#64 8#64 rfl
  have hs2_sp : s2.sp = s0.sp - 48#64 := by rw [hs2_eq]; exact hs1_sp
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  -- Step 2: stp x1, x2, [sp, #16]
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_pc]; exact hfetchAt ⟨2, by omega⟩ s2.mem (hProg ▸ (hs2_mem ▸ hs1_load)) i2 dec2
  have hs2_sp_aligned : checkAddrSPAligned s2 (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; change s2.spAligned = true
    unfold Arm64.State.spAligned; rw [hs2_sp]; exact hsp48_aligned
  have hcw2_a : s2.mem.canWrite (s0.sp - 32#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 32#64) fun j hj => by
      have ha : s0.sp - 32#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (16 + j) := bv64_sub_add_j s0.sp 48 32 16 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (16 + j) (by omega))).2
  have hcw2_b : s2.mem.canWrite (s0.sp - 24#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 24#64) fun j hj => by
      have ha : s0.sp - 24#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (24 + j) := bv64_sub_add_j s0.sp 48 24 24 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (24 + j) (by omega))).2
  have hs2_x0 : s2.readReg64 (argReg 0) = addr a.state := by
    rw [hs2_eq, readReg64_advancePC]
    change (s1.writeReg64 (.gpr 29#5) s1.sp).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide), hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx0_0
  have hs2_x1 : s2.readReg64 (argReg 1) = addr a.config := by
    rw [hs2_eq, readReg64_advancePC]
    change (s1.writeReg64 (.gpr 29#5) s1.sp).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide), hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx1_0
  have hs2_x2 : s2.readReg64 (argReg 2) = addr a.out := by
    rw [hs2_eq, readReg64_advancePC]
    change (s1.writeReg64 (.gpr 29#5) s1.sp).readReg64 (.gpr 2#5) = _
    rw [writeReg64_readReg64_diff _ 29#5 2#5 _ (by decide), hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx2_0
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = (s2.setMem ((s2.mem.write64 (s0.sp - 32#64) (addr a.config)).write64
      (s0.sp - 24#64) (addr a.out))).advancePC := by
    rw [hs3_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i2, execStp]
    have hea : evalAddrMode s2 (.Offset .sp 16#64) = (s0.sp - 32#64, none) := by
      simp only [evalAddrMode, State.readReg64, hs2_sp, bv64_sub48_add16]
    have hx1' : s2.readReg64 (.gpr 1#5) = addr a.config := hs2_x1
    have hx2' : s2.readReg64 (.gpr 2#5) = addr a.out := hs2_x2
    simp only [hs2_sp_aligned, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      bv64_sub32_add8, hx1', hx2', hcw2_a, hcw2_b, Arm64.Memory.writeSized]
    rfl
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + 12#64 := by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem, hs2_pc]; exact bv64_add_add e.base 8#64 4#64 12#64 rfl
  have hs3_sp : s3.sp = s0.sp - 48#64 := by rw [hs3_eq]; exact hs2_sp
  have hs3_mem_eq : s3.mem = (s2.mem.write64 (s0.sp - 32#64) (addr a.config)).write64
      (s0.sp - 24#64) (addr a.out) := by rw [hs3_eq]; rfl
  have hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs3_mem_eq, perm_write64, perm_write64, hs2_mem, hs1_perm]
  have hs3_lazy : ∀ p, s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false := by
    intro p hp; rw [hs3_mem_eq]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs2_mem ▸ hs1_lazy p hp))
  have hs3_mem_outside : ∀ p, ¬stack e p → s3.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne1 : ∀ k < 8, p ≠ s0.sp - 32#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by
        have ha : s0.sp - 32#64 + BitVec.ofNat 64 k = s0.sp - 48#64 + BitVec.ofNat 64 (16 + k) := bv64_sub_add_j s0.sp 48 32 16 k rfl
        rw [heq, ha]; exact hstackIn (16 + k) (by omega))
    have hne2 : ∀ k < 8, p ≠ s0.sp - 24#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by
        have ha : s0.sp - 24#64 + BitVec.ofNat 64 k = s0.sp - 48#64 + BitVec.ofNat 64 (24 + k) := bv64_sub_add_j s0.sp 48 24 24 k rfl
        rw [heq, ha]; exact hstackIn (24 + k) (by omega))
    rw [hs3_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne2,
      read8_write64_ne_of_forall _ _ _ _ hne1, hs2_mem, hs1_mem_outside p hp]
  have hs3_load : e.prog.CodeLoaded s3.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hs3_perm hs3_lazy
    apply hs3_mem_outside
    have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
      have hb : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen : e.prog.code.length = bytes0.size := by rw [hProg, ofWords_code_length]; rfl
      unfold image Within; rw [hb]
      have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        have hpl := hadm.placed; rw [hText] at hpl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
      rw [htoNat, hText]; rw [hlen] at hi; omega
    exact fun hst => (hadm.stackApart _ hst).1 himg
  -- Step 3: add x2, sp, #32
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc]; exact hfetchAt ⟨3, by omega⟩ s3.mem (hProg ▸ hs3_load) i3 dec3
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hs4_eq : s4 = (s3.writeReg64 (.gpr 2#5) (s0.sp - 16#64)).advancePC := by
    rw [hs4_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3, execAddSubImm]
    have hadd : s3.sp + 32#64 = s0.sp - 16#64 := by rw [hs3_sp]; exact bv64_sub48_add32 s0.sp
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res,
      State.writeReg, State.writeReg64, State.advancePC,
      show BitVec.zeroExtend 64 (32#12 : BitVec 12) = 32#64 from rfl, hadd]
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + 16#64 := by
    rw [hs4_eq]; simp only [State.advancePC, State.writeReg64, hs3_pc]; exact bv64_add_add e.base 12#64 4#64 16#64 rfl
  have hs4_sp : s4.sp = s0.sp - 48#64 := by rw [hs4_eq]; exact hs3_sp
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; rfl
  have hs4_load : e.prog.CodeLoaded s4.mem := hs4_mem ▸ hs3_load
  -- Step 4: bl cBase
  let i4 : Arm64.Instr := .bl ((callImm (e.base + 16#64) cBase).signExtend 64 <<< 2)
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hs4_pc]
    exact hfetchAt ⟨4, by omega⟩ s4.mem (hProg ▸ hs4_load) _ (decode_blWord _)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 30#5) (e.base + 20#64)).setPC cBase := by
    rw [hs5_def]; dsimp only [i4, Arm64.Program.evalInst, execInstWithSvc]
    have hpc_off : e.base + 16#64 + ((callImm (e.base + 16#64) cBase).signExtend 64 <<< 2) = cBase := hReach
    have hret_off : e.base + 16#64 + 4#64 = e.base + 20#64 := bv64_add_add e.base 16#64 4#64 20#64 rfl
    rw [hs4_pc, hpc_off, hret_off]
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_pc : s5.pc = cBase := by rw [hs5_eq]; rfl
  have hs5_sp : s5.sp = s0.sp - 48#64 := by rw [hs5_eq]; exact hs4_sp
  have hs5_mem : s5.mem = s3.mem := by rw [hs5_eq]; exact hs4_mem
  have hs5_x0 : s5.readReg64 (argReg 0) = addr a.state := by
    rw [hs5_eq, readReg64_setPC]
    change (s4.writeReg64 (.gpr 30#5) (e.base + 20#64)).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide), hs4_eq, readReg64_advancePC]
    change (s3.writeReg64 (.gpr 2#5) (s0.sp - 16#64)).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ 2#5 0#5 _ (by decide), hs3_eq, readReg64_advancePC]
    exact hs2_x0
  have hs5_x1 : s5.readReg64 (argReg 1) = addr a.config := by
    rw [hs5_eq, readReg64_setPC]
    change (s4.writeReg64 (.gpr 30#5) (e.base + 20#64)).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide), hs4_eq, readReg64_advancePC]
    change (s3.writeReg64 (.gpr 2#5) (s0.sp - 16#64)).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_diff _ 2#5 1#5 _ (by decide), hs3_eq, readReg64_advancePC]
    exact hs2_x1
  have hs5_x2 : s5.readReg64 (argReg 2) = s0.sp - 16#64 := by
    rw [hs5_eq, readReg64_setPC]
    change (s4.writeReg64 (.gpr 30#5) (e.base + 20#64)).readReg64 (.gpr 2#5) = _
    rw [writeReg64_readReg64_diff _ 30#5 2#5 _ (by decide), hs4_eq, readReg64_advancePC]
    exact writeReg64_readReg64_same _ 2#5 (by decide) _
  have hs5_x30 : s5.readReg64 (argReg 30) = e.base + 20#64 := by
    rw [hs5_eq, readReg64_setPC]
    exact writeReg64_readReg64_same _ 30#5 (by decide) _
  -- Prepare callee invocation: lantern_get_validator_churn_limit
  let tmpOut : Nat := (s0.sp - 16#64).toNat
  let cArgs : GetValidatorChurnLimit.Args := toChurnArgs a tmpOut
  have htmpOut_addr : addr tmpOut = s0.sp - 16#64 := by
    dsimp only [addr, tmpOut]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have htmpOut_lt : tmpOut < 2 ^ 64 := (s0.sp - 16#64).isLt
  have htmpOut_fit : Fits tmpOut 8 := by
    unfold Fits; dsimp only [tmpOut]; rw [bv64_sub16_toNat s0.sp hsp48]; omega
  have htmpOut_stack : ∀ p, Within tmpOut 8 p → stack e p := by
    intro p hp; unfold Within tmpOut at hp
    rw [bv64_sub16_toNat s0.sp hsp48] at hp
    unfold stack; rw [hstackBytes]; dsimp only [s0] at *; omega
  have hpart_off_eq : GetValidatorChurnLimit.validatorsPartOffset s5.mem.read8 cArgs =
      GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a) := by
    apply u64At_eq_of_agree; intro j hj
    rw [hs5_mem, hs3_mem_outside _ (fun hst => (hadm.stackApart _ hst).2.1 (Or.inl (by
      have h1 : GetValidatorChurnLimit.validatorsOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      dsimp only [cArgs, toChurnArgs]; unfold Within; unfold Fits at hfit_st
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega))), hadm.memory _]
  have hpart_cnt_eq : GetValidatorChurnLimit.validatorsCount s5.mem.read8 cArgs =
      GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := by
    apply u64At_eq_of_agree; intro j hj
    rw [hs5_mem, hs3_mem_outside _ (fun hst => (hadm.stackApart _ hst).2.1 (Or.inl (by
      have h1 : GetValidatorChurnLimit.validatorsCountOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      dsimp only [cArgs, toChurnArgs]; unfold Within; unfold Fits at hfit_st
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega))), hadm.memory _]
  have hquot_eq : GetValidatorChurnLimit.churnLimitQuotient s5.mem.read8 cArgs =
      GetValidatorChurnLimit.churnLimitQuotient m (toChurnArgs a) := by
    apply u64At_eq_of_agree; intro j hj
    rw [hs5_mem, hs3_mem_outside _ (fun hst => (hadm.stackApart _ hst).2.1 (Or.inr (Or.inr (by
      have h1 : GetValidatorChurnLimit.churnLimitQuotientOffset + 8 ≤ GetValidatorChurnLimit.configSize := by decide
      dsimp only [cArgs, toChurnArgs]; unfold Within; unfold Fits at hfit_cfg
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega)))), hadm.memory _]
  have hCEnt_s5 : GetValidatorChurnLimit.entry s5.mem.read8 cArgs := by
    refine ⟨hEnt_orig.1, hfit_st, ?_, ?_, ?_, hEnt_orig.2.2.2.2.2.1, hfit_cfg, ?_, ?_, htmpOut_fit, ?_, ?_, ?_⟩
    · rw [hpart_off_eq]; exact hEnt_orig.2.2.1
    · rw [hpart_off_eq]; exact hEnt_orig.2.2.2.1
    · rw [hpart_off_eq, hpart_cnt_eq]; exact hfit_part
    · rw [hquot_eq]; exact hq_pos
    · exact bv64_sub16_aligned8 s0.sp hsp48 hadm.spAligned
    · have hst_pos : 0 < GetValidatorChurnLimit.beaconStateMinBytes a.preset := by cases a.preset <;> decide
      exact apart_of_not_both_within htmpOut_fit hfit_st (by omega) hst_pos
        (fun p hp1 hp2 => (hadm.stackApart p (htmpOut_stack p hp1)).2.1 (Or.inl hp2))
    · rw [hpart_off_eq, hpart_cnt_eq]
      by_cases hcz : GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) = 0
      · rw [hcz, Nat.mul_zero]
        have htmp_al : tmpOut % 8 = 0 := bv64_sub16_aligned8 s0.sp hsp48 hadm.spAligned
        have hsa_al : a.state % 8 = 0 := hEnt_orig.1
        have hvpo_al : GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a) % 8 = 0 := hEnt_orig.2.2.1
        change Apart tmpOut 8 (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a)) 0
        exact apart_zero_of_mod8 htmp_al (by omega)
      · have hhk : 0 < GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := by
          unfold GetValidatorChurnLimit.validatorMemBytes; omega
        exact apart_of_not_both_within htmpOut_fit hfit_part (by omega) hhk
          (fun p hp1 hp2 => (hadm.stackApart p (htmpOut_stack p hp1)).2.1 (Or.inr (Or.inl hp2)))
    · exact apart_of_not_both_within htmpOut_fit hfit_cfg (by omega) (by decide)
        (fun p hp1 hp2 => (hadm.stackApart p (htmpOut_stack p hp1)).2.1 (Or.inr (Or.inr hp2)))
  have hCEnt_m : GetValidatorChurnLimit.entry m cArgs := by
    have hpo_m : GetValidatorChurnLimit.validatorsPartOffset m cArgs = GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a) := rfl
    have hvc_m : GetValidatorChurnLimit.validatorsCount m cArgs = GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := rfl
    refine ⟨hEnt_orig.1, hfit_st, hEnt_orig.2.2.1, hEnt_orig.2.2.2.1, hfit_part, hEnt_orig.2.2.2.2.2.1,
      hfit_cfg, hq_pos, bv64_sub16_aligned8 s0.sp hsp48 hadm.spAligned, htmpOut_fit, ?_, ?_, ?_⟩
    · have hst_pos : 0 < GetValidatorChurnLimit.beaconStateMinBytes a.preset := by cases a.preset <;> decide
      exact apart_of_not_both_within htmpOut_fit hfit_st (by omega) hst_pos
        (fun p hp1 hp2 => (hadm.stackApart p (htmpOut_stack p hp1)).2.1 (Or.inl hp2))
    · rw [hpo_m, hvc_m]
      by_cases hcz : GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) = 0
      · rw [hcz, Nat.mul_zero]
        have htmp_al : tmpOut % 8 = 0 := bv64_sub16_aligned8 s0.sp hsp48 hadm.spAligned
        have hsa_al : a.state % 8 = 0 := hEnt_orig.1
        have hvpo_al : GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a) % 8 = 0 := hEnt_orig.2.2.1
        change Apart tmpOut 8 (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a)) 0
        exact apart_zero_of_mod8 htmp_al (by omega)
      · have hhk : 0 < GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := by
          unfold GetValidatorChurnLimit.validatorMemBytes; omega
        exact apart_of_not_both_within htmpOut_fit hfit_part (by omega) hhk
          (fun p hp1 hp2 => (hadm.stackApart p (htmpOut_stack p hp1)).2.1 (Or.inr (Or.inl hp2)))
    · exact apart_of_not_both_within htmpOut_fit hfit_cfg (by omega) (by decide)
        (fun p hp1 hp2 => (hadm.stackApart p (htmpOut_stack p hp1)).2.1 (Or.inr (Or.inr hp2)))
  let cProg := Arm64.Program.ofWords cBase (cPresetWords a.preset).toList
  have hCLoad5 : cProg.CodeLoaded s5.mem := by
    rw [hs5_mem]
    refine codeLoaded_of_mem_eq hCLoad0 (fun i hi => ?_) hs3_perm hs3_lazy
    apply hs3_mem_outside
    apply hCApartStack
    have hlen : cProg.code.length = 4 * (cPresetWords a.preset).size := by simp [cProg, ofWords_code_length]
    have hfitC : cBase.toNat + 4 * (cPresetWords a.preset).size ≤ 2 ^ 64 := by
      have hcl := hCLoad0; rw [Arm64.Program.CodeLoaded] at hcl
      have h2 : cBase.toNat + cProg.code.length ≤ 2 ^ 64 := hcl.2.1; rwa [hlen] at h2
    have hlt_i : i < 4 * (cPresetWords a.preset).size := by rwa [← hlen]
    have hi_264 : i < 2 ^ 64 := by
      have : 4 * (cPresetWords a.preset).size < 2 ^ 64 := by cases a.preset <;> decide
      omega
    have hsum_264 : cBase.toNat + i < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_i _) hfitC
    have hbl : cProg.base = cBase := rfl
    rw [hbl]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi_264, Nat.mod_eq_of_lt hsum_264]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hlt_i _⟩
  have hCDataApart : ∀ p, Within tmpOut 8 p → ¬Within cBase.toNat (4 * (cPresetWords a.preset).size) p :=
    fun p hp1 hp2 => hCApartStack p hp2 (htmpOut_stack p hp1)
  let eC : Contract.Env :=
    { state := s5
      base := cBase
      textBytes := 4 * (cPresetWords a.preset).size
      entryOffset := 0
      prog := cProg
      mkEvent := Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.mkEv
      stackBytes := 0
      calleeName := fun _ => "" }
  have hCAgree : ∀ p, GetValidatorChurnLimit.readable s5.mem.read8 cArgs p → s5.mem.read8 p = m p := by
    intro p hp
    have hp' : spec.readable m a p := by
      dsimp only [spec, GetValidatorActivationChurnLimit.readable, GetValidatorChurnLimit.readable] at hp ⊢
      rwa [hpart_off_eq, hpart_cnt_eq] at hp
    rw [hs5_mem, hs3_mem_outside p (fun hst => (hadm.stackApart p hst).2.1 hp'), hadm.memory p]
  have hCAdm : Lantern.ARM64.lantern_get_validator_churn_limit.machine.admissible eC s5.mem.read8 cArgs := by
    let vC : Lantern.Models.ARM64.lantern_get_validator_churn_limit.Variant :=
      match a.preset with
      | .mainnet => ⟨none, .mainnet, some .phase0, 0⟩
      | .minimal => ⟨none, .minimal, some .phase0, 1⟩
    have hvC_in : vC ∈ Lantern.Models.ARM64.lantern_get_validator_churn_limit.variants := by
      cases hpr : a.preset <;> simp [vC, hpr] <;> decide
    have hvC_pre : vC.preset = a.preset := by cases hpr : a.preset <;> simp [vC, hpr]
    have hvC_words : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.variantWords vC = cPresetWords a.preset := by
      cases hpr : a.preset <;> simp [vC, hpr] <;> rfl
    have hCImg : Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.HasImage eC vC := by
      dsimp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.HasImage, eC]
      rw [hvC_words]; exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨⟨⟨vC, hvC_in, hCImg⟩, ?_⟩, ⟨vC, hvC_in, hvC_pre, hCImg⟩⟩
    · refine
        { loaded := hCLoad5
          placed := by
            change cBase.toNat + 4 * (cPresetWords a.preset).size ≤ 2 ^ 64
            have hcl := hCLoad5; rw [Arm64.Program.CodeLoaded] at hcl
            have hlen : cProg.code.length = 4 * (cPresetWords a.preset).size := by simp [cProg, ofWords_code_length]
            rw [← hlen]; exact hcl.2.1
          running := hs5_run
          pc := by simp [eC, hs5_pc]
          memory := fun _ => rfl
          argCount := by simp [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.argsList,
            GetValidatorChurnLimit.argsList]
          argRegs := fun i hi => by
            have hi3 : i < 3 := by simp [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.argsList,
              GetValidatorChurnLimit.argsList] at hi; exact hi
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
            · simpa [eC, cArgs, toChurnArgs, Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.argsList,
                GetValidatorChurnLimit.argsList, argReg] using hs5_x0
            · simpa [eC, cArgs, toChurnArgs, Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.argsList,
                GetValidatorChurnLimit.argsList, argReg] using hs5_x1
            · simpa [eC, cArgs, toChurnArgs, Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.argsList,
                GetValidatorChurnLimit.argsList, argReg, htmpOut_addr] using hs5_x2
          argFit := fun x hx => by
            simp only [Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.argsList,
              GetValidatorChurnLimit.argsList, cArgs, toChurnArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · unfold Fits at hfit_st; have hpos : 0 < GetValidatorChurnLimit.beaconStateMinBytes a.preset := by cases a.preset <;> decide
              omega
            · unfold Fits GetValidatorChurnLimit.configSize at hfit_cfg; omega
            · unfold Fits at htmpOut_fit; omega
          spAligned := by
            dsimp only [eC]; rw [hs5_sp, bv64_sub48_toNat s0.sp hsp48]
            have h16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
            omega
          stackBytes := rfl
          stackRoom := by
            dsimp only [eC, Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.spec, GetValidatorChurnLimit.spec]
            rw [hs5_sp, bv64_sub48_toNat s0.sp hsp48]; omega
          stackApart := fun p hp => by
            exfalso; unfold stack at hp
            change (s5.sp).toNat - 0 ≤ p.toNat ∧ p.toNat < (s5.sp).toNat at hp; omega
          dataApart := fun p hp hc => by
            apply hCDataApart p hp
            exact hc
          stackPerm := fun p hp => by
            exfalso; unfold stack at hp
            change (s5.sp).toNat - 0 ≤ p.toNat ∧ p.toNat < (s5.sp).toNat at hp; omega
          readPerm := fun p hp => by
            have hp' : spec.readable m a p := by
              dsimp only [spec, GetValidatorActivationChurnLimit.readable,
                Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.spec,
                GetValidatorChurnLimit.spec, GetValidatorChurnLimit.readable] at hp ⊢
              rwa [hpart_off_eq, hpart_cnt_eq] at hp
            rw [hs5_mem, canRead_of_perm_mono hs3_perm hs3_lazy]
            exact hadm.readPerm p hp'
          writePerm := fun p hp => by
            have hw' := hadm.stackPerm p (htmpOut_stack p hp)
            rw [hs5_mem]
            exact ⟨canRead_of_perm_mono hs3_perm hs3_lazy p 1 hw'.1,
              (canWrite_of_perm_eq hs3_perm p 1).trans hw'.2⟩ }
  obtain ⟨⟨fc, rc, evsC, hwalkC, hprojC⟩, hUniqueC⟩ :=
    Lantern.ARM64.lantern_get_validator_churn_limit.equal eC s5.mem.read8 cArgs hCEnt_s5 hCAdm
  have ⟨hGuarC0, hRetC⟩ := hUniqueC fc rc ⟨evsC, hwalkC, hprojC⟩
  have hGuarC := hprojC ▸ hGuarC0
  have hcanR_st5 : ∀ p, Within cArgs.state (GetValidatorChurnLimit.beaconStateMinBytes cArgs.preset) p → s5.mem.canRead p 1 = true := by
    intro p hp; rw [hs5_mem, canRead_of_perm_mono hs3_perm hs3_lazy]
    exact hadm.readPerm p (Or.inl hp)
  have hcanR_part5 : ∀ p, Within (cArgs.state + GetValidatorChurnLimit.validatorsPartOffset s5.mem.read8 cArgs)
      (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount s5.mem.read8 cArgs) p →
      s5.mem.canRead p 1 = true := by
    intro p hp; rw [hs5_mem, canRead_of_perm_mono hs3_perm hs3_lazy]
    exact hadm.readPerm p (Or.inr (Or.inl (by rwa [hpart_off_eq, hpart_cnt_eq] at hp)))
  have hcanR_cfg5 : ∀ p, Within cArgs.config GetValidatorChurnLimit.configSize p → s5.mem.canRead p 1 = true := by
    intro p hp; rw [hs5_mem, canRead_of_perm_mono hs3_perm hs3_lazy]
    exact hadm.readPerm p (Or.inr (Or.inr hp))
  have hcanW_out5 : s5.mem.canWrite (addr cArgs.out) 8 = true := by
    rw [hs5_mem, canWrite_of_perm_eq hs3_perm]
    exact canWrite8_of_canWrite1 s0.mem (addr tmpOut) (fun j hj => (hadm.stackPerm _ (htmpOut_stack _ (by
      unfold Within; unfold Fits at htmpOut_fit
      rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))).2)
  obtain ⟨hwC_mk, hC_acc, hC_len, hC_info, hfc_run, hPermC, hLazyC⟩ :=
    callee_trace_info hCEnt_s5 (fun _ => rfl) hcanR_st5 hcanR_part5 hcanR_cfg5 hcanW_out5 hCLoad5 hCDataApart
      hs5_run hs5_pc hs5_x0 hs5_x1 (hs5_x2.trans htmpOut_addr.symm) hwalkC
  -- Callee post-state properties
  have hfc_pc : fc.pc = e.base + 20#64 := by
    have h1 := hRetC.1
    change fc.pc = s5.readReg64 (argReg 30) at h1
    rw [h1, hs5_x30]
  have hfc_sp : fc.sp = s0.sp - 48#64 := by
    have h1 := hRetC.2.1
    change fc.sp = s5.sp at h1
    rw [h1, hs5_sp]
  have hfc_saved : ∀ k, 18 ≤ k → k ≤ 28 → fc.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    have hs5_k : s5.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
      rw [hs5_eq, readReg64_setPC]
      change (s4.writeReg64 (.gpr 30#5) (e.base + 20#64)).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30, hs4_eq, readReg64_advancePC]
      change (s3.writeReg64 (.gpr 2#5) (s0.sp - 16#64)).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [writeReg64_readReg64_diff _ 2#5 (BitVec.ofNat 5 k) _ hne2, hs3_eq, readReg64_advancePC]
      change (s2.readReg64 (.gpr (BitVec.ofNat 5 k))) = _
      rw [hs2_eq, readReg64_advancePC]
      change (s1.writeReg64 (.gpr 29#5) s1.sp).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29, hs1_eq, readReg64_advancePC]
      rfl
    by_cases hk18 : k = 18
    · subst hk18
      have hc18 : fc.readReg64 (argReg 18) = s5.readReg64 (argReg 18) := by
        simpa [eC] using hRetC.2.2.2
      exact hc18.trans hs5_k
    · have hck : fc.readReg64 (argReg k) = s5.readReg64 (argReg k) := by
        simpa [eC] using hRetC.2.2.1 k (by omega) (Nat.le_succ_of_le hk2)
      exact hck.trans hs5_k
  have hfc_perm : ∀ p, fc.mem.perm p = s0.mem.perm p := fun p => (hPermC p).trans (hs5_mem ▸ hs3_perm p)
  have hfc_lazy : ∀ p, s0.mem.isLazyFree p = false → fc.mem.isLazyFree p = false :=
    fun p hp => hLazyC p (hs5_mem ▸ hs3_lazy p hp)
  have hfc_mem_unch_s5 : ∀ p, ¬Within tmpOut 8 p → fc.mem.read8 p = s5.mem.read8 p := by
    intro p hnw
    exact hGuarC.unchanged p hnw (fun h => h) (by
      intro hst; change stack eC p at hst; unfold stack at hst; dsimp only [eC] at hst; omega)
  have hfc_mem_outside : ∀ p, ¬stack e p → fc.mem.read8 p = m p := by
    intro p hp
    have hnw : ¬Within tmpOut 8 p := fun hw => hp (htmpOut_stack p hw)
    rw [hfc_mem_unch_s5 p hnw, hs5_mem, hs3_mem_outside p hp, hadm.memory p]
  have hfc_load : e.prog.CodeLoaded fc.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hfc_perm hfc_lazy
    rw [hadm.memory (e.prog.base + BitVec.ofNat 64 i)]
    apply hfc_mem_outside
    have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
      have hb : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen : e.prog.code.length = bytes0.size := by rw [hProg, ofWords_code_length]; rfl
      unfold image Within; rw [hb]
      have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        have hpl := hadm.placed; rw [hText] at hpl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
      rw [htoNat, hText]; rw [hlen] at hi; omega
    exact fun hst => (hadm.stackApart _ hst).1 himg
  have hfc_read_low : ∀ (off : Nat), off + 8 ≤ 32 →
      fc.mem.read64 (s0.sp - 48#64 + BitVec.ofNat 64 off) =
        s5.mem.read64 (s0.sp - 48#64 + BitVec.ofNat 64 off) := by
    intro off hoff
    have hsame : ∀ j < 8, fc.mem.read8 ((s0.sp - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) =
        s5.mem.read8 ((s0.sp - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply hfc_mem_unch_s5
      unfold Within tmpOut
      have hsum32 : off + j < 32 := by omega
      rw [bv64_sub16_toNat s0.sp hsp48, bv64_sub48_add_j_toNat s0.sp hsp48 (off + j) (by omega)]
      intro ⟨hge, _⟩
      have h48 : 48 ≤ s0.sp.toNat := hsp48
      have h1 : s0.sp.toNat - 16 ≤ s0.sp.toNat - 48 + (off + j) := hge
      omega
    unfold Arm64.Memory.read64; dsimp only
    have h0 : fc.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 off + 0#64) =
        s5.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 off + 0#64) := by simpa using hsame 0 (by omega)
    rw [h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
      hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
  have hfc_read_x29 : fc.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := by
    have h1 := hfc_read_low 0 (by omega)
    simp only [BitVec.add_zero] at h1
    rw [h1, hs5_mem, hs3_mem_eq, hs2_mem, hs1_mem_eq]
    rw [read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 48 24 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 48 32 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 48 40 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64]
  have hfc_read_x30 : fc.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := by
    have h1 := hfc_read_low 8 (by omega)
    rw [bv64_sub48_add8] at h1
    rw [h1, hs5_mem, hs3_mem_eq, hs2_mem, hs1_mem_eq]
    rw [read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 40 24 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 40 32 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64]
  have hfc_read_cfg : fc.mem.read64 (s0.sp - 32#64) = addr a.config := by
    have h1 := hfc_read_low 16 (by omega)
    rw [bv64_sub48_add16] at h1
    rw [h1, hs5_mem, hs3_mem_eq]
    rw [read64_write64_disjoint _ _ _ _ (bv64_sub_slot_disj s0.sp hsp48 32 24 (by omega) (by omega) (by omega) (by omega) (by omega)),
        read64_write64]
  have hfc_read_out : fc.mem.read64 (s0.sp - 24#64) = addr a.out := by
    have h1 := hfc_read_low 24 (by omega)
    rw [show s0.sp - 48#64 + 24#64 = s0.sp - 24#64 from by bv_omega] at h1
    rw [h1, hs5_mem, hs3_mem_eq, read64_write64]
  have hfc_read_tmp : fc.mem.read64 (s0.sp - 16#64) = BitVec.ofNat 64 (expectedChurnLimit m a) := by
    have hresC := hGuarC.result
    change GetValidatorChurnLimit.result s5.mem.read8 cArgs (fc.readReg64 (argReg 0)).toNat fc.mem.read8 at hresC
    rw [GetValidatorChurnLimit.result_iff hCEnt_s5] at hresC
    have hexp_eq : GetValidatorChurnLimit.expectedChurnLimit s5.mem.read8 cArgs = expectedChurnLimit m a := by
      unfold expectedChurnLimit
      have hfit_part_s5 : Fits (a.state + GetValidatorChurnLimit.validatorsPartOffset s5.mem.read8 (toChurnArgs a))
          (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount s5.mem.read8 (toChurnArgs a)) := by
        have h1 : GetValidatorChurnLimit.validatorsPartOffset s5.mem.read8 (toChurnArgs a) =
            GetValidatorChurnLimit.validatorsPartOffset s5.mem.read8 cArgs := rfl
        have h2 : GetValidatorChurnLimit.validatorsCount s5.mem.read8 (toChurnArgs a) =
            GetValidatorChurnLimit.validatorsCount s5.mem.read8 cArgs := rfl
        rw [h1, h2, hpart_off_eq, hpart_cnt_eq]; exact hfit_part
      exact Congruence.expectedChurnLimit_eq_of_agree (out₁ := tmpOut) (out₂ := a.out) hfit_st hfit_part_s5 hfit_cfg hCAgree
    have hhold := hresC.2
    rw [hexp_eq] at hhold
    have hlt := GetValidatorChurnLimit.expectedChurnLimit_lt m (toChurnArgs a)
    change expectedChurnLimit m a < 2 ^ 64 at hlt
    rw [← htmpOut_addr]
    exact read64_of_holdsU64 fc.mem tmpOut (expectedChurnLimit m a) htmpOut_fit hlt hhold
  -- Assemble pre + call DWalk lift
  let evs03 : List Event := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3]
  let evsPre : List Event := evs03 ++ e.mkEvent i4 s4 :: evsC
  have hw_lift : ∀ f evsTail, DWalk e.prog e.mkEvent 0 fc f evsTail →
      DWalk e.prog e.mkEvent 0 s0 f (evsPre ++ evsTail) := by
    intro f evsTail hwTail
    have hwC_lifted : DWalk e.prog e.mkEvent 1 s5 f (evsC ++ evsTail) := by
      rw [hProg, hMkEv]
      exact dwalk_compose_call (Nat.le_refl 1) hwC_mk (by rw [← hProg, ← hMkEv]; exact hwTail)
    have hw4 : DWalk e.prog e.mkEvent 0 s4 f (e.mkEvent i4 s4 :: (evsC ++ evsTail)) :=
      .step hs4_run hf4 (by simp [i4, isReturn]) (by rw [depthAfter_call 0 (by simp [i4, isCall]), ← hs5_def]; exact hwC_lifted)
    have hw3 : DWalk e.prog e.mkEvent 0 s3 f (e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: (evsC ++ evsTail)) :=
      dwalk_flat_step_state hs3_run hf3 rfl rfl hs4_def hw4
    have hw2 : DWalk e.prog e.mkEvent 0 s2 f (e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: (evsC ++ evsTail)) :=
      dwalk_flat_step_state hs2_run hf2 rfl rfl hs3_def hw3
    have hw1 : DWalk e.prog e.mkEvent 0 s1 f (e.mkEvent i1 s1 :: e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: (evsC ++ evsTail)) :=
      dwalk_flat_step_state hs1_run hf1 rfl rfl hs2_def hw2
    have hw0 : DWalk e.prog e.mkEvent 0 s0 f (e.mkEvent i0 s0 :: e.mkEvent i1 s1 :: e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: (evsC ++ evsTail)) :=
      dwalk_flat_step_state hadm.running hf0 rfl rfl hs1_def hw1
    simpa [evsPre, evs03, List.cons_append, List.append_assoc] using hw0
  have hev0 : e.mkEvent i0 s0 = ⟨s0.pc, s0.sp, [⟨true, s0.sp - 48#64, 8⟩, ⟨true, s0.sp - 40#64, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, evalAddrMode, State.readReg64, i0]
    rw [show s0.sp + -48#64 = s0.sp - 48#64 from by bv_omega, bv64_sub48_add8]
  have hev1 : e.mkEvent i1 s1 = ⟨s1.pc, s0.sp - 48#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i1]; rw [hs1_sp]
  have hev2 : e.mkEvent i2 s2 = ⟨s2.pc, s0.sp - 48#64, [⟨true, s0.sp - 32#64, 8⟩, ⟨true, s0.sp - 24#64, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, evalAddrMode, State.readReg64, i2]
    rw [hs2_sp, bv64_sub48_add16, bv64_sub32_add8]
  have hev3 : e.mkEvent i3 s3 = ⟨s3.pc, s0.sp - 48#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i3]; rw [hs3_sp]
  have hev4 : e.mkEvent i4 s4 = ⟨s4.pc, s0.sp - 48#64, [], some cBase⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i4]
    rw [hs4_sp, hs4_pc, hReach]
  have hPre_len : evsPre.length = 5 + (cLoopBase a.preset + 9 + 9 * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) := by
    simp only [evsPre, evs03, List.length_append, List.length_cons, List.length_nil, hC_len]
    have hvc : GetValidatorChurnLimit.validatorsCount s5.mem.read8 cArgs =
        GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := hpart_cnt_eq
    have hlb : cLoopBase cArgs.preset = cLoopBase a.preset := rfl
    rw [hvc, hlb]; omega
  have hPre_accesses : evsPre.flatMap Event.accesses =
      [⟨true, s0.sp - 48#64, 8⟩, ⟨true, s0.sp - 40#64, 8⟩,
       ⟨true, s0.sp - 32#64, 8⟩, ⟨true, s0.sp - 24#64, 8⟩] ++
      cFullAccesses m (toChurnArgs a (s0.sp - 16#64).toNat) := by
    dsimp only [evsPre, evs03]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, hev0, hev1, hev2, hev3, hev4,
      List.nil_append, List.append_nil, hC_acc]
    have hc_eq : cFullAccesses s5.mem.read8 cArgs = cFullAccesses m (toChurnArgs a (s0.sp - 16#64).toNat) := by
      unfold cFullAccesses
      have hvc_s5 : GetValidatorChurnLimit.validatorsCount s5.mem.read8 cArgs =
          GetValidatorChurnLimit.validatorsCount m (toChurnArgs a (s0.sp - 16#64).toNat) := by
        rw [hpart_cnt_eq]; rfl
      have hpo_s5 : GetValidatorChurnLimit.validatorsPartOffset s5.mem.read8 cArgs =
          GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a (s0.sp - 16#64).toNat) := by
        rw [hpart_off_eq]; rfl
      have hloop_eq : ∀ rem idx, cLoopAccesses s5.mem.read8 cArgs idx rem =
          cLoopAccesses m (toChurnArgs a (s0.sp - 16#64).toNat) idx rem := by
        intro rem
        induction rem with
        | zero => intro idx; rfl
        | succ rem ih =>
          intro idx
          have hva : GetValidatorChurnLimit.validatorAddr s5.mem.read8 cArgs idx =
              GetValidatorChurnLimit.validatorAddr m (toChurnArgs a (s0.sp - 16#64).toNat) idx := by
            unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
            have h1 : GetValidatorChurnLimit.validatorsPartOffsetAt cArgs.preset s5.mem.read8 cArgs.state =
                GetValidatorChurnLimit.validatorsPartOffset s5.mem.read8 cArgs := rfl
            have h2 : GetValidatorChurnLimit.validatorsPartOffsetAt (toChurnArgs a (s0.sp - 16#64).toNat).preset m
                (toChurnArgs a (s0.sp - 16#64).toNat).state =
                GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a (s0.sp - 16#64).toNat) := rfl
            rw [h1, h2, hpo_s5]
          dsimp only [cLoopAccesses]; rw [hva, ih (idx + 1)]
      rw [hvc_s5, hloop_eq]
    rw [hc_eq]; rfl
  have hPre_calls : evsPre.filterMap (fun ev => ev.target.map e.calleeName) =
      ["lantern_get_validator_churn_limit"] := by
    have hC_nc : evsC.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ev hev; simp [(hC_info ev hev).1]
    dsimp only [evsPre, evs03]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      hev0, hev1, hev2, hev3, hev4, hC_nc, hCName, Option.map_none, Option.map_some]
    rfl
  have hPre_low : ∀ ev ∈ evsPre, (s0.sp - ev.low).toNat ≤ 48 := by
    intro ev hev
    dsimp only [evsPre, evs03] at hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl) | (rfl | hC)
    · rw [hev0, bv64_sub_self]; omega
    · rw [hev1, bv64_sub48_sub_self]; omega
    · rw [hev2, bv64_sub48_sub_self]; omega
    · rw [hev3, bv64_sub48_sub_self]; omega
    · rw [hev4, bv64_sub48_sub_self]; omega
    · rw [(hC_info ev hC).2, hs5_sp, bv64_sub48_sub_self]; omega
  exact ⟨{
    cBase := cBase, s1 := s1, s2 := s2, s3 := s3, s4 := s4, fc := fc, evsPre := evsPre
    hProg := hProg, hReach := hReach, hCName := hCName, hText := hText, hMkEv := hMkEv
    hsp48 := hsp48, hspAligned := hsp48_aligned
    hfc_run := hfc_run, hfc_pc := hfc_pc, hfc_sp := hfc_sp
    hfc_perm := hfc_perm, hfc_lazy := hfc_lazy, hfc_mem_outside := hfc_mem_outside
    hfc_load := hfc_load, hfc_read_x29 := hfc_read_x29, hfc_read_x30 := hfc_read_x30
    hfc_read_cfg := hfc_read_cfg, hfc_read_out := hfc_read_out, hfc_read_tmp := hfc_read_tmp
    hfc_saved := hfc_saved, hw_lift := hw_lift, hPre_len := hPre_len
    hPre_accesses := hPre_accesses, hPre_calls := hPre_calls, hPre_low := hPre_low
  }⟩

private theorem codeLoaded_write64_outside {prog : Arm64.Program} {mem : Arm64.Memory}
    {base : BitVec 64} {len : Nat}
    (hcl : prog.CodeLoaded mem) (hbase : prog.base = base) (hlen : prog.code.length = len)
    (a : Nat) (v : BitVec 64) (hfit : Fits a 8)
    (hapart : ∀ p, Within a 8 p → ¬Within base.toNat len p) :
    prog.CodeLoaded (mem.write64 (addr a) v) := by
  unfold Arm64.Program.CodeLoaded at hcl ⊢
  rcases hcl with ⟨hb, hn, hbytes⟩
  refine ⟨hb, hn, fun i hi => ?_⟩
  have hnot : ¬Within a 8 (prog.base + BitVec.ofNat 64 i) := by
    intro hw; apply hapart _ hw; unfold Within
    have hlen_lt : prog.base.toNat + i < 2 ^ 64 := by omega
    rw [← hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hlen_lt]
    rw [hlen] at hi; exact ⟨Nat.le_add_right _ _, by omega⟩
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨by rw [read8_write64_outside mem a hfit v _ hnot, hr],
    by rw [perm_write64, hp], isLazyFree_write64_false _ _ _ _ hl⟩

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm_full : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        [⟨true, e.state.sp - 48#64, 8⟩, ⟨true, e.state.sp - 40#64, 8⟩,
         ⟨true, e.state.sp - 32#64, 8⟩, ⟨true, e.state.sp - 24#64, 8⟩] ++
        cFullAccesses m (toChurnArgs a (e.state.sp - 16#64).toNat) ++
        [⟨false, e.state.sp - 32#64, 8⟩, ⟨false, e.state.sp - 24#64, 8⟩,
         ⟨false, e.state.sp - 16#64, 8⟩,
         ⟨false, addr (a.config + maxPerEpochActivationChurnLimitOffset), 8⟩,
         ⟨true, addr a.out, 8⟩,
         ⟨false, e.state.sp - 48#64, 8⟩, ⟨false, e.state.sp - 40#64, 8⟩] ∧
      evs.length = 14 + (cLoopBase a.preset + 9 + 9 * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) ∧
      calls e evs = ["lantern_get_validator_churn_limit"] ∧
      stackUse e evs ≤ 48 ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f := by
  have hent_orig := hent
  rcases hent with ⟨_, hfit_st, _, _, hfit_part, _, hfit_cfg, _, _, hfit_out, _, _, _⟩
  change Fits a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) at hfit_st
  change Fits (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a))
    (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) at hfit_part
  change Fits a.config GetValidatorChurnLimit.configSize at hfit_cfg
  change Fits a.out 8 at hfit_out
  rcases hadm_full with ⟨⟨hFix, hadm⟩, hcp⟩
  obtain ⟨pre⟩ := caller_pre e m a hFix hcp hadm hent_orig
  rcases pre with ⟨cBase, s1, s2, s3, s4, fc, evsPre, hProg, hReach, hCName, hText, hMkEv,
    hsp48, hsp48_aligned, hfc_run, hfc_pc, hfc_sp, hfc_perm, hfc_lazy, hfc_mem_outside,
    hfc_load, hfc_read_x29, hfc_read_x30, hfc_read_cfg, hfc_read_out, hfc_read_tmp,
    hfc_saved, hw_lift, hPre_len, hPre_accesses, hPre_calls, hPre_low⟩
  let s0 := e.state
  have hfetchAt := caller_fetchAt hProg
  have hstackBytes : e.stackBytes = 48 := hadm.stackBytes
  have hsp48_eval : 48 ≤ s0.sp.toNat := hsp48
  have hstackIn : ∀ j < 48, stack e (s0.sp - 48#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hstackBytes]; dsimp only [s0]
    rw [bv64_sub48_add_j_toNat e.state.sp hsp48_eval j hj]; omega
  -- Step 5: i5 (ldp x1, x2, [sp, #16]) at +20 (word 5)
  have hf5 : e.prog.fetchMem fc.mem fc.pc = some i5 := by
    rw [hfc_pc]; exact hfetchAt ⟨5, by omega⟩ fc.mem (hProg ▸ hfc_load) i5 dec5
  have hfc_sp_aligned : checkAddrSPAligned fc (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; change fc.spAligned = true
    unfold Arm64.State.spAligned; rw [hfc_sp]; exact hsp48_aligned
  have hfc_cr_cfg : fc.mem.canRead (s0.sp - 32#64) 8 = true := by
    apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 32#64) fun j hj => by
      have ha : s0.sp - 32#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (16 + j) := bv64_sub_add_j s0.sp 48 32 16 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (16 + j) (by omega))).1
  have hfc_cr_out : fc.mem.canRead (s0.sp - 24#64) 8 = true := by
    apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 24#64) fun j hj => by
      have ha : s0.sp - 24#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (24 + j) := bv64_sub_add_j s0.sp 48 24 24 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (24 + j) (by omega))).1
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i5 fc := ⟨_, rfl⟩
  have hs6_eq : s6 = ((fc.writeReg64 (.gpr 1#5) (addr a.config)).writeReg64 (.gpr 2#5) (addr a.out)).advancePC := by
    rw [hs6_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i5, execLdp]
    have hea : evalAddrMode fc (.Offset .sp 16#64) = (s0.sp - 32#64, none) := by
      simp [evalAddrMode, State.readReg64, hfc_sp, bv64_sub48_add16]; rfl
    simp only [hfc_sp_aligned, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      bv64_sub32_add8, hfc_cr_cfg, hfc_cr_out, Bool.and_true, Arm64.Memory.readSized]
    rw [hfc_read_cfg, hfc_read_out]; rfl
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hfc_run
  have hs6_pc : s6.pc = e.base + 24#64 := by
    rw [hs6_eq]; simp only [State.advancePC, State.writeReg64, hfc_pc]; exact bv64_add_add e.base 20#64 4#64 24#64 rfl
  have hs6_sp : s6.sp = s0.sp - 48#64 := by rw [hs6_eq]; exact hfc_sp
  have hs6_mem : s6.mem = fc.mem := by rw [hs6_eq]; rfl
  have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.config := by
    rw [hs6_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 2#5 1#5 _ (by decide),
      writeReg64_readReg64_same _ 1#5 (by decide)]
  have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.out := by
    rw [hs6_eq, readReg64_advancePC, writeReg64_readReg64_same _ 2#5 (by decide)]
  -- Step 6: i6 (ldr x9, [sp, #32]) at +24 (word 6)
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hs6_pc, hs6_mem]; exact hfetchAt ⟨6, by omega⟩ fc.mem (hProg ▸ hfc_load) i6 dec6
  have hs6_sp_aligned : checkAddrSPAligned s6 (.Offset .sp 32#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; change s6.spAligned = true
    unfold Arm64.State.spAligned; rw [hs6_sp]; exact hsp48_aligned
  have hs6_cr_tmp : s6.mem.canRead (s0.sp - 16#64) 8 = true := by
    rw [hs6_mem]; apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 s0.mem (s0.sp - 16#64) fun j hj => by
      have ha : s0.sp - 16#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (32 + j) := bv64_sub_add_j s0.sp 48 16 32 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (32 + j) (by omega))).1
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have hs7_st := step_ldr_sp e.prog s6 9#5 (by decide) 32#64 (s0.sp - 16#64) hs6_sp_aligned
    (by rw [hs6_sp]; exact bv64_sub48_add32 s0.sp) hs6_cr_tmp
  rw [← hs7_def] at hs7_st
  obtain ⟨hs7_pc0, hs7_mem, hs7_run0, hs7_sp0, _, hs7_x9_0, hs7_reg⟩ := hs7_st
  have hs7_pc : s7.pc = e.base + 28#64 := by
    rw [hs7_pc0, hs6_pc]; exact bv64_add_add e.base 24#64 4#64 28#64 rfl
  have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
  have hs7_sp : s7.sp = s0.sp - 48#64 := hs7_sp0.trans hs6_sp
  have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.config := by rw [hs7_reg 1#5 (by decide), hs6_x1]
  have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr a.out := by rw [hs7_reg 2#5 (by decide), hs6_x2]
  have hs7_x9 : s7.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (expectedChurnLimit m a) := by
    rw [hs7_x9_0, hs6_mem, hfc_read_tmp]
  -- Step 7: i7 (ldr x10, [x1, #168]) at +28 (word 7)
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [hs7_pc, hs7_mem, hs6_mem]; exact hfetchAt ⟨7, by omega⟩ fc.mem (hProg ▸ hfc_load) i7 dec7
  have hea7 : s7.readReg64 (.gpr 1#5) + 168#64 = addr (a.config + maxPerEpochActivationChurnLimitOffset) := by
    rw [hs7_x1]
    have hsum : a.config + maxPerEpochActivationChurnLimitOffset < 2 ^ 64 := by
      unfold Fits at hfit_cfg; unfold maxPerEpochActivationChurnLimitOffset GetValidatorChurnLimit.configSize at *; omega
    exact addr_add_nat a.config maxPerEpochActivationChurnLimitOffset hsum
  have hcan7 : s7.mem.canRead (addr (a.config + maxPerEpochActivationChurnLimitOffset)) 8 = true := by
    rw [hs7_mem, hs6_mem]; apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 s0.mem _ (fun j hj => by
      have hk : a.config + maxPerEpochActivationChurnLimitOffset + j < 2 ^ 64 := by
        unfold Fits at hfit_cfg; unfold maxPerEpochActivationChurnLimitOffset GetValidatorChurnLimit.configSize at *; omega
      rw [addr_add_nat (a.config + maxPerEpochActivationChurnLimitOffset) j hk]
      apply hadm.readPerm; dsimp only [spec, GetValidatorActivationChurnLimit.readable, GetValidatorChurnLimit.readable]; right; right
      unfold Within; unfold Fits at hfit_cfg; unfold maxPerEpochActivationChurnLimitOffset GetValidatorChurnLimit.configSize at *
      dsimp only [toChurnArgs] at *
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; omega)
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have hs8_st := step_ldr_off e.prog s7 10#5 1#5 (by decide) 168#64 _ hea7 hcan7
  rw [← hs8_def] at hs8_st
  obtain ⟨hs8_pc0, hs8_mem, hs8_run0, hs8_sp0, _, hs8_x10_0, hs8_reg⟩ := hs8_st
  have hs8_pc : s8.pc = e.base + 32#64 := by
    rw [hs8_pc0, hs7_pc]; exact bv64_add_add e.base 28#64 4#64 32#64 rfl
  have hs8_run : s8.status = .Running := hs8_run0.trans hs7_run
  have hs8_sp : s8.sp = s0.sp - 48#64 := hs8_sp0.trans hs7_sp
  have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr a.out := by rw [hs8_reg 2#5 (by decide), hs7_x2]
  have hs8_x9 : s8.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (expectedChurnLimit m a) := by
    rw [hs8_reg 9#5 (by decide), hs7_x9]
  have hcap_lt : maxPerEpochActivationChurnLimit m a < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
  have hs8_x10 : s8.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (maxPerEpochActivationChurnLimit m a) := by
    rw [hs8_x10_0, hs7_mem, hs6_mem]
    apply BitVec.eq_of_toNat_eq
    have hagree : ∀ j < 8, fc.mem.read8 (addr (a.config + maxPerEpochActivationChurnLimitOffset) + BitVec.ofNat 64 j) =
        m (addr (a.config + maxPerEpochActivationChurnLimitOffset + j)) := by
      intro j hj
      have hk : a.config + maxPerEpochActivationChurnLimitOffset + j < 2 ^ 64 := by
        unfold Fits at hfit_cfg; unfold maxPerEpochActivationChurnLimitOffset GetValidatorChurnLimit.configSize at *; omega
      rw [addr_add_nat (a.config + maxPerEpochActivationChurnLimitOffset) j hk]
      apply hfc_mem_outside
      intro hst; apply (hadm.stackApart _ hst).2.1; dsimp only [spec, GetValidatorActivationChurnLimit.readable, GetValidatorChurnLimit.readable]; right; right
      unfold Within; unfold Fits at hfit_cfg; unfold maxPerEpochActivationChurnLimitOffset GetValidatorChurnLimit.configSize at *
      dsimp only [toChurnArgs] at *
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; omega
    have hu : (fc.mem.read64 (addr (a.config + maxPerEpochActivationChurnLimitOffset))).toNat =
        u64At fc.mem.read8 (a.config + maxPerEpochActivationChurnLimitOffset) :=
      read64_toNat_eq_u64At fc.mem fc.mem.read8 (fun _ => rfl) (a.config + maxPerEpochActivationChurnLimitOffset)
    rw [hu, u64At_eq_of_agree (m2 := m) (fun j hj => by
      have hk : a.config + maxPerEpochActivationChurnLimitOffset + j < 2 ^ 64 := by
        unfold Fits at hfit_cfg; unfold maxPerEpochActivationChurnLimitOffset GetValidatorChurnLimit.configSize at *; omega
      have h1 := hagree j hj; rwa [addr_add_nat (a.config + maxPerEpochActivationChurnLimitOffset) j hk] at h1),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
    rfl
  -- Step 8: i8 (cmp x9, x10) at +32 (word 8)
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [hs8_pc, hs8_mem, hs7_mem, hs6_mem]; exact hfetchAt ⟨8, by omega⟩ fc.mem (hProg ▸ hfc_load) i8 dec8
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hs9_st := step_cmp e.prog s8 9#5 10#5
  rw [← hs9_def] at hs9_st
  obtain ⟨hs9_pc0, hs9_mem, hs9_run0, hs9_sp0, _, hs9_cc, hs9_reg⟩ := hs9_st
  have hs9_pc : s9.pc = e.base + 36#64 := by
    rw [hs9_pc0, hs8_pc]; exact bv64_add_add e.base 32#64 4#64 36#64 rfl
  have hs9_run : s9.status = .Running := hs9_run0.trans hs8_run
  have hs9_sp : s9.sp = s0.sp - 48#64 := hs9_sp0.trans hs8_sp
  have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr a.out := by rw [hs9_reg 2#5, hs8_x2]
  have hs9_x9 : s9.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (expectedChurnLimit m a) := by rw [hs9_reg 9#5, hs8_x9]
  have hs9_x10 : s9.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (maxPerEpochActivationChurnLimit m a) := by rw [hs9_reg 10#5, hs8_x10]
  -- Step 9: i9 (csel x9, x9, x10, cc) at +36 (word 9)
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [hs9_pc, hs9_mem, hs8_mem, hs7_mem, hs6_mem]; exact hfetchAt ⟨9, by omega⟩ fc.mem (hProg ▸ hfc_load) i9 dec9
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have hs10_st := step_csel_cc e.prog s9 9#5 9#5 10#5 (by decide)
  rw [← hs10_def] at hs10_st
  obtain ⟨hs10_pc0, hs10_mem, hs10_run0, hs10_sp0, _, hs10_x9_0, hs10_reg⟩ := hs10_st
  have hs10_pc : s10.pc = e.base + 40#64 := by
    rw [hs10_pc0, hs9_pc]; exact bv64_add_add e.base 36#64 4#64 40#64 rfl
  have hs10_run : s10.status = .Running := hs10_run0.trans hs9_run
  have hs10_sp : s10.sp = s0.sp - 48#64 := hs10_sp0.trans hs9_sp
  have hs10_x2 : s10.readReg64 (.gpr 2#5) = addr a.out := by rw [hs10_reg 2#5 (by decide), hs9_x2]
  have hch_lt : expectedChurnLimit m a < 2 ^ 64 := GetValidatorChurnLimit.expectedChurnLimit_lt m (toChurnArgs a)
  have hs10_x9 : s10.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (expectedActivationChurnLimit m a) := by
    rw [hs10_x9_0, hs9_cc, hs8_x9, hs8_x10, hs9_x9, hs9_x10, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hch_lt, Nat.mod_eq_of_lt hcap_lt]
    unfold expectedActivationChurnLimit
    by_cases hlt : expectedChurnLimit m a < maxPerEpochActivationChurnLimit m a
    · simp only [hlt, decide_true, ↓reduceIte, Nat.min_eq_right (Nat.le_of_lt hlt)]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left (Nat.le_of_not_lt hlt)]
  -- Step 10: i10 (str x9, [x2]) at +40 (word 10)
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [hs10_pc, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem]
    exact hfetchAt ⟨10, by omega⟩ fc.mem (hProg ▸ hfc_load) i10 dec10
  have hea10 : s10.readReg64 (.gpr 2#5) + 0#64 = addr a.out := by rw [hs10_x2, BitVec.add_zero]
  have hcw10 : s10.mem.canWrite (addr a.out) 8 = true := by
    rw [hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem, canWrite_of_perm_eq hfc_perm]
    exact canWrite8_of_canWrite1 s0.mem (addr a.out) fun j hj =>
      (hadm.writePerm _ (by change Within a.out 8 (addr a.out + BitVec.ofNat 64 j); unfold Within; unfold Fits at hfit_out; rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).2
  obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have hs11_st := step_str_off e.prog s10 9#5 2#5 0#64 (addr a.out) (BitVec.ofNat 64 (expectedActivationChurnLimit m a)) hea10 hs10_x9 hcw10
  rw [← hs11_def] at hs11_st
  obtain ⟨hs11_pc0, hs11_mem0, hs11_run0, hs11_sp0, hs11_reg⟩ := hs11_st
  have hs11_pc : s11.pc = e.base + 44#64 := by
    rw [hs11_pc0, hs10_pc]; exact bv64_add_add e.base 40#64 4#64 44#64 rfl
  have hs11_mem : s11.mem = fc.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedActivationChurnLimit m a)) := by
    rw [hs11_mem0, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem]
  have hs11_run : s11.status = .Running := hs11_run0.trans hs10_run
  have hs11_sp : s11.sp = s0.sp - 48#64 := hs11_sp0.trans hs10_sp
  have hs11_perm : ∀ p, s11.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs11_mem, perm_write64, hfc_perm]
  have hs11_lazy : ∀ p, s0.mem.isLazyFree p = false → s11.mem.isLazyFree p = false := by
    intro p hp; rw [hs11_mem]; exact isLazyFree_write64_false _ _ _ _ (hfc_lazy p hp)
  have hs11_load : e.prog.CodeLoaded s11.mem := by
    have hb : e.prog.base = e.base := by rw [hProg]; rfl
    have hlen : e.prog.code.length = bytes0.size := by rw [hProg, ofWords_code_length]; rfl
    rw [hs11_mem]
    exact codeLoaded_write64_outside hfc_load hb hlen a.out _ hfit_out fun p hw hc =>
      hadm.dataApart p hw (by simpa [image, hText] using hc)
  -- Step 11: i11 (mov x0, #0) at +44 (word 11)
  have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
    rw [hs11_pc]; exact hfetchAt ⟨11, by omega⟩ s11.mem (hProg ▸ hs11_load) i11 dec11
  obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
  have hs12_st := step_movz e.prog s11 0#5 (by decide) 0#16 0
  rw [← hs12_def] at hs12_st
  obtain ⟨hs12_pc0, hs12_mem0, hs12_run0, hs12_sp0, _, hs12_x0_0, hs12_reg⟩ := hs12_st
  have hs12_pc : s12.pc = e.base + 48#64 := by
    rw [hs12_pc0, hs11_pc]; exact bv64_add_add e.base 44#64 4#64 48#64 rfl
  have hs12_mem : s12.mem = s11.mem := hs12_mem0
  have hs12_run : s12.status = .Running := hs12_run0.trans hs11_run
  have hs12_sp : s12.sp = s0.sp - 48#64 := hs12_sp0.trans hs11_sp
  have hs12_x0 : s12.readReg64 (argReg 0) = 0#64 := by dsimp only [argReg]; rw [hs12_x0_0]; rfl
  -- Step 12: i12 (ldp x29, x30, [sp], #48) at +48 (word 12)
  have hf12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
    rw [hs12_pc, hs12_mem]; exact hfetchAt ⟨12, by omega⟩ s11.mem (hProg ▸ hs11_load) i12 dec12
  have hs12_cr_a : s12.mem.canRead (s0.sp - 48#64) 8 = true := by
    rw [hs12_mem, canRead_of_perm_mono hs11_perm hs11_lazy]
    exact canRead8_of_canRead1 s0.mem (s0.sp - 48#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn j (by omega))).1
  have hs12_cr_b : s12.mem.canRead (s0.sp - 40#64) 8 = true := by
    rw [hs12_mem, canRead_of_perm_mono hs11_perm hs11_lazy]
    exact canRead8_of_canRead1 s0.mem (s0.sp - 40#64) fun j hj => by
      have ha : s0.sp - 40#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (8 + j) := bv64_sub_add_j s0.sp 48 40 8 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (8 + j) (by omega))).1
  have hs12_read_x29 : s12.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := by
    rw [hs12_mem, hs11_mem]
    have hdisj : ∀ j < 8, ∀ k < 8, (s0.sp - 48#64) + BitVec.ofNat 64 j ≠ addr a.out + BitVec.ofNat 64 k := by
      intro j hj k hk heq
      have hst : stack e (s0.sp - 48#64 + BitVec.ofNat 64 j) := hstackIn j (by omega)
      rw [heq] at hst
      exact (hadm.stackApart _ hst).2.2 (within_of_add hfit_out hk)
    rw [read64_write64_disjoint _ _ _ _ hdisj, hfc_read_x29]
  have hs12_read_x30 : s12.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := by
    rw [hs12_mem, hs11_mem]
    have hdisj : ∀ j < 8, ∀ k < 8, (s0.sp - 40#64) + BitVec.ofNat 64 j ≠ addr a.out + BitVec.ofNat 64 k := by
      intro j hj k hk heq
      have ha : s0.sp - 40#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (8 + j) := bv64_sub_add_j s0.sp 48 40 8 j rfl
      have hst : stack e (s0.sp - 40#64 + BitVec.ofNat 64 j) := ha ▸ hstackIn (8 + j) (by omega)
      rw [heq] at hst
      exact (hadm.stackApart _ hst).2.2 (within_of_add hfit_out hk)
    rw [read64_write64_disjoint _ _ _ _ hdisj, hfc_read_x30]
  obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
  have hs13_eq : s13 = (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC := by
    rw [hs13_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i12, execLdp]
    have hspA : checkAddrSPAligned s12 (.PostIndex .sp 48#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s12.spAligned = true
      unfold Arm64.State.spAligned; rw [hs12_sp]; exact hsp48_aligned
    have hea : evalAddrMode s12 (.PostIndex .sp 48#64) = (s0.sp - 48#64, some (.sp, s0.sp)) := by
      simp [evalAddrMode, State.readReg64, hs12_sp, bv64_sub48_add48]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      bv64_sub48_add8, hs12_cr_a, hs12_cr_b, Arm64.Memory.readSized, hs12_read_x29, hs12_read_x30, argReg]
    rfl
  have hs13_run : s13.status = .Running := by rw [hs13_eq]; exact hs12_run
  have hs13_pc : s13.pc = e.base + 52#64 := by
    rw [hs13_eq]; simp only [State.advancePC, State.writeReg64, hs12_pc]; exact bv64_add_add e.base 48#64 4#64 52#64 rfl
  have hs13_sp : s13.sp = s0.sp := by rw [hs13_eq]; rfl
  have hs13_mem : s13.mem = s11.mem := by rw [hs13_eq]; exact hs12_mem
  -- Step 13: i13 (ret) at +52 (word 13)
  have hf13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by
    rw [hs13_pc, hs13_mem]; exact hfetchAt ⟨13, by omega⟩ s11.mem (hProg ▸ hs11_load) i13 dec13
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst i13 s13 := ⟨_, rfl⟩
  have hf_eq : f = s13.setPC (s13.readReg64 (.gpr 30#5)) := hf_def
  have hf_run : f.status = .Running := by rw [hf_eq]; exact hs13_run
  have hf_mem : f.mem = s11.mem := by rw [hf_eq]; exact hs13_mem
  have hf_pc : f.pc = Contract.ret e := by
    rw [hf_eq, hs13_eq]
    change (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC.readReg64 (.gpr 30#5) = Contract.ret e
    rw [readReg64_advancePC, writeReg64_readReg64_same _ 30#5 (by decide)]; rfl
  have hf_sp : f.sp = s0.sp := by rw [hf_eq, hs13_eq]; rfl
  have hf_x0 : (f.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [hf_eq, hs13_eq, readReg64_setPC, readReg64_advancePC]
    change BitVec.toNat ((((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 0#5)) = Status.OK
    rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]
    change BitVec.toNat (s12.readReg64 (argReg 0)) = Status.OK; rw [hs12_x0]; rfl
  have hf_saved : (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
    have h1828 : ∀ k, 18 ≤ k → k ≤ 28 → f.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      have hne10 : BitVec.ofNat 5 k ≠ 10#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      rw [hf_eq, hs13_eq, readReg64_setPC, readReg64_advancePC]
      change (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30,
        writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29]
      change s12.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [hs12_reg _ hne0, hs11_reg _, hs10_reg _ hne9, hs9_reg, hs8_reg _ hne10, hs7_reg _ hne9,
        hs6_eq, readReg64_advancePC]
      change ((fc.writeReg64 (.gpr 1#5) _).writeReg64 (.gpr 2#5) _).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [writeReg64_readReg64_diff _ 2#5 (BitVec.ofNat 5 k) _ hne2,
        writeReg64_readReg64_diff _ 1#5 (BitVec.ofNat 5 k) _ hne1]
      exact hfc_saved k hk1 hk2
    refine ⟨fun k hk1 hk2 => ?_, h1828 18 (by omega) (by omega)⟩
    by_cases hk29 : k = 29
    · subst hk29
      rw [hf_eq, hs13_eq, readReg64_setPC, readReg64_advancePC]
      change (((s12.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 29#5) = s0.readReg64 (argReg 29)
      rw [writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide), writeReg64_readReg64_same _ 29#5 (by decide)]
    · exact h1828 k (by omega) (by omega)
  have hret : Returned e f := ⟨hf_pc, hf_sp, hf_saved.1, hf_saved.2⟩
  -- Assemble full DWalk
  let evsPost : List Event :=
    [e.mkEvent i5 fc, e.mkEvent i6 s6, e.mkEvent i7 s7, e.mkEvent i8 s8, e.mkEvent i9 s9,
     e.mkEvent i10 s10, e.mkEvent i11 s11, e.mkEvent i12 s12, e.mkEvent i13 s13]
  have hw13 : DWalk e.prog e.mkEvent 0 s13 f [e.mkEvent i13 s13] :=
    hf_def ▸ .last hs13_run hf13 rfl (hf_def ▸ hf_run)
  have hwPost : DWalk e.prog e.mkEvent 0 fc f evsPost :=
    dwalk_flat_step_state hfc_run hf5 rfl rfl hs6_def
    (dwalk_flat_step_state hs6_run hf6 rfl rfl hs7_def
    (dwalk_flat_step_state hs7_run hf7 rfl rfl hs8_def
    (dwalk_flat_step_state hs8_run hf8 rfl rfl hs9_def
    (dwalk_flat_step_state hs9_run hf9 rfl rfl hs10_def
    (dwalk_flat_step_state hs10_run hf10 rfl rfl hs11_def
    (dwalk_flat_step_state hs11_run hf11 rfl rfl hs12_def
    (dwalk_flat_step_state hs12_run hf12 rfl rfl hs13_def hw13)))))))
  let evs := evsPre ++ evsPost
  have hwFull : DWalk e.prog e.mkEvent 0 s0 f evs := hw_lift f evsPost hwPost
  have hev5 : e.mkEvent i5 fc = ⟨fc.pc, s0.sp - 48#64, [⟨false, s0.sp - 32#64, 8⟩, ⟨false, s0.sp - 24#64, 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEvent, dataAccesses, evalAddrMode, State.readReg64, hfc_sp, bv64_sub48_add16, bv64_sub32_add8, s0]
  have hev6 : e.mkEvent i6 s6 = ⟨s6.pc, s0.sp - 48#64, [⟨false, s0.sp - 16#64, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, evalAddrMode, State.readReg64, i6]
    rw [hs6_sp, bv64_sub48_add32]
  have hev7 : e.mkEvent i7 s7 = ⟨s7.pc, s0.sp - 48#64, [⟨false, addr (a.config + maxPerEpochActivationChurnLimitOffset), 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, evalAddrMode, i7]
    rw [hea7, hs7_sp]
  have hev8 : e.mkEvent i8 s8 = ⟨s8.pc, s0.sp - 48#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i8]; rw [hs8_sp]
  have hev9 : e.mkEvent i9 s9 = ⟨s9.pc, s0.sp - 48#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i9]; rw [hs9_sp]
  have hev10 : e.mkEvent i10 s10 = ⟨s10.pc, s0.sp - 48#64, [⟨true, addr a.out, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, evalAddrMode, i10]
    rw [hea10, hs10_sp]
  have hev11 : e.mkEvent i11 s11 = ⟨s11.pc, s0.sp - 48#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i11]; rw [hs11_sp]
  have hev12 : e.mkEvent i12 s12 = ⟨s12.pc, s0.sp - 48#64, [⟨false, s0.sp - 48#64, 8⟩, ⟨false, s0.sp - 40#64, 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEvent, dataAccesses, evalAddrMode, State.readReg64, hs12_sp, bv64_sub48_add8]
  have hev13 : e.mkEvent i13 s13 = ⟨s13.pc, s0.sp, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i13]; rw [hs13_sp]
  have hacc_full : evs.flatMap Event.accesses =
      [⟨true, s0.sp - 48#64, 8⟩, ⟨true, s0.sp - 40#64, 8⟩,
       ⟨true, s0.sp - 32#64, 8⟩, ⟨true, s0.sp - 24#64, 8⟩] ++
      cFullAccesses m (toChurnArgs a (s0.sp - 16#64).toNat) ++
      [⟨false, s0.sp - 32#64, 8⟩, ⟨false, s0.sp - 24#64, 8⟩,
       ⟨false, s0.sp - 16#64, 8⟩,
       ⟨false, addr (a.config + maxPerEpochActivationChurnLimitOffset), 8⟩,
       ⟨true, addr a.out, 8⟩,
       ⟨false, s0.sp - 48#64, 8⟩, ⟨false, s0.sp - 40#64, 8⟩] := by
    dsimp only [s0]
    simp only [evs, evsPost, List.flatMap_append, hPre_accesses, List.flatMap_cons, List.flatMap_nil,
      hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13, List.append_assoc]; rfl
  have hlen_full : evs.length = 14 + (cLoopBase a.preset + 9 + 9 * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) := by
    simp only [evs, evsPost, List.length_append, List.length_cons, List.length_nil, hPre_len]
    omega
  have hcalls_full : calls e evs = ["lantern_get_validator_churn_limit"] := by
    dsimp only [calls, evs, evsPost]
    rw [List.filterMap_append, hPre_calls]
    simp [hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13]
  have hstack_full : stackUse e evs ≤ 48 := by
    apply stackUse_le_of_all
    intro ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact hPre_low ev h1
    · dsimp only [evsPost] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hev5, bv64_sub48_sub_self]; omega
      · rw [hev6, bv64_sub48_sub_self]; omega
      · rw [hev7, bv64_sub48_sub_self]; omega
      · rw [hev8, bv64_sub48_sub_self]; omega
      · rw [hev9, bv64_sub48_sub_self]; omega
      · rw [hev10, bv64_sub48_sub_self]; omega
      · rw [hev11, bv64_sub48_sub_self]; omega
      · rw [hev12, bv64_sub48_sub_self]; omega
      · rw [hev13, bv64_sub_self]; omega
  -- Guarantees
  have hhold_out : HoldsU64 f.mem.read8 a.out (expectedActivationChurnLimit m a) := by
    rw [hf_mem, hs11_mem]
    exact holdsU64_write64 fc.mem a.out (expectedActivationChurnLimit m a) hfit_out (expectedActivationChurnLimit_lt m a)
  have hunch : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p → f.mem.read8 p = m p := by
    intro p hnw _ hnst
    rw [hf_mem, hs11_mem, read8_write64_outside fc.mem a.out hfit_out _ p hnw, hfc_mem_outside p hnst]
  have hstk_off : ∀ (off : Nat), off ≤ 40 →
      ∀ p ∈ DataAccess.addresses ⟨false, s0.sp - BitVec.ofNat 64 (48 - off), 8⟩, stack e p := by
    intro off hoff p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    rw [bv64_sub_add_j s0.sp 48 (48 - off) off k (by omega)]
    exact hstackIn (off + k) (by omega)
  have hwrites : ∀ p ∈ (project e f evs).writes, spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    simp only [project, dataBytes, hacc_full, List.mem_filter, List.mem_flatMap,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, hp_acc⟩, hnst, _⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
    rcases hacc_in with ((rfl | rfl | rfl | rfl) | hC_in) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact absurd (hstk_off 0 (by omega) p hp_acc) hnst
    · exact absurd (hstk_off 8 (by omega) p hp_acc) hnst
    · exact absurd (hstk_off 16 (by omega) p hp_acc) hnst
    · exact absurd (hstk_off 24 (by omega) p hp_acc) hnst
    · simp only [cFullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC_in
      rcases hC_in with ((rfl | rfl | rfl) | hlp) | (rfl | rfl | rfl)
      · simp at hacc_w
      · simp at hacc_w
      · simp at hacc_w
      · exfalso
        have hloop_f : ∀ rem idx, ∀ da ∈ cLoopAccesses m (toChurnArgs a (s0.sp - 16#64).toNat) idx rem, da.write = false := by
          intro rem; induction rem with
          | zero => intro idx da hda; simp [cLoopAccesses] at hda
          | succ rem ih =>
            intro idx da hda; simp only [cLoopAccesses, List.mem_cons] at hda
            rcases hda with rfl | rfl | hrest
            · rfl
            · rfl
            · exact ih (idx + 1) da hrest
        rw [hloop_f _ _ _ hlp] at hacc_w; simp at hacc_w
      · simp at hacc_w
      · simp at hacc_w
      · refine absurd (hstk_off 32 (by omega) p ?_) hnst
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc ⊢
        rcases hp_acc with ⟨k, hk, rfl⟩
        refine ⟨k, hk, ?_⟩
        dsimp only [toChurnArgs, addr]
        bv_omega
    · simp at hacc_w
    · simp at hacc_w
    · simp at hacc_w
    · simp at hacc_w
    · left
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨k, hk, rfl⟩
      exact within_of_add hfit_out hk
    · simp at hacc_w
    · simp at hacc_w
  have hreads : ∀ p ∈ (project e f evs).reads, spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    simp only [project, dataBytes, hacc_full, List.mem_filter, List.mem_flatMap,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_r⟩, hp_acc⟩, hnst, _⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
    rcases hacc_in with ((rfl | rfl | rfl | rfl) | hC_in) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · simp at hacc_r
    · simp at hacc_r
    · simp at hacc_r
    · simp at hacc_r
    · simp only [cFullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC_in
      rcases hC_in with ((rfl | rfl | rfl) | hlp) | (rfl | rfl | rfl)
      · left; left
        have h1 : GetValidatorChurnLimit.beaconStateSlotOffset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
          cases a.preset <;> decide
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨k, hk, rfl⟩
        dsimp only [toChurnArgs]
        rw [addr_add_nat _ k (by unfold Fits at hfit_st; omega)]
        unfold Within; unfold Fits at hfit_st
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
      · left; left
        have h1 : GetValidatorChurnLimit.validatorsOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
          cases a.preset <;> decide
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨k, hk, rfl⟩
        dsimp only [toChurnArgs]
        rw [addr_add_nat _ k (by unfold Fits at hfit_st; omega)]
        unfold Within; unfold Fits at hfit_st
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
      · left; left
        have h1 : GetValidatorChurnLimit.validatorsCountOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
          cases a.preset <;> decide
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨k, hk, rfl⟩
        dsimp only [toChurnArgs]
        rw [addr_add_nat _ k (by unfold Fits at hfit_st; omega)]
        unfold Within; unfold Fits at hfit_st
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
      · left; right; left
        have hloop_in : ∀ rem idx, idx + rem ≤ GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) →
            acc ∈ cLoopAccesses m (toChurnArgs a (s0.sp - 16#64).toNat) idx rem →
            Within (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a))
              (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) p := by
          intro rem; induction rem with
          | zero => intro idx _ h0; simp [cLoopAccesses] at h0
          | succ rem ih =>
            intro idx hle hmemC
            simp only [cLoopAccesses, List.mem_cons] at hmemC
            have hin_part : ∀ (off : Nat) (hoff : off + 8 ≤ GetValidatorChurnLimit.validatorMemBytes),
                acc = ⟨false, addr (GetValidatorChurnLimit.validatorAddr m (toChurnArgs a (s0.sp - 16#64).toNat) idx + off), 8⟩ →
                Within (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a))
                  (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) p := by
              intro off hoff heq
              subst heq
              simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨k, hk, rfl⟩
              unfold Fits at hfit_part
              unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
              unfold GetValidatorChurnLimit.validatorsPartOffset at hfit_part ⊢
              unfold GetValidatorChurnLimit.validatorMemBytes at hfit_part hoff ⊢
              dsimp only [toChurnArgs] at hfit_part hle ⊢
              rw [addr_add_nat _ k (by omega)]
              unfold Within
              rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
              omega
            rcases hmemC with rfl | rfl | htail
            · exact hin_part _ (by decide) rfl
            · exact hin_part _ (by decide) rfl
            · exact ih (idx + 1) (by omega) htail
        exact hloop_in _ 0 (Nat.le_of_eq (Nat.zero_add _)) hlp
      · left; right; right
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨k, hk, rfl⟩
        unfold Fits at hfit_cfg
        unfold GetValidatorChurnLimit.configSize at hfit_cfg ⊢
        unfold GetValidatorChurnLimit.churnLimitQuotientOffset
        dsimp only [toChurnArgs]
        rw [addr_add_nat _ k (by omega)]
        unfold Within
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
      · left; right; right
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        rcases hp_acc with ⟨k, hk, rfl⟩
        unfold Fits at hfit_cfg
        unfold GetValidatorChurnLimit.configSize at hfit_cfg ⊢
        unfold GetValidatorChurnLimit.minPerEpochChurnLimitOffset
        dsimp only [toChurnArgs]
        rw [addr_add_nat _ k (by omega)]
        unfold Within
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
      · simp at hacc_r
    · exact absurd (hstk_off 16 (by omega) p hp_acc) hnst
    · exact absurd (hstk_off 24 (by omega) p hp_acc) hnst
    · exact absurd (hstk_off 32 (by omega) p hp_acc) hnst
    · left; right; right
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨k, hk, rfl⟩
      unfold Fits at hfit_cfg
      unfold GetValidatorChurnLimit.configSize at hfit_cfg ⊢
      unfold maxPerEpochActivationChurnLimitOffset
      have hk_lt : a.config + 168 + k < 2 ^ 64 := by omega
      rw [addr_add_nat (a.config + 168) k hk_lt]
      unfold Within; dsimp only [toChurnArgs] at *
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt]; omega
    · simp at hacc_r
    · exact absurd (hstk_off 0 (by omega) p hp_acc) hnst
    · exact absurd (hstk_off 8 (by omega) p hp_acc) hnst
  have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
    { result := (GetValidatorActivationChurnLimit.result_iff hent_orig).mpr ⟨hf_x0, hhold_out⟩
      writes := hwrites
      reads := hreads
      unchanged := hunch
      rollback := fun hnz => absurd hf_x0 hnz
      noFailedEffects := fun hnz => absurd hf_x0 hnz
      calls := fun c hc => by
        rw [show (project e f evs).calls = ["lantern_get_validator_churn_limit"] from hcalls_full] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; simp [spec, GetValidatorActivationChurnLimit.spec]
      stack := hstack_full
      steps := by
        show evs.length ≤ stepBound m a
        rw [hlen_full]
        unfold stepBound Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.stepBound
        dsimp only [toChurnArgs]
        cases a.preset <;> simp [cLoopBase] <;> omega
      effects := rfl }
  exact ⟨f, evs, hwFull, hacc_full, hlen_full, hcalls_full, hstack_full, hguar, hret⟩

/-! ### Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨f, evs, hwalk, _, _, _, _, hguar, hret⟩ := eval_fn e m a hent hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨evs', hwalk', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hnonsec hex1 hex2
  obtain ⟨f₁', evs1, hwalk1, hacc1, hlen1, hcalls1, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f₂', evs2, hwalk2, hacc2, hlen2, hcalls2, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hex1 with ⟨evs1', hwalk1', hproj1⟩
  rcases hex2 with ⟨evs2', hwalk2', hproj2⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hwalk1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hwalk2'
  rw [hproj1, hproj2]
  obtain ⟨_, hfit_st, _, _, _, _, _, _, _⟩ := hent1
  change Fits a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) at hfit_st
  rcases hpub with ⟨hbase, htext, _, hstackB, _, hsp, _⟩
  have hpo_eq : GetValidatorChurnLimit.validatorsPartOffset m₁ (toChurnArgs a) =
      GetValidatorChurnLimit.validatorsPartOffset m₂ (toChurnArgs a) := by
    apply u64At_eq_of_agree; intro j hj
    apply hnonsec _ (Or.inl _) id
    show Within a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) (addr (a.state + GetValidatorChurnLimit.validatorsOffset a.preset + j))
    have h1 : GetValidatorChurnLimit.validatorsOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    unfold Within; unfold Fits at hfit_st
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
  have hvc_eq : GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) =
      GetValidatorChurnLimit.validatorsCount m₂ (toChurnArgs a) := by
    apply u64At_eq_of_agree; intro j hj
    apply hnonsec _ (Or.inl _) id
    show Within a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) (addr (a.state + GetValidatorChurnLimit.validatorsCountOffset a.preset + j))
    have h1 : GetValidatorChurnLimit.validatorsCountOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    unfold Within; unfold Fits at hfit_st
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
  have hloop_eq : ∀ rem idx, cLoopAccesses m₁ (toChurnArgs a (e₁.state.sp - 16#64).toNat) idx rem =
      cLoopAccesses m₂ (toChurnArgs a (e₁.state.sp - 16#64).toNat) idx rem := by
    intro rem; induction rem with
    | zero => intro idx; rfl
    | succ rem ih =>
      intro idx
      have hva : GetValidatorChurnLimit.validatorAddr m₁ (toChurnArgs a (e₁.state.sp - 16#64).toNat) idx =
          GetValidatorChurnLimit.validatorAddr m₂ (toChurnArgs a (e₁.state.sp - 16#64).toNat) idx := by
        unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
        have h1 : GetValidatorChurnLimit.validatorsPartOffsetAt (toChurnArgs a (e₁.state.sp - 16#64).toNat).preset m₁
            (toChurnArgs a (e₁.state.sp - 16#64).toNat).state =
            GetValidatorChurnLimit.validatorsPartOffset m₁ (toChurnArgs a) := rfl
        have h2 : GetValidatorChurnLimit.validatorsPartOffsetAt (toChurnArgs a (e₁.state.sp - 16#64).toNat).preset m₂
            (toChurnArgs a (e₁.state.sp - 16#64).toNat).state =
            GetValidatorChurnLimit.validatorsPartOffset m₂ (toChurnArgs a) := rfl
        rw [h1, h2, hpo_eq]
      dsimp only [cLoopAccesses]; rw [hva, ih (idx + 1)]
  have hc_eq : cFullAccesses m₁ (toChurnArgs a (e₁.state.sp - 16#64).toNat) =
      cFullAccesses m₂ (toChurnArgs a (e₂.state.sp - 16#64).toNat) := by
    unfold cFullAccesses
    have hvc1 : GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a (e₁.state.sp - 16#64).toNat) =
        GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) := rfl
    have hvc2 : GetValidatorChurnLimit.validatorsCount m₂ (toChurnArgs a (e₂.state.sp - 16#64).toNat) =
        GetValidatorChurnLimit.validatorsCount m₂ (toChurnArgs a) := rfl
    rw [hvc1, hvc2, ← hvc_eq, hloop_eq, ← hsp]
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hc_eq, hsp]
  have list_filter_congr : ∀ {α : Type} (p q : α → Bool) (xs : List α),
      (∀ x, p x = q x) → xs.filter p = xs.filter q := by
    intro α p q xs hpq
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.filter_cons, hpq x, ih]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project, dataBytes]; rw [hacc_eq]; apply list_filter_congr
    intro p; apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [stack, image, hsp, hstackB, hbase, htext]
  · dsimp only [project, dataBytes]; rw [hacc_eq]; apply list_filter_congr
    intro p; apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [stack, image, hsp, hstackB, hbase, htext]
  · dsimp only [project]; rw [hcalls1, hcalls2]
  · dsimp only [project]; rw [hlen1, hlen2, hvc_eq]

/-! ### Non-Vacuity Witness -/

section Witness

private def wArgs : Args := ⟨.minimal, 0x100000, 0x200000, 0x300000⟩
private def wBase : BitVec 64 := 0x400000#64
private def wCBase : BitVec 64 := 0x401000#64
private def wSp : BitVec 64 := 0x500000#64
private def wProg : Arm64.Program := Arm64.Program.ofWords wBase (linkedWords wBase wCBase)
private def wCProg : Arm64.Program := Arm64.Program.ofWords wCBase (cPresetWords .minimal).toList
private def wCodeP : Arm64.Memory := mkCodeMem wBase wProg
private def wCodeC : Arm64.Memory := mkCodeMem wCBase wCProg

private def wBaseMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200788) ∨
         (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) ∨
         (0x500000 - 48 ≤ p.toNat ∧ p.toNat < 0x500000) then
        some (some Perm.rw, 0#8)
      else if 0x401000 ≤ p.toNat ∧ p.toNat < 0x40105c then
        wCodeC.cells p
      else
        wCodeP.cells p }

private def wMem1 : Arm64.Memory :=
  wBaseMem.write64 (addr (0x100000 + GetValidatorChurnLimit.validatorsOffset .minimal))
    (BitVec.ofNat 64 (GetValidatorChurnLimit.beaconStateMinBytes .minimal))

private def wMem : Arm64.Memory :=
  wMem1.write64 (addr (0x200000 + GetValidatorChurnLimit.churnLimitQuotientOffset)) 1#64

private def wRegs : RegFile :=
  (((default : RegFile).write 0#5 (addr wArgs.state)).write 1#5 (addr wArgs.config)).write 2#5 (addr wArgs.out)

private def wState : Arm64.State :=
  { pc := wBase
    sp := wSp
    regs := wRegs
    pstate := default
    mem := wMem
    status := .Running }

private def wEnv : Contract.Env :=
  { state := wState
    base := wBase
    textBytes := bytes0.size
    entryOffset := 0
    prog := wProg
    mkEvent := mkEvent
    stackBytes := 48
    calleeName := fun q => if q == wCBase then "lantern_get_validator_churn_limit" else "" }



private theorem wLoadP : wProg.CodeLoaded wMem := by
  have h0 : wProg.CodeLoaded wCodeP :=
    mkCodeMem_codeLoaded wBase (linkedArr wBase wCBase) rfl (by decide)
  have h1 : wProg.CodeLoaded wBaseMem := by
    unfold Arm64.Program.CodeLoaded at h0 ⊢
    obtain ⟨hal, hfit, hbytes⟩ := h0
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hlen : wProg.code.length = 56 := by
      simpa [wProg] using (ofWords_code_length wBase (linkedWords wBase wCBase)).trans (by decide)
    have hi56 : i < 56 := by rwa [hlen] at hi
    have hlt_i : i < 2 ^ 64 := by omega
    have hlt_sum : 0x400000 + i < 2 ^ 64 := by omega
    have hlo : 0x400000 ≤ (wProg.base + BitVec.ofNat 64 i).toNat := by
      change 0x400000 ≤ (wBase + BitVec.ofNat 64 i).toNat
      rw [BitVec.toNat_add, show wBase.toNat = 0x400000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_sum]; omega
    have hhi : (wProg.base + BitVec.ofNat 64 i).toNat < 0x400038 := by
      change (wBase + BitVec.ofNat 64 i).toNat < 0x400038
      rw [BitVec.toNat_add, show wBase.toNat = 0x400000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_sum]; omega
    have hnot1 : ¬((0x100000 ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧ (wProg.base + BitVec.ofNat 64 i).toNat < 0x101be8) ∨
        (0x200000 ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧ (wProg.base + BitVec.ofNat 64 i).toNat < 0x200788) ∨
        (0x300000 ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧ (wProg.base + BitVec.ofNat 64 i).toNat < 0x300008) ∨
        (0x500000 - 48 ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧ (wProg.base + BitVec.ofNat 64 i).toNat < 0x500000)) := by omega
    have hnot2 : ¬(0x401000 ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧ (wProg.base + BitVec.ofNat 64 i).toNat < 0x40105c) := by omega
    have hcell : wBaseMem.cells (wProg.base + BitVec.ofNat 64 i) = wCodeP.cells (wProg.base + BitVec.ofNat 64 i) := by
      dsimp only [wBaseMem]; simp only [hnot1, hnot2, ite_false]
    obtain ⟨hr, hp, hl⟩ := hbytes i hi
    exact ⟨by simpa [Arm64.Memory.read8, hcell] using hr,
      by simpa [Arm64.Memory.perm, hcell] using hp,
      by simpa [Arm64.Memory.isLazyFree, hcell] using hl⟩
  have hlen : wProg.code.length = 56 := by
    simpa [wProg] using (ofWords_code_length wBase (linkedWords wBase wCBase)).trans (by decide)
  have h2 : wProg.CodeLoaded wMem1 :=
    codeLoaded_write64_outside h1 rfl hlen (0x100000 + GetValidatorChurnLimit.validatorsOffset .minimal) _ (by unfold Fits; decide)
      (fun p hp hw => by
        change 0x101128 ≤ p.toNat ∧ p.toNat < 0x101130 at hp
        change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400038 at hw; omega)
  exact codeLoaded_write64_outside h2 rfl hlen (0x200000 + GetValidatorChurnLimit.churnLimitQuotientOffset) 1#64 (by unfold Fits; decide)
    (fun p hp hw => by
      change 0x2000a0 ≤ p.toNat ∧ p.toNat < 0x2000a8 at hp
      change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400038 at hw; omega)

private theorem wLoadC : wCProg.CodeLoaded wMem := by
  have h0 : wCProg.CodeLoaded wCodeC :=
    mkCodeMem_codeLoaded wCBase (cPresetWords .minimal) rfl (by decide)
  have h1 : wCProg.CodeLoaded wBaseMem := by
    unfold Arm64.Program.CodeLoaded at h0 ⊢
    obtain ⟨hal, hfit, hbytes⟩ := h0
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hlen : wCProg.code.length = 92 := by
      simpa [wCProg] using (ofWords_code_length wCBase (cPresetWords .minimal).toList).trans (by decide)
    have hi92 : i < 92 := by rwa [hlen] at hi
    have hlt_i : i < 2 ^ 64 := by omega
    have hlt_sum : 0x401000 + i < 2 ^ 64 := by omega
    have hlo : 0x401000 ≤ (wCProg.base + BitVec.ofNat 64 i).toNat := by
      change 0x401000 ≤ (wCBase + BitVec.ofNat 64 i).toNat
      rw [BitVec.toNat_add, show wCBase.toNat = 0x401000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_sum]; omega
    have hhi : (wCProg.base + BitVec.ofNat 64 i).toNat < 0x40105c := by
      change (wCBase + BitVec.ofNat 64 i).toNat < 0x40105c
      rw [BitVec.toNat_add, show wCBase.toNat = 0x401000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_sum]; omega
    have hnot1 : ¬((0x100000 ≤ (wCProg.base + BitVec.ofNat 64 i).toNat ∧ (wCProg.base + BitVec.ofNat 64 i).toNat < 0x101be8) ∨
        (0x200000 ≤ (wCProg.base + BitVec.ofNat 64 i).toNat ∧ (wCProg.base + BitVec.ofNat 64 i).toNat < 0x200788) ∨
        (0x300000 ≤ (wCProg.base + BitVec.ofNat 64 i).toNat ∧ (wCProg.base + BitVec.ofNat 64 i).toNat < 0x300008) ∨
        (0x500000 - 48 ≤ (wCProg.base + BitVec.ofNat 64 i).toNat ∧ (wCProg.base + BitVec.ofNat 64 i).toNat < 0x500000)) := by omega
    have hcond : 0x401000 ≤ (wCProg.base + BitVec.ofNat 64 i).toNat ∧ (wCProg.base + BitVec.ofNat 64 i).toNat < 0x40105c := ⟨hlo, hhi⟩
    have hcell : wBaseMem.cells (wCProg.base + BitVec.ofNat 64 i) = wCodeC.cells (wCProg.base + BitVec.ofNat 64 i) := by
      dsimp only [wBaseMem]
      rw [ite_eq_right hnot1, ite_eq_left hcond]
    obtain ⟨hr, hp, hl⟩ := hbytes i hi
    exact ⟨by simpa [Arm64.Memory.read8, hcell] using hr,
      by simpa [Arm64.Memory.perm, hcell] using hp,
      by simpa [Arm64.Memory.isLazyFree, hcell] using hl⟩
  have hlen : wCProg.code.length = 92 := by
    simpa [wCProg] using (ofWords_code_length wCBase (cPresetWords .minimal).toList).trans (by decide)
  have h2 : wCProg.CodeLoaded wMem1 :=
    codeLoaded_write64_outside h1 rfl hlen (0x100000 + GetValidatorChurnLimit.validatorsOffset .minimal) _ (by unfold Fits; decide)
      (fun p hp hw => by
        change 0x101128 ≤ p.toNat ∧ p.toNat < 0x101130 at hp
        change 0x401000 ≤ p.toNat ∧ p.toNat < 0x40105c at hw; omega)
  exact codeLoaded_write64_outside h2 rfl hlen (0x200000 + GetValidatorChurnLimit.churnLimitQuotientOffset) 1#64 (by unfold Fits; decide)
    (fun p hp hw => by
      change 0x2000a0 ≤ p.toNat ∧ p.toNat < 0x2000a8 at hp
      change 0x401000 ≤ p.toNat ∧ p.toNat < 0x40105c at hw; omega)

private theorem wPartOff : GetValidatorChurnLimit.validatorsPartOffset wMem.read8 (toChurnArgs wArgs) =
    GetValidatorChurnLimit.beaconStateMinBytes .minimal := by
  unfold GetValidatorChurnLimit.validatorsPartOffset GetValidatorChurnLimit.validatorsPartOffsetAt
  have hagree : ∀ j < 8, wMem.read8 (addr (0x100000 + GetValidatorChurnLimit.validatorsOffset .minimal + j)) =
      wMem1.read8 (addr (0x100000 + GetValidatorChurnLimit.validatorsOffset .minimal + j)) := by
    intro j hj
    exact read8_write64_outside wMem1 (0x200000 + GetValidatorChurnLimit.churnLimitQuotientOffset)
      (by unfold Fits; decide) 1#64 _ (by
        dsimp only [addr, GetValidatorChurnLimit.validatorsOffset, GetValidatorChurnLimit.churnLimitQuotientOffset]
        change ¬(0x2000a0 ≤ (BitVec.ofNat 64 (0x100000 + 4392 + j)).toNat ∧
          (BitVec.ofNat 64 (0x100000 + 4392 + j)).toNat < 0x2000a8)
        bv_omega)
  have hu : u64At wMem.read8 (0x100000 + GetValidatorChurnLimit.validatorsOffset .minimal) =
      u64At wMem1.read8 (0x100000 + GetValidatorChurnLimit.validatorsOffset .minimal) :=
    u64At_eq_of_agree hagree
  change u64At wMem.read8 (0x100000 + GetValidatorChurnLimit.validatorsOffset .minimal) = _
  rw [hu]
  unfold wMem1
  rw [readLE_write64 wBaseMem (0x100000 + GetValidatorChurnLimit.validatorsOffset .minimal) _ (by unfold Fits; decide),
    BitVec.toNat_ofNat]
  decide

private theorem wPartCnt : GetValidatorChurnLimit.validatorsCount wMem.read8 (toChurnArgs wArgs) = 0 := by
  unfold GetValidatorChurnLimit.validatorsCount GetValidatorChurnLimit.validatorsCountAt
  have h0 : ∀ j < 8, wMem.read8 (addr (wArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal + j)) = 0#8 := by
    intro j hj
    have hw1 : wMem.read8 (addr (wArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal + j)) =
        wMem1.read8 (addr (wArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal + j)) :=
      read8_write64_outside wMem1 (0x200000 + GetValidatorChurnLimit.churnLimitQuotientOffset)
        (by unfold Fits; decide) 1#64 _ (by
          dsimp only [addr, wArgs, GetValidatorChurnLimit.validatorsCountOffset, GetValidatorChurnLimit.churnLimitQuotientOffset]
          change ¬(0x2000a0 ≤ (BitVec.ofNat 64 (0x100000 + 4400 + j)).toNat ∧
            (BitVec.ofNat 64 (0x100000 + 4400 + j)).toNat < 0x2000a8)
          bv_omega)
    have hw0 : wMem1.read8 (addr (wArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal + j)) =
        wBaseMem.read8 (addr (wArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal + j)) :=
      read8_write64_outside wBaseMem (0x100000 + GetValidatorChurnLimit.validatorsOffset .minimal)
        (by unfold Fits; decide) _ _ (by
          dsimp only [addr, wArgs, GetValidatorChurnLimit.validatorsOffset, GetValidatorChurnLimit.validatorsCountOffset]
          change ¬(0x101128 ≤ (BitVec.ofNat 64 (0x100000 + 4400 + j)).toNat ∧
            (BitVec.ofNat 64 (0x100000 + 4400 + j)).toNat < 0x101130)
          bv_omega)
    rw [hw1, hw0]
    have hcell : wBaseMem.cells (addr (wArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal + j)) =
        some (some Perm.rw, 0#8) := by
      have hlo : 0x100000 ≤ (addr (wArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal + j)).toNat := by
        change 0x100000 ≤ (BitVec.ofNat 64 (0x100000 + 4400 + j)).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hhi : (addr (wArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal + j)).toNat < 0x101be8 := by
        change (BitVec.ofNat 64 (0x100000 + 4400 + j)).toNat < 0x101be8
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      dsimp only [wBaseMem]
      rw [ite_eq_left (Or.inl ⟨hlo, hhi⟩)]
    simp [Arm64.Memory.read8, hcell]
  change u64At wMem.read8 (wArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal) = 0
  simp only [u64At, readLE, byteAt]
  have b0 := h0 0 (by omega); have b1 := h0 1 (by omega); have b2 := h0 2 (by omega); have b3 := h0 3 (by omega)
  have b4 := h0 4 (by omega); have b5 := h0 5 (by omega); have b6 := h0 6 (by omega); have b7 := h0 7 (by omega)
  simp only [Nat.add_zero] at b0
  rw [b0, b1, b2, b3, b4, b5, b6, b7]; decide

private theorem wQuot : GetValidatorChurnLimit.churnLimitQuotient wMem.read8 (toChurnArgs wArgs) = 1 := by
  unfold GetValidatorChurnLimit.churnLimitQuotient wMem
  change u64At (wMem1.write64 (addr (0x200000 + GetValidatorChurnLimit.churnLimitQuotientOffset)) 1#64).read8
    (0x200000 + GetValidatorChurnLimit.churnLimitQuotientOffset) = 1
  rw [readLE_write64 wMem1 (0x200000 + GetValidatorChurnLimit.churnLimitQuotientOffset) 1#64 (by unfold Fits; decide)]
  decide

private theorem wPerm_rw (p : BitVec 64)
    (h : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200788) ∨
         (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) ∨
         (0x500000 - 48 ≤ p.toNat ∧ p.toNat < 0x500000)) :
    wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
  have hcell : wBaseMem.cells p = some (some Perm.rw, 0#8) := by
    dsimp only [wBaseMem]; simp [h]
  have hp0 : wBaseMem.perm p = some Perm.rw := by simp [Arm64.Memory.perm, hcell]; rfl
  have hl0 : wBaseMem.isLazyFree p = false := by simp [Arm64.Memory.isLazyFree, hcell]; rfl
  refine ⟨?_, ?_⟩
  · dsimp only [wMem, wMem1]; rw [perm_write64, perm_write64, hp0]
  · dsimp only [wMem, wMem1]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hl0)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ⟨⟨rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · show GetValidatorActivationChurnLimit.entry wMem.read8 wArgs
    refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, by decide, by unfold Fits; decide, ?_,
        by decide, by unfold Fits; decide, ?_, ?_, ?_⟩
    · rw [wPartOff]; decide
    · rw [wPartOff]; decide
    · rw [wPartOff, wPartCnt]; unfold Fits; decide
    · rw [wQuot]; omega
    · unfold Apart wArgs; decide
    · rw [wPartOff, wPartCnt]; unfold Apart wArgs; decide
    · unfold Apart wArgs; decide
  · refine
      { loaded := wLoadP
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := by simp [argsList, GetValidatorActivationChurnLimit.argsList] at hi; exact hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [wEnv, wState, wRegs, argReg, wArgs, argsList, GetValidatorActivationChurnLimit.argsList, addr,
              Arm64.State.readReg64, RegFile.write, RegFile.read]
        argFit := by decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          unfold stack at hp
          change wSp.toNat - 48 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
          rw [show wSp.toNat = 0x500000 from rfl] at hp
          refine ⟨?_, ?_, ?_⟩
          · intro hc; unfold image Within at hc
            change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 56 at hc
            rw [show wBase.toNat = 0x400000 from rfl] at hc; omega
          · intro hr
            rcases hr with hst | hpart | hcfg
            · change Within wArgs.state (GetValidatorChurnLimit.beaconStateMinBytes .minimal) p at hst
              unfold Within wArgs at hst; dsimp only at hst
              have : GetValidatorChurnLimit.beaconStateMinBytes .minimal = 0x1be8 := rfl
              omega
            · rw [wPartOff, wPartCnt] at hpart
              change Within (wArgs.state + 0x1be8) (GetValidatorChurnLimit.validatorMemBytes * 0) p at hpart
              unfold Within at hpart; omega
            · change Within wArgs.config GetValidatorChurnLimit.configSize p at hcfg
              unfold Within wArgs at hcfg; dsimp only at hcfg
              have : GetValidatorChurnLimit.configSize = 0x788 := rfl
              omega
          · intro hw; change Within wArgs.out 8 p at hw
            unfold Within wArgs at hw; dsimp only at hw; omega
        dataApart := fun p hw hc => by
          change Within wArgs.out 8 p at hw
          unfold Within wArgs at hw; dsimp only at hw
          unfold image Within at hc
          change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 56 at hc
          rw [show wBase.toNat = 0x400000 from rfl] at hc; omega
        stackPerm := fun p hp => by
          unfold stack at hp
          change wSp.toNat - 48 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
          rw [show wSp.toNat = 0x500000 from rfl] at hp
          have hpm := wPerm_rw p (Or.inr (Or.inr (Or.inr hp)))
          simp [wEnv, wState, Arm64.Memory.canRead, Arm64.Memory.canWrite,
            Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, hpm.1, hpm.2]; decide
        readPerm := fun p hp => by
          have hpm : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
            rcases hp with hst | hpart | hcfg
            · change Within wArgs.state (GetValidatorChurnLimit.beaconStateMinBytes .minimal) p at hst
              unfold Within wArgs at hst; dsimp only at hst
              have : GetValidatorChurnLimit.beaconStateMinBytes .minimal = 0x1be8 := rfl
              exact wPerm_rw p (Or.inl (by omega))
            · rw [wPartOff, wPartCnt] at hpart
              change Within (wArgs.state + 0x1be8) (GetValidatorChurnLimit.validatorMemBytes * 0) p at hpart
              unfold Within at hpart; omega
            · change Within wArgs.config GetValidatorChurnLimit.configSize p at hcfg
              unfold Within wArgs at hcfg; dsimp only at hcfg
              have : GetValidatorChurnLimit.configSize = 0x788 := rfl
              exact wPerm_rw p (Or.inr (Or.inl (by omega)))
          simp [wEnv, wState, Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            hpm.1, hpm.2]; decide
        writePerm := fun p hp => by
          change Within wArgs.out 8 p at hp
          unfold Within wArgs at hp; dsimp only at hp
          have hpm := wPerm_rw p (Or.inr (Or.inr (Or.inl (by omega))))
          simp [wEnv, wState, Arm64.Memory.canRead, Arm64.Memory.canWrite,
            Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, hpm.1, hpm.2]; decide }
  · refine ⟨wCBase, rfl, ?_, by decide, wLoadC, ?_⟩
    · unfold CallReach callImm; decide
    · intro q hw hst
      unfold Within at hw; unfold stack at hst
      change 0x401000 ≤ q.toNat ∧ q.toNat < 0x401000 + 4 * 23 at hw
      change 0x500000 - 48 ≤ q.toNat ∧ q.toNat < 0x500000 at hst; omega

end Witness

end Lantern.Proofs.ARM64.lantern_get_validator_activation_churn_limit

namespace Lantern.ARM64.lantern_get_validator_activation_churn_limit

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetValidatorActivationChurnLimit.Args :=
  Lantern.Proofs.ARM64.lantern_get_validator_activation_churn_limit.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.GetValidatorActivationChurnLimit.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_validator_activation_churn_limit.stepBound

theorem equal :
    Lantern.Reference.GetValidatorActivationChurnLimit.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_validator_activation_churn_limit.equal

theorem publicTrace :
    Lantern.Reference.GetValidatorActivationChurnLimit.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_validator_activation_churn_limit.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetValidatorActivationChurnLimit.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_validator_activation_churn_limit.nonVacuity

end Lantern.ARM64.lantern_get_validator_activation_churn_limit
