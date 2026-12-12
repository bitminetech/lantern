import LanternReference.GetFinalityDelay
import LanternModels.ARM64
import LanternModels.ARM64.lantern_get_finality_delayImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_get_previous_epoch.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal equivalence proof for `lantern_get_finality_delay`.
Composes `_root_.Lantern.ARM64.lantern_get_previous_epoch.equal` across the `bl`
relocation site in both `mainnet` (60 bytes) and `minimal` (52 bytes) variants.
-/
noncomputable section

namespace Lantern.Proofs.ARM64.lantern_get_finality_delay

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_finality_delay
open Lantern.Reference
open Lantern.Reference.GetFinalityDelay
open Lantern.Contract
open Lantern.Proofs.ARM64
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

abbrev spec := Lantern.Reference.GetFinalityDelay.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetFinalityDelay.argsList a

def stepBound : Lantern.Reference.Memory → Args → Nat :=
  fun _ a => if a.preset = .mainnet then 46 else 44

abbrev mkEvent := Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def linkedArr (p : Preset) (base c0Base : BitVec 64) : Array (BitVec 32) :=
  match p with
  | .mainnet => #[
      words0[0], words0[1], words0[2], words0[3],
      blWord (callImm (base + 16#64) c0Base),
      words0[5], words0[6], words0[7], words0[8], words0[9],
      words0[10], words0[11], words0[12], words0[13], words0[14]
    ]
  | .minimal => #[
      words1[0], words1[1], words1[2], words1[3],
      blWord (callImm (base + 16#64) c0Base),
      words1[5], words1[6], words1[7], words1[8], words1[9],
      words1[10], words1[11], words1[12]
    ]

def linkedWords (p : Preset) (base c0Base : BitVec 64) : List (BitVec 32) :=
  (linkedArr p base c0Base).toList

abbrev c0Words := Lantern.Models.ARM64.lantern_get_previous_epoch.words0
abbrev c0LinkedWords := Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedWords
abbrev c1LinkedArr := Lantern.Proofs.ARM64.lantern_get_current_epoch.linkedArr
abbrev c1CallImm := callImm
abbrev c1CallReach := CallReach
abbrev c2Words := Lantern.Models.ARM64.lantern_saturating_sub.words0
abbrev c3Words (p : Preset) := Lantern.ARM64.lantern_compute_epoch_at_slot.presetWords p

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  e.textBytes = (presetBytes p).size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ c0Base c1Base c2Base c3Base : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base c0Base) ∧
    CallReach (e.base + 16#64) c0Base ∧
    CallReach (c0Base + 16#64) c1Base ∧
    CallReach (c0Base + 40#64) c2Base ∧
    c1CallReach (c1Base + 12#64) c3Base ∧
    e.calleeName c0Base = "lantern_get_previous_epoch" ∧
    e.calleeName c1Base = "lantern_get_current_epoch" ∧
    e.calleeName c2Base = "lantern_saturating_sub" ∧
    e.calleeName c3Base = "lantern_compute_epoch_at_slot" ∧
    (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded e.state.mem ∧
    (∀ addr, Within c0Base.toNat 52 addr → ¬Contract.stack e addr) ∧
    (∀ addr, Within c1Base.toNat 24 addr → ¬Contract.stack e addr) ∧
    (∀ addr, Within c2Base.toNat 28 addr → ¬Contract.stack e addr) ∧
    (∀ addr, Within c3Base.toNat 20 addr → ¬Contract.stack e addr)

def fixEnv (e : Contract.Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ### Decoded Instructions -/

private def i0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
private def i1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2 : Arm64.Instr := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
private def i3 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 0x20#12 false
private def i5 : Arm64.Instr := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
private def i6 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset .sp 32#64)
private def iMain7 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x01c0#16 0
private def iMain8 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x0029#16 16
private def iMain9 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
private def iMin7 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0x1bc0#64)
private def iTail0 : Arm64.Instr := .addSubShift .W64 .SUB (.gpr 2#5) (.gpr 2#5) (.gpr 3#5) .LSL 0
private def iTail1 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def iTail2 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def iTail3 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
private def iTail4 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_w0_0 : decode words0[0] = some i0 := by decide
private theorem dec_w0_1 : decode words0[1] = some i1 := by decide
private theorem dec_w0_2 : decode words0[2] = some i2 := by decide
private theorem dec_w0_3 : decode words0[3] = some i3 := by decide
private theorem dec_w0_5 : decode words0[5] = some i5 := by decide
private theorem dec_w0_6 : decode words0[6] = some i6 := by decide
private theorem dec_w0_7 : decode words0[7] = some iMain7 := by decide
private theorem dec_w0_8 : decode words0[8] = some iMain8 := by decide
private theorem dec_w0_9 : decode words0[9] = some iMain9 := by decide
private theorem dec_w0_10 : decode words0[10] = some iTail0 := by decide
private theorem dec_w0_11 : decode words0[11] = some iTail1 := by decide
private theorem dec_w0_12 : decode words0[12] = some iTail2 := by decide
private theorem dec_w0_13 : decode words0[13] = some iTail3 := by decide
private theorem dec_w0_14 : decode words0[14] = some iTail4 := by decide

private theorem dec_w1_0 : decode words1[0] = some i0 := by decide
private theorem dec_w1_1 : decode words1[1] = some i1 := by decide
private theorem dec_w1_2 : decode words1[2] = some i2 := by decide
private theorem dec_w1_3 : decode words1[3] = some i3 := by decide
private theorem dec_w1_5 : decode words1[5] = some i5 := by decide
private theorem dec_w1_6 : decode words1[6] = some i6 := by decide
private theorem dec_w1_7 : decode words1[7] = some iMin7 := by decide
private theorem dec_w1_8 : decode words1[8] = some iTail0 := by decide
private theorem dec_w1_9 : decode words1[9] = some iTail1 := by decide
private theorem dec_w1_10 : decode words1[10] = some iTail2 := by decide
private theorem dec_w1_11 : decode words1[11] = some iTail3 := by decide
private theorem dec_w1_12 : decode words1[12] = some iTail4 := by decide

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setMem (s : Arm64.State) (mem : Arm64.Memory) (r : Arm64.Reg) :
    (s.setMem mem).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPState (s : Arm64.State) (ps : PState) (r : Arm64.Reg) :
    (s.setPState ps).readReg64 r = s.readReg64 r := rfl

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

/-! ### DWalk Lifting & Memory Helpers -/

private theorem fetchMem_ofWords_eq (base1 base2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords base1 w1).fetchMem m pc =
      (Arm64.Program.ofWords base2 w2).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

private theorem dwalk_change_prog {base1 base2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mkEv : Arm64.Instr → Arm64.State → Event} {d : Nat} {s f : Arm64.State} {evs : List Event}
    (hw : DWalk (Arm64.Program.ofWords base1 w1) mkEv d s f evs) :
    DWalk (Arm64.Program.ofWords base2 w2) mkEv d s f evs := by
  induction hw with
  | last hrun hfetch hret halive =>
    exact .last hrun ((fetchMem_ofWords_eq base1 base2 w1 w2 _ _).symm.trans hfetch) hret halive
  | step hrun hfetch hinner _ ih =>
    exact .step hrun ((fetchMem_ofWords_eq base1 base2 w1 w2 _ _).symm.trans hfetch) hinner ih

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

private theorem dwalk_split_aux (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event) :
    ∀ {m : Nat} {s f : Arm64.State} {evs : List Event},
      DWalk prog mkEv m s f evs →
      ∀ (d : Nat), m = d + 1 →
        ∃ fc evsC evsRest,
          DWalk prog mkEv d s fc evsC ∧
          DWalk prog mkEv 0 fc f evsRest ∧
          evs = evsC ++ evsRest
  | _, s, f, _, h, d, hm => by
    subst hm
    cases h with
    | @step _ _ _ i _ hrun hfetch _ hrest =>
      by_cases hcall : isCall i = true
      · have hda : depthAfter i (d + 1) = (d + 1) + 1 := depthAfter_call (d + 1) hcall
        have hda' : depthAfter i d = d + 1 := depthAfter_call d hcall
        have hnr : isReturn i = false := by cases i <;> simp_all [isCall, isReturn]
        obtain ⟨fc, evsC, evsRest, hwC, hwRest, hevs⟩ := dwalk_split_aux prog mkEv hrest (d + 1) hda
        refine ⟨fc, mkEv i s :: evsC, evsRest, .step hrun hfetch (fun h => by simp [hnr] at h) ?_, hwRest, by simp [hevs]⟩
        rwa [hda']
      · have hncall : isCall i = false := Bool.eq_false_iff.mpr hcall
        by_cases hret : isReturn i = true
        · have hda : depthAfter i (d + 1) = d := by rw [depthAfter_ret (d + 1) hret]; omega
          cases d with
          | zero =>
            rw [hda] at hrest
            have halive : (prog.evalInst i s).status = .Running := by
              cases hrest with
              | last hr _ _ _ => exact hr
              | step hr _ _ _ => exact hr
            exact ⟨prog.evalInst i s, [mkEv i s], _, .last hrun hfetch hret halive, hrest, rfl⟩
          | succ d' =>
            have hda' : depthAfter i (d' + 1) = d' := by rw [depthAfter_ret (d' + 1) hret]; omega
            obtain ⟨fc, evsC, evsRest, hwC, hwRest, hevs⟩ := dwalk_split_aux prog mkEv hrest d' hda
            refine ⟨fc, mkEv i s :: evsC, evsRest, .step hrun hfetch (fun h => by omega) ?_, hwRest, by simp [hevs]⟩
            rwa [hda']
        · have hnret : isReturn i = false := Bool.eq_false_iff.mpr hret
          have hda : depthAfter i (d + 1) = d + 1 := depthAfter_flat (d + 1) hnret hncall
          have hda' : depthAfter i d = d := depthAfter_flat d hnret hncall
          obtain ⟨fc, evsC, evsRest, hwC, hwRest, hevs⟩ := dwalk_split_aux prog mkEv hrest d hda
          refine ⟨fc, mkEv i s :: evsC, evsRest, .step hrun hfetch (fun h => by simp [hnret] at h) ?_, hwRest, by simp [hevs]⟩
          rwa [hda']

private theorem dwalk_split_call {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s f : Arm64.State} {evs : List Event}
    (hw : DWalk prog mkEv 1 s f evs) :
    ∃ fc evsC evsRest,
      DWalk prog mkEv 0 s fc evsC ∧
      DWalk prog mkEv 0 fc f evsRest ∧
      evs = evsC ++ evsRest :=
  dwalk_split_aux prog mkEv hw 0 rfl

private theorem perm_write8 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm p = m.perm p := by
  by_cases hpa : p = a
  · subst hpa
    simp only [Arm64.Memory.perm, Arm64.Memory.write8, Arm64.Memory.rawPerm, ite_true]
    cases hc : m.cells p with
    | none => rfl
    | some cell => rcases cell with ⟨op, _⟩; cases op <;> rfl
  · simp [Arm64.Memory.perm, Arm64.Memory.write8, hpa]

private theorem isLazyFree_write8_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8)
    (h : m.isLazyFree p = false) :
    (m.write8 a v).isLazyFree p = false := by
  by_cases hpa : p = a
  · subst hpa
    unfold Arm64.Memory.isLazyFree Arm64.Memory.write8
    cases hc : m.rawPerm p <;> simp
  · simpa [Arm64.Memory.isLazyFree, Arm64.Memory.write8, hpa] using h

private theorem perm_write64 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write64, perm_write8]

private theorem isLazyFree_write64_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (h : m.isLazyFree p = false) :
    (m.write64 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write64]
  repeat (first | apply isLazyFree_write8_false | exact h)

private theorem allPerm_of_forall {m : Arm64.Memory} {p : Option Perm → Bool} {base : BitVec 64} :
    ∀ n : Nat, (∀ j < n, p (m.perm (base + BitVec.ofNat 64 j)) = true) →
      m.allPerm p base n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Arm64.Memory.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allPerm_of_forall n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem allNoLazyFree_of_forall {m : Arm64.Memory} {base : BitVec 64} :
    ∀ n : Nat, (∀ j < n, m.isLazyFree (base + BitVec.ofNat 64 j) = false) →
      m.allNoLazyFree base n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨by simpa using h 0 (by omega), allNoLazyFree_of_forall n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem canWrite8_of_canWrite1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 8, m.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite base 8 = true := by
  apply allPerm_of_forall 8
  intro j hj
  have hj1 := h j hj
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hj1
  exact hj1

private theorem canRead8_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 8, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 8 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 8 fun j hj => ?_, allNoLazyFree_of_forall 8 fun j hj => ?_⟩
  · have hj1 := h j hj
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true, Bool.and_true] at hj1
    exact hj1.1
  · have hj1 := h j hj
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true, Bool.and_true, Bool.not_eq_true'] at hj1
    exact hj1.2

private theorem allPerm_w_at {m : Arm64.Memory} {base : BitVec 64} :
    ∀ (n k : Nat), k < n →
      m.allPerm (fun p => p.w && !p.x) base n = true →
      ∃ q, m.perm (base + BitVec.ofNat 64 k) = some q ∧ q.w = true ∧ q.x = false
  | 0, _, hk, _ => by omega
  | n + 1, 0, _, h => by
    simp only [Arm64.Memory.allPerm, Bool.and_eq_true] at h
    cases hp : m.perm base with
    | none => simp [hp] at h
    | some q =>
      simp only [hp, Bool.not_eq_true'] at h
      refine ⟨q, by simpa using hp, h.1.1, h.1.2⟩
  | n + 1, k + 1, hk, h => by
    simp only [Arm64.Memory.allPerm, Bool.and_eq_true] at h
    obtain ⟨q, hq1, hq2, hq3⟩ := allPerm_w_at n k (by omega) h.2
    refine ⟨q, ?_, hq2, hq3⟩
    have ha : base + BitVec.ofNat 64 (k + 1) = base + 1#64 + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rwa [ha]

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
  obtain ⟨ha, hf, hb⟩ := h
  refine ⟨ha, hf, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hb i hi
  exact ⟨(hr i hi).trans h1, (hp _).trans h2, hl _ h3⟩

private theorem read8_write8_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8]

private theorem read8_write8_ne (m : Arm64.Memory) {a p : BitVec 64} (v : BitVec 8) (hne : p ≠ a) :
    (m.write8 a v).read8 p = m.read8 p := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8, hne]

private theorem read8_write64_outside (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 64) (p : BitVec 64)
    (h : ∀ j < 8, p ≠ a + BitVec.ofNat 64 j) :
    (m.write64 a v).read8 p = m.read8 p := by
  simp only [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (h 7 (by omega)), read8_write8_ne _ _ (h 6 (by omega)),
    read8_write8_ne _ _ (h 5 (by omega)), read8_write8_ne _ _ (h 4 (by omega)),
    read8_write8_ne _ _ (h 3 (by omega)), read8_write8_ne _ _ (h 2 (by omega)),
    read8_write8_ne _ _ (h 1 (by omega)), read8_write8_ne _ _ (h 0 (by omega))]

private theorem read8_write64_of_rx (m : Arm64.Memory) (a v q : BitVec 64)
    (hcw : m.canWrite a 8 = true) (hrx : m.perm q = some Perm.rx) :
    (m.write64 a v).read8 q = m.read8 q := by
  apply read8_write64_outside
  intro j hj heq
  simp only [Arm64.Memory.canWrite] at hcw
  obtain ⟨p', hp1, _, hp3⟩ := allPerm_w_at 8 j hj hcw
  rw [← heq, hrx] at hp1
  cases hp1
  simp [Perm.rx] at hp3

private theorem codeLoaded_of_rx_eq {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (h : prog.CodeLoaded m1)
    (hrx : ∀ q, m1.perm q = some Perm.rx → m2.read8 q = m1.read8 q)
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  apply codeLoaded_of_mem_eq h _ hp hl
  intro i hi
  rw [Arm64.Program.CodeLoaded] at h
  exact hrx _ ((h.2.2 i hi).2.1)

private theorem callReach_add {site target : BitVec 64} (h : CallReach site target) :
    site + (((callImm site target).signExtend 64) <<< 2) = target := by
  rw [h]; bv_omega

private theorem codeLoaded_write64_of_canWrite (prog : Arm64.Program) (m : Arm64.Memory)
    (a v : BitVec 64) (h : prog.CodeLoaded m) (hcw : m.canWrite a 8 = true) :
    prog.CodeLoaded (m.write64 a v) := by
  apply codeLoaded_of_rx_eq h (fun q hrx => read8_write64_of_rx m a v q hcw hrx)
    (fun p => perm_write64 m a p v) (fun p hp => isLazyFree_write64_false m a p v hp)

private theorem pack_extractLsb8 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  by_cases h0 : i < 8
  · simp [h0, BitVec.getLsbD_eq_getElem, hi]
  · by_cases h1 : i - 8 < 8
    · simp [h0, h1, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
    · by_cases h2 : i - 8 - 8 < 8
      · simp [h0, h1, h2, show 16 + (i - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
      · by_cases h3 : i - 8 - 8 - 8 < 8
        · simp [h0, h1, h2, h3, show 24 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
        · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, h4, show 32 + (i - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
          · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, h5, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
            · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, h6, show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
              · simp [h0, h1, h2, h3, h4, h5, h6, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]

private theorem read8_write64_byte (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 64)
    (j : Nat) (hj : j < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hInj : ∀ k < 8, k ≠ j → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k := by
    intro k hk hne heq
    have heq' : (BitVec.ofNat 64 j).toNat = (BitVec.ofNat 64 k).toNat := by bv_omega
    simp only [BitVec.toNat_ofNat] at heq'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq'
    omega
  simp only [Arm64.Memory.write64]
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)), read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)), read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)), read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 1 (by omega) (by omega)), BitVec.add_zero, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)), read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)), read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)), read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)), read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)), read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)), read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)), read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)), read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)), read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)), read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)), read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)), read8_write8_eq]
  · rw [read8_write8_eq]

private theorem read64_write64 (m : Arm64.Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64
  dsimp only
  rw [show (a + 0#64 : BitVec 64) = a + BitVec.ofNat 64 0 from rfl,
    read8_write64_byte m a v 0 (by omega), read8_write64_byte m a v 1 (by omega),
    read8_write64_byte m a v 2 (by omega), read8_write64_byte m a v 3 (by omega),
    read8_write64_byte m a v 4 (by omega), read8_write64_byte m a v 5 (by omega),
    read8_write64_byte m a v 6 (by omega), read8_write64_byte m a v 7 (by omega)]
  exact pack_extractLsb8 v

private theorem bv_sub_off_add_eq (sp : BitVec 64) (k j : Nat) (hk8 : 8 ≤ k) (hk : k ≤ 112) (hj : j < k)
    (h112 : 112 ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j).toNat = sp.toNat - k + j := by
  have hk64 : k < 2 ^ 64 := by omega
  have hj64 : j < 2 ^ 64 := by omega
  have hsub : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
    have hsp : sp.toNat < 2 ^ 64 := sp.isLt
    omega
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64]
  have hsp : sp.toNat < 2 ^ 64 := sp.isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv_sub_off_add_lt (sp : BitVec 64) (k j : Nat) (hk : 8 ≤ k ∧ k ≤ 112) (hj : j < k)
    (h112 : 112 ≤ sp.toNat) :
    sp.toNat - 112 ≤ (sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j).toNat ∧
    (sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j).toNat < sp.toNat := by
  rw [bv_sub_off_add_eq sp k j hk.1 hk.2 hj h112]
  omega

private theorem bv_add_neg48_eq (sp : BitVec 64) : sp + (-48#64) = sp - 48#64 := by bv_omega
private theorem bv_sub48_add_8 (sp : BitVec 64) : sp - 48#64 + 8#64 = sp - 40#64 := by bv_omega
private theorem bv_sub48_add_16 (sp : BitVec 64) : sp - 48#64 + 16#64 = sp - 32#64 := by bv_omega
private theorem bv_sub48_add_24 (sp : BitVec 64) : sp - 48#64 + 24#64 = sp - 24#64 := by bv_omega
private theorem bv_sub48_add_32 (sp : BitVec 64) : sp - 48#64 + 32#64 = sp - 16#64 := by bv_omega
private theorem bv_sub48_add_48 (sp : BitVec 64) : sp - 48#64 + 48#64 = sp := by bv_omega
private theorem bv_sub16_add_8 (sp : BitVec 64) : sp - 16#64 + 8#64 = sp - 8#64 := by bv_omega
private theorem bv_sub16_add_16 (sp : BitVec 64) : sp - 16#64 + 16#64 = sp := by bv_omega
private theorem bv_sub48_sub16 (sp : BitVec 64) : sp - 48#64 - 16#64 = sp - 64#64 := by bv_omega
private theorem bv_sub48_sub48 (sp : BitVec 64) : sp - 48#64 - 48#64 = sp - 96#64 := by bv_omega
private theorem bv_sub48_sub64 (sp : BitVec 64) : sp - 48#64 - 64#64 = sp - 112#64 := by bv_omega
private theorem bv_c0_sub48_sub8 (sp : BitVec 64) : sp - 48#64 - 8#64 = sp - 56#64 := by bv_omega
private theorem bv_c0_sub48_sub24 (sp : BitVec 64) : sp - 48#64 - 24#64 = sp - 72#64 := by bv_omega
private theorem bv_c0_sub48_sub32 (sp : BitVec 64) : sp - 48#64 - 32#64 = sp - 80#64 := by bv_omega
private theorem bv_c0_sub48_sub40 (sp : BitVec 64) : sp - 48#64 - 40#64 = sp - 88#64 := by bv_omega
private theorem bv_c0_sub48_sub56 (sp : BitVec 64) : sp - 48#64 - 56#64 = sp - 104#64 := by bv_omega
private theorem bv_sub_diff_sub48 (sp : BitVec 64) : (sp - (sp - 48#64)).toNat ≤ 112 := by bv_omega
private theorem bv_sub_diff_sub96 (sp : BitVec 64) : (sp - (sp - 96#64)).toNat ≤ 112 := by bv_omega
private theorem bv_sub_diff_sub112 (sp : BitVec 64) : (sp - (sp - 112#64)).toNat ≤ 112 := by bv_omega
private theorem bv_sub_self_le112 (sp : BitVec 64) : (sp - sp).toNat ≤ 112 := by bv_omega

private theorem sp_sub_aligned8 (sp : BitVec 64) (k : Nat)
    (h16 : sp.toNat % 16 = 0) (hk8 : k % 8 = 0) (hk : k ≤ sp.toNat) (hk64 : k < 2 ^ 64) :
    ((sp - BitVec.ofNat 64 k) &&& 7#64) = 0#64 := by
  have hsub : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
    have := sp.isLt; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, hsub]
  change (sp.toNat - k) % 8 = 0
  omega

private theorem sp_sub48_aligned16 (sp : BitVec 64) (h16 : sp.toNat % 16 = 0) (h48 : 48 ≤ sp.toNat) :
    (sp - 48#64).toNat % 16 = 0 := by
  have hsub : (sp - 48#64).toNat = sp.toNat - 48 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64)]
    have := sp.isLt; omega
  rw [hsub]; omega

private theorem adv_setMem_pc (s : State) (m : Arm64.Memory) :
    ((s.setMem m).advancePC).pc = s.pc + 4#64 := rfl

private theorem ldp_read_reg30' (s : Arm64.State) (r1 : Reg) (v1 v2 newSp : BitVec 64) :
    ((((s.writeReg64 .sp newSp).writeReg .W64 r1 v1).writeReg .W64 (.gpr 30#5) v2).advancePC).readReg64 (argReg 30) = v2 := by
  simp [State.advancePC, State.writeReg64, State.writeReg, State.readReg64, RegFile.read, RegFile.write, argReg]

private theorem filterMap_target_eq (l : List Event) :
    l.filterMap Event.target = (l.map Event.target).filterMap id := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hx : x.target with
    | none => rw [List.filterMap_cons_none hx, List.map_cons, List.filterMap_cons_none (f := id) hx, ih]
    | some val => rw [List.filterMap_cons_some hx, List.map_cons, List.filterMap_cons_some (f := id) (b := val) hx, ih]

private theorem linkedArr_mainnet_get (base c0Base : BitVec 64) (k : Nat) (hk : k < 5) :
    (linkedArr .mainnet base c0Base)[10 + k]! = words0[10 + k]! := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem linkedArr_minimal_get (base c0Base : BitVec 64) (k : Nat) (hk : k < 5) :
    (linkedArr .minimal base c0Base)[8 + k]! = words1[8 + k]! := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem linkedArr_size (p : Preset) (base c0Base : BitVec 64) :
    (linkedArr p base c0Base).size = if p = .mainnet then 15 else 13 := by
  cases p <;> rfl

private theorem extendVal_uxtx0 (x : BitVec 64) :
    extendVal .W64 x .UXTX 0 = x := by
  simp [extendVal]

private theorem addr_add_toNat_eq (base off : Nat) (hfit : base + off < 2 ^ 64) :
    BitVec.ofNat 64 base + BitVec.ofNat 64 off = BitVec.ofNat 64 (base + off) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hb64 : base < 2 ^ 64 := by omega
  have ho64 : off < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt ho64, Nat.mod_eq_of_lt hfit]

private theorem addWithCarry64_not_true (a b : BitVec 64) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry64
  dsimp only
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not]
  have ha := a.isLt
  have hb := b.isLt
  rw [show (if true = true then 1#65 else 0#65).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - b.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - b.toNat + a.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 1 + (2 ^ 64 - 1 - b.toNat + a.toNat) < 2 ^ 65),
    show 1 + (2 ^ 64 - 1 - b.toNat + a.toNat) = 2 ^ 64 - b.toNat + a.toNat by omega]

private theorem u64_sub_eq_ofNat (x y : Nat) (hx : x < 2 ^ 64) (hy : y ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  have hy64 : y < 2 ^ 64 := by omega
  have hxy64 : x - y < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy64, Nat.mod_eq_of_lt hxy64]
  omega

private theorem readLE_eq_of_within (m1 m2 : Lantern.Reference.Memory) (a k : Nat)
    (hk : k ≤ 8) (h : ∀ j < k, m1 (addr (a + j)) = m2 (addr (a + j))) :
    readLE m1 a k = readLE m2 a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k' ih =>
    unfold readLE
    have h0 : byteAt m1 a = byteAt m2 a := by
      unfold byteAt; rw [show a = a + 0 from rfl, h 0 (by omega)]
    have hrest : readLE m1 (a + 1) k' = readLE m2 (a + 1) k' :=
      ih (a + 1) (by omega) fun j hj => by
        rw [Nat.add_assoc]; exact h (1 + j) (by omega)
    rw [h0, hrest]

private theorem movz_movk_finalized_offset :
    ((0x01c0#16 : BitVec 16).zeroExtend 64 <<< 0) = 0x1c0#64 ∧
    (((0x1c0#64 : BitVec 64) &&& ~~~(0xffff#64 <<< 16)) ||| ((0x0029#16 : BitVec 16).zeroExtend 64 <<< 16)) =
      0x2901c0#64 := by
  decide

/-! ### Callee Trace Extraction (`c2`, `c1`, `c0`) -/

set_option maxHeartbeats 400000 in
private theorem callee2_trace_info {c2Base : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hload : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s.mem)
    (hpc : s.pc = c2Base)
    (hw : DWalk (Arm64.Program.ofWords c2Base c2Words.toList) mkEvent 0 s f evs) :
    (∀ p, f.mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
    (∀ q, s.mem.perm q = some Perm.rx → f.mem.read8 q = s.mem.read8 q) ∧
    f.pc = s.readReg64 (argReg 30) ∧
    f.sp = s.sp ∧
    evs.length = 7 ∧
    (∀ ev ∈ evs, ev.target = none) ∧
    (∀ ev ∈ evs, ev.low = s.sp) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := s.readReg64 (argReg 0), bytes := 8 },
       { write := false, address := s.readReg64 (argReg 1), bytes := 8 }] ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s.readReg64 (argReg 2), bytes := 8 }] := by
  let prog := Arm64.Program.ofWords c2Base c2Words.toList
  have hdec0 : Arm64.decode c2Words[0] =
      some (.ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)) := by decide
  have hdec1 : Arm64.decode c2Words[1] =
      some (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0#64)) := by decide
  have hdec2 : Arm64.decode c2Words[2] =
      some (.addSubShift .W64 .SUBS (.gpr 5#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) := by decide
  have hdec3 : Arm64.decode c2Words[3] =
      some (.condSelect .W64 .CSEL (.gpr 5#5) (.gpr 5#5) .xzr .HI) := by decide
  have hdec4 : Arm64.decode c2Words[4] =
      some (.str .X64 (.gpr 5#5) (.Offset (.gpr 2#5) 0#64)) := by decide
  have hdec5 : Arm64.decode c2Words[5] =
      some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) := by decide
  have hdec6 : Arm64.decode c2Words[6] = some (.ret (.gpr 30#5)) := by decide
  have hf0 : prog.fetchMem s.mem c2Base = Arm64.decode c2Words[0] := by
    simpa using fetch_word_at c2Base c2Words s.mem hload ⟨0, by decide⟩
  rcases hw with ⟨_, hfetch0, hisret0, _⟩ | ⟨_, hfetch0, _, hw1⟩
  · rw [hpc, hf0, hdec0] at hfetch0; cases hfetch0; simp [isReturn] at hisret0
  · rw [hpc, hf0, hdec0] at hfetch0; cases hfetch0
    let ci0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)
    let s1 := prog.evalInst ci0 s
    have hstep1 : s1.status ≠ .Running ∨
        (s1.mem = s.mem ∧ s1.pc = c2Base + 4#64 ∧ s1.sp = s.sp ∧
         s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) ∧
         s1.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) ∧
         s1.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5)) := by
      dsimp only [s1, ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
      by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 0#64)) = true
      · left; simp [h1, State.setStatus]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 0#64)).1 MemWidth.X64.bytes) = true
        · left; simp [h2, State.setStatus]
        · right
          simp only [h2, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, by simp [evalAddrMode, State.advancePC, State.writeReg64, State.writeReg, hpc],
            rfl,
            (readReg64_advancePC _ _).trans (writeReg64_readReg64_diff s 3#5 1#5 _ (by decide)),
            (readReg64_advancePC _ _).trans (writeReg64_readReg64_diff s 3#5 2#5 _ (by decide)),
            (readReg64_advancePC _ _).trans (writeReg64_readReg64_diff s 3#5 30#5 _ (by decide))⟩
    rcases hstep1 with hnr1 | ⟨hs1_mem, hs1_pc, hs1_sp, hs1_x1, hs1_x2, hs1_lr⟩
    · rcases hw1 with ⟨hrun1, _, _, _⟩ | ⟨hrun1, _, _, _⟩ <;> exact absurd hrun1 hnr1
    · have hf1 : prog.fetchMem s1.mem (c2Base + 4#64) = Arm64.decode c2Words[1] := by
        rw [hs1_mem]; simpa using fetch_word_at c2Base c2Words s.mem hload ⟨1, by decide⟩
      rcases hw1 with ⟨_, hfetch1, hisret1, _⟩ | ⟨_, hfetch1, _, hw2⟩
      · rw [hs1_pc, hf1, hdec1] at hfetch1; cases hfetch1; simp [isReturn] at hisret1
      · rw [hs1_pc, hf1, hdec1] at hfetch1; cases hfetch1
        let ci1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0#64)
        let s2 := prog.evalInst ci1 s1
        have hstep2 : s2.status ≠ .Running ∨
            (s2.mem = s.mem ∧ s2.pc = c2Base + 8#64 ∧ s2.sp = s.sp ∧
             s2.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) ∧
             s2.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5)) := by
          dsimp only [s2, ci1, Arm64.Program.evalInst, execInstWithSvc, execLdr]
          by_cases h1 : (!checkAddrSPAligned s1 (.Offset (.gpr 1#5) 0#64)) = true
          · left; simp [h1, State.setStatus]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : (!s1.mem.canRead (evalAddrMode s1 (.Offset (.gpr 1#5) 0#64)).1 MemWidth.X64.bytes) = true
            · left; simp [h2, State.setStatus]
            · right
              simp only [h2, Bool.false_eq_true, ↓reduceIte]
              refine ⟨hs1_mem, ?_, hs1_sp, ?_, ?_⟩
              · simp [evalAddrMode, State.advancePC, State.writeReg64, State.writeReg, hs1_pc]; bv_omega
              · exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s1 4#5 2#5 _ (by decide)).trans hs1_x2)
              · exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s1 4#5 30#5 _ (by decide)).trans hs1_lr)
        rcases hstep2 with hnr2 | ⟨hs2_mem, hs2_pc, hs2_sp, hs2_x2, hs2_lr⟩
        · rcases hw2 with ⟨hrun2, _, _, _⟩ | ⟨hrun2, _, _, _⟩ <;> exact absurd hrun2 hnr2
        · have hf2 : prog.fetchMem s2.mem (c2Base + 8#64) = Arm64.decode c2Words[2] := by
            rw [hs2_mem]; simpa using fetch_word_at c2Base c2Words s.mem hload ⟨2, by decide⟩
          rcases hw2 with ⟨_, hfetch2, hisret2, _⟩ | ⟨_, hfetch2, _, hw3⟩
          · rw [hs2_pc, hf2, hdec2] at hfetch2; cases hfetch2; simp [isReturn] at hisret2
          · rw [hs2_pc, hf2, hdec2] at hfetch2; cases hfetch2
            let ci2 : Arm64.Instr := .addSubShift .W64 .SUBS (.gpr 5#5) (.gpr 3#5) (.gpr 4#5) .LSL 0
            let s3 := prog.evalInst ci2 s2
            have hs3_mem : s3.mem = s.mem := by
              dsimp only [s3, ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubShift]
              generalize (evalAddSub .W64 .SUBS (s2.readReg .W64 (.gpr 3#5))
                (shiftVal .W64 (s2.readReg .W64 (.gpr 4#5)) .LSL 0)).2 = ops
              cases ops <;> simpa [State.advancePC, State.setPState, State.writeReg, State.writeReg64] using hs2_mem
            have hs3_pc : s3.pc = c2Base + 12#64 := by
              dsimp only [s3, ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubShift]
              generalize (evalAddSub .W64 .SUBS (s2.readReg .W64 (.gpr 3#5))
                (shiftVal .W64 (s2.readReg .W64 (.gpr 4#5)) .LSL 0)).2 = ops
              cases ops <;> · simp [State.advancePC, State.setPState, State.writeReg, State.writeReg64, hs2_pc]; bv_omega
            have hs3_sp : s3.sp = s.sp := by
              dsimp only [s3, ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubShift]
              generalize (evalAddSub .W64 .SUBS (s2.readReg .W64 (.gpr 3#5))
                (shiftVal .W64 (s2.readReg .W64 (.gpr 4#5)) .LSL 0)).2 = ops
              cases ops <;> simpa [State.advancePC, State.setPState, State.writeReg, State.writeReg64] using hs2_sp
            have hs3_x2 : s3.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by
              dsimp only [s3, ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubShift]
              generalize (evalAddSub .W64 .SUBS (s2.readReg .W64 (.gpr 3#5))
                (shiftVal .W64 (s2.readReg .W64 (.gpr 4#5)) .LSL 0)).2 = ops
              cases ops <;> ·
                simp only [State.advancePC, State.setPState, State.writeReg]
                exact (writeReg64_readReg64_diff s2 5#5 2#5 _ (by decide)).trans hs2_x2
            have hs3_lr : s3.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by
              dsimp only [s3, ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubShift]
              generalize (evalAddSub .W64 .SUBS (s2.readReg .W64 (.gpr 3#5))
                (shiftVal .W64 (s2.readReg .W64 (.gpr 4#5)) .LSL 0)).2 = ops
              cases ops <;> ·
                simp only [State.advancePC, State.setPState, State.writeReg]
                exact (writeReg64_readReg64_diff s2 5#5 30#5 _ (by decide)).trans hs2_lr
            have hf3 : prog.fetchMem s3.mem (c2Base + 12#64) = Arm64.decode c2Words[3] := by
              rw [hs3_mem]; simpa using fetch_word_at c2Base c2Words s.mem hload ⟨3, by decide⟩
            rcases hw3 with ⟨_, hfetch3, hisret3, _⟩ | ⟨_, hfetch3, _, hw4⟩
            · rw [hs3_pc, hf3, hdec3] at hfetch3; cases hfetch3; simp [isReturn] at hisret3
            · rw [hs3_pc, hf3, hdec3] at hfetch3; cases hfetch3
              let ci3 : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 5#5) (.gpr 5#5) .xzr .HI
              let s4 := prog.evalInst ci3 s3
              have hs4_mem : s4.mem = s.mem := by
                simpa [s4, ci3, Arm64.Program.evalInst, execInstWithSvc, execCondSelect,
                  State.advancePC, State.writeReg, State.writeReg64] using hs3_mem
              have hs4_pc : s4.pc = c2Base + 16#64 := by
                dsimp only [s4, ci3, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
                simp [State.advancePC, State.writeReg, State.writeReg64, hs3_pc]; bv_omega
              have hs4_sp : s4.sp = s.sp := hs3_sp
              have hs4_x2 : s4.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by
                dsimp only [s4, ci3, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
                rw [readReg64_advancePC]
                exact (writeReg64_readReg64_diff s3 5#5 2#5 _ (by decide)).trans hs3_x2
              have hs4_lr : s4.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by
                dsimp only [s4, ci3, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
                rw [readReg64_advancePC]
                exact (writeReg64_readReg64_diff s3 5#5 30#5 _ (by decide)).trans hs3_lr
              have hf4 : prog.fetchMem s4.mem (c2Base + 16#64) = Arm64.decode c2Words[4] := by
                rw [hs4_mem]; simpa using fetch_word_at c2Base c2Words s.mem hload ⟨4, by decide⟩
              rcases hw4 with ⟨_, hfetch4, hisret4, _⟩ | ⟨_, hfetch4, _, hw5⟩
              · rw [hs4_pc, hf4, hdec4] at hfetch4; cases hfetch4; simp [isReturn] at hisret4
              · rw [hs4_pc, hf4, hdec4] at hfetch4; cases hfetch4
                let ci4 : Arm64.Instr := .str .X64 (.gpr 5#5) (.Offset (.gpr 2#5) 0#64)
                let s5 := prog.evalInst ci4 s4
                have hstep5 : s5.status ≠ .Running ∨
                    (s5.pc = c2Base + 20#64 ∧ s5.sp = s.sp ∧
                     s5.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) ∧
                     prog.CodeLoaded s5.mem ∧
                     (∀ p, s5.mem.perm p = s.mem.perm p) ∧
                     (∀ p, s.mem.isLazyFree p = false → s5.mem.isLazyFree p = false) ∧
                     (∀ q, s.mem.perm q = some Perm.rx → s5.mem.read8 q = s.mem.read8 q)) := by
                  dsimp only [s5, ci4, Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
                  by_cases h1 : (!checkAddrSPAligned s4 (.Offset (.gpr 2#5) 0#64)) = true
                  · left; simp [h1, State.setStatus]
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    have hea4 : evalAddrMode s4 (.Offset (.gpr 2#5) 0#64) = (s4.readReg64 (.gpr 2#5), none) := by
                      simp [evalAddrMode, BitVec.add_zero]
                    rw [hea4]; dsimp only
                    by_cases h2 : (!s4.mem.canWrite (s4.readReg64 (.gpr 2#5)) 8) = true
                    · left; simp [h2, State.setStatus]
                    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                      have hcw4 : s4.mem.canWrite (s4.readReg64 (.gpr 2#5)) 8 = true := by
                        by_cases ht : s4.mem.canWrite (s4.readReg64 (.gpr 2#5)) 8 = true
                        · exact ht
                        · exfalso; apply h2; simp [ht]
                      right
                      refine ⟨by simp only [State.advancePC, State.setMem, hs4_pc]; bv_omega,
                        by simp only [State.advancePC, State.setMem]; exact hs4_sp,
                        by simp only [State.advancePC, State.setMem]; exact hs4_lr, ?_, ?_, ?_, ?_⟩
                      · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs4_mem]
                        exact codeLoaded_write64_of_canWrite prog s.mem _ _ hload (hs4_mem ▸ hcw4)
                      · intro p
                        simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs4_mem]
                        exact perm_write64 _ _ _ _
                      · intro p hp
                        simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs4_mem]
                        exact isLazyFree_write64_false _ _ _ _ hp
                      · intro q hrx
                        simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs4_mem]
                        exact read8_write64_of_rx s.mem _ _ q (hs4_mem ▸ hcw4) hrx
                rcases hstep5 with hnr5 | ⟨hs5_pc, hs5_sp, hs5_lr, hs5_load, hs5_perm, hs5_lazy, hs5_rx⟩
                · rcases hw5 with ⟨hrun5, _, _, _⟩ | ⟨hrun5, _, _, _⟩ <;> exact absurd hrun5 hnr5
                · have hf5 : prog.fetchMem s5.mem (c2Base + 20#64) = Arm64.decode c2Words[5] := by
                    rw [show c2Base + 20#64 = c2Base + BitVec.ofNat 64 (4 * 5) from by bv_omega]
                    exact fetch_word_at c2Base c2Words s5.mem hs5_load ⟨5, by decide⟩
                  rcases hw5 with ⟨_, hfetch5, hisret5, _⟩ | ⟨_, hfetch5, _, hw6⟩
                  · rw [hs5_pc, hf5, hdec5] at hfetch5; cases hfetch5; simp [isReturn] at hisret5
                  · rw [hs5_pc, hf5, hdec5] at hfetch5; cases hfetch5
                    let ci5 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
                    let s6 := prog.evalInst ci5 s5
                    have hs6_mem : s6.mem = s5.mem := rfl
                    have hs6_pc : s6.pc = c2Base + 24#64 := by
                      dsimp only [s6, ci5, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
                      simp [State.advancePC, State.writeReg, State.writeReg64, hs5_pc]; bv_omega
                    have hs6_sp : s6.sp = s.sp := hs5_sp
                    have hs6_lr : s6.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by
                      dsimp only [s6, ci5, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
                      rw [readReg64_advancePC]
                      exact (writeReg64_readReg64_diff s5 0#5 30#5 _ (by decide)).trans hs5_lr
                    have hf6 : prog.fetchMem s6.mem (c2Base + 24#64) = Arm64.decode c2Words[6] := by
                      rw [hs6_mem]; simpa using fetch_word_at c2Base c2Words s5.mem hs5_load ⟨6, by decide⟩
                    rcases hw6 with ⟨_, hfetch6, _, _⟩ | ⟨_, hfetch6, hinner6, _⟩
                    · rw [hs6_pc, hf6, hdec6] at hfetch6; cases hfetch6
                      refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
                      · intro p; change (prog.evalInst (.ret (.gpr 30#5)) s6).mem.perm p = s.mem.perm p
                        rw [show (prog.evalInst (.ret (.gpr 30#5)) s6).mem = s6.mem from rfl, hs6_mem]
                        exact hs5_perm p
                      · intro p hp; change (prog.evalInst (.ret (.gpr 30#5)) s6).mem.isLazyFree p = false
                        rw [show (prog.evalInst (.ret (.gpr 30#5)) s6).mem = s6.mem from rfl, hs6_mem]
                        exact hs5_lazy p hp
                      · intro q hrx; change (prog.evalInst (.ret (.gpr 30#5)) s6).mem.read8 q = s.mem.read8 q
                        rw [show (prog.evalInst (.ret (.gpr 30#5)) s6).mem = s6.mem from rfl, hs6_mem]
                        exact hs5_rx q hrx
                      · exact hs6_lr
                      · exact hs6_sp
                      · intro ev hev
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
                        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                      · intro ev hev
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
                        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · rfl
                        · exact hs1_sp
                        · exact hs2_sp
                        · exact hs3_sp
                        · exact hs4_sp
                        · exact hs5_sp
                        · exact hs6_sp
                      · simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
                          dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
                          BitVec.add_zero, List.flatMap_cons, List.flatMap_nil,
                          List.cons_append, List.nil_append, List.append_nil,
                          List.filter_cons, List.filter_nil, beq_self_eq_true,
                          show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                        rw [show s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) from hs1_x1]
                        rfl
                      · simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
                          dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
                          BitVec.add_zero, List.flatMap_cons, List.flatMap_nil,
                          List.cons_append, List.nil_append, List.append_nil,
                          List.filter_cons, List.filter_nil, beq_self_eq_true,
                          show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                        rw [show s4.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) from hs4_x2]
                        rfl
                    · rw [hs6_pc, hf6, hdec6] at hfetch6; cases hfetch6
                      exact absurd ⟨rfl, rfl⟩ hinner6

set_option maxHeartbeats 800000 in
private theorem callee1_trace_info (p : Preset) {c1Base c3Base : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hc1Load : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s.mem)
    (hc3Load : (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded s.mem)
    (hReach3 : c1CallReach (c1Base + 12#64) c3Base)
    (hpc : s.pc = c1Base)
    (hx1_no_lr : ∀ j < 8, ∀ k < 8, s.readReg64 (argReg 1) + BitVec.ofNat 64 j ≠ s.sp - 8#64 + BitVec.ofNat 64 k)
    (hw : DWalk (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList) mkEvent 0 s f evs) :
    (∀ q, f.mem.perm q = s.mem.perm q) ∧
    (∀ q, s.mem.isLazyFree q = false → f.mem.isLazyFree q = false) ∧
    (∀ q, s.mem.perm q = some Perm.rx → f.mem.read8 q = s.mem.read8 q) ∧
    f.pc = s.readReg64 (argReg 30) ∧
    f.sp = s.sp ∧
    (∀ q, (∀ j < 8, q ≠ s.readReg64 (argReg 1) + BitVec.ofNat 64 j) →
          (∀ j < 8, q ≠ s.sp - 16#64 + BitVec.ofNat 64 j) →
          (∀ j < 8, q ≠ s.sp - 8#64 + BitVec.ofNat 64 j) →
          f.mem.read8 q = s.mem.read8 q) ∧
    evs.length = 11 ∧
    evs.map Event.target =
      [none, none, none, some c3Base, none, none, none, none, none, none, none] ∧
    (∀ ev ∈ evs, ev.low = s.sp ∨ ev.low = s.sp - 16#64) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := s.readReg64 (argReg 0) + 48#64, bytes := 8 },
       { write := false, address := s.sp - 16#64, bytes := 8 },
       { write := false, address := s.sp - 8#64, bytes := 8 }] ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s.sp - 16#64, bytes := 8 },
       { write := true, address := s.sp - 8#64, bytes := 8 },
       { write := true, address := s.readReg64 (argReg 1), bytes := 8 }] := by
  let prog1 := Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList
  let prog3 := Arm64.Program.ofWords c3Base (c3Words p).toList
  let c1Arr := c1LinkedArr c1Base c3Base
  have hc1Arr_sz : c1Arr.size = 6 := rfl
  let ci0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64))
  let ci1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
  let ci2 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 48#12 false
  let ci3 : Arm64.Instr := .bl (((c1CallImm (c1Base + 12#64) c3Base).signExtend 64) <<< 2)
  let ci4 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64)
  let ci5 : Arm64.Instr := .ret (.gpr 30#5)
  have hdec0 : Arm64.decode (c1Arr[0]'(by rw [hc1Arr_sz]; omega)) = some ci0 := by
    change Arm64.decode Lantern.Models.ARM64.lantern_get_current_epoch.words0[0] = some ci0; decide
  have hdec1 : Arm64.decode (c1Arr[1]'(by rw [hc1Arr_sz]; omega)) = some ci1 := by
    change Arm64.decode Lantern.Models.ARM64.lantern_get_current_epoch.words0[1] = some ci1; decide
  have hdec2 : Arm64.decode (c1Arr[2]'(by rw [hc1Arr_sz]; omega)) = some ci2 := by
    change Arm64.decode Lantern.Models.ARM64.lantern_get_current_epoch.words0[2] = some ci2; decide
  have hdec3 : Arm64.decode (c1Arr[3]'(by rw [hc1Arr_sz]; omega)) = some ci3 := by
    change Arm64.decode (blWord (c1CallImm (c1Base + 12#64) c3Base)) = some ci3
    exact decode_blWord _
  have hdec4 : Arm64.decode (c1Arr[4]'(by rw [hc1Arr_sz]; omega)) = some ci4 := by
    change Arm64.decode Lantern.Models.ARM64.lantern_get_current_epoch.words0[4] = some ci4; decide
  have hdec5 : Arm64.decode (c1Arr[5]'(by rw [hc1Arr_sz]; omega)) = some ci5 := by
    change Arm64.decode Lantern.Models.ARM64.lantern_get_current_epoch.words0[5] = some ci5; decide
  have hf0 : prog1.fetchMem s.mem c1Base = Arm64.decode (c1Arr[0]'(by rw [hc1Arr_sz]; omega)) := by
    simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s.mem hc1Load ⟨0, by rw [hc1Arr_sz]; omega⟩
  rcases hw with ⟨_, hfetch0, hisret0, _⟩ | ⟨_, hfetch0, _, hw1⟩
  · rw [hpc, hf0, hdec0] at hfetch0; cases hfetch0; simp [isReturn, ci0] at hisret0
  · rw [hpc, hf0, hdec0] at hfetch0; cases hfetch0
    let s1 := prog1.evalInst ci0 s
    have hstep1 : s1.status ≠ .Running ∨
        (s1.pc = c1Base + 4#64 ∧ s1.sp = s.sp - 16#64 ∧
         s1.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) ∧
         s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) ∧
         prog1.CodeLoaded s1.mem ∧ prog3.CodeLoaded s1.mem ∧
         (∀ q, s1.mem.perm q = s.mem.perm q) ∧
         (∀ q, s.mem.isLazyFree q = false → s1.mem.isLazyFree q = false) ∧
         (∀ q, s.mem.perm q = some Perm.rx → s1.mem.read8 q = s.mem.read8 q) ∧
         s1.mem.read64 (s.sp - 8#64) = s.readReg64 (argReg 30) ∧
         (∀ q, (∀ j < 8, q ≠ s.sp - 16#64 + BitVec.ofNat 64 j) →
               (∀ j < 8, q ≠ s.sp - 8#64 + BitVec.ofNat 64 j) →
               s1.mem.read8 q = s.mem.read8 q)) := by
      dsimp only [s1, ci0, Arm64.Program.evalInst, execInstWithSvc, execStp]
      by_cases h1 : (!checkAddrSPAligned s (.PreIndex .sp (-16#64))) = true
      · left; simp only [h1, ↓reduceIte, State.setStatus]; intro h; cases h
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have hea : evalAddrMode s (.PreIndex .sp (-16#64)) = (s.sp - 16#64, some (.sp, s.sp - 16#64)) := by
          simp [evalAddrMode, State.readReg64]; bv_omega
        rw [hea]; dsimp only
        by_cases h2 : (!(s.mem.canWrite (s.sp - 16#64) 8 && s.mem.canWrite (s.sp - 16#64 + 8#64) 8)) = true
        · left; simp [h2, State.setStatus]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          have hcwA : s.mem.canWrite (s.sp - 16#64) 8 = true := by
            by_cases ht : s.mem.canWrite (s.sp - 16#64) 8 = true; exact ht; exfalso; apply h2; simp [ht]
          have hcwB : s.mem.canWrite (s.sp - 16#64 + 8#64) 8 = true := by
            by_cases ht : s.mem.canWrite (s.sp - 16#64 + 8#64) 8 = true; exact ht; exfalso; apply h2; simp [ht]
          have hm1_cwB : (s.mem.write64 (s.sp - 16#64) (s.readReg64 (.gpr 29#5))).canWrite (s.sp - 16#64 + 8#64) 8 = true := by
            rw [canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]; exact hcwB
          right
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [State.advancePC, State.writeReg64, State.setMem, hpc]
          · simp [State.advancePC, State.writeReg64, State.setMem]
          · simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64, RegFile.read]
          · simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64, RegFile.read]
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog1 _ _ _ (codeLoaded_write64_of_canWrite prog1 s.mem _ _ hc1Load hcwA) hm1_cwB
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog3 _ _ _ (codeLoaded_write64_of_canWrite prog3 s.mem _ _ hc3Load hcwA) hm1_cwB
          · intro q
            simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact (perm_write64 _ _ q _).trans (perm_write64 _ _ q _)
          · intro q hq
            simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)
          · intro q hrx
            simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            rw [read8_write64_of_rx _ _ _ q hm1_cwB ((perm_write64 _ _ q _).trans hrx)]
            exact read8_write64_of_rx s.mem _ _ q hcwA hrx
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            rw [bv_sub16_add_8]; exact read64_write64 _ _ _
          · intro q hqA hqB
            simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            rw [bv_sub16_add_8]
            rw [read8_write64_outside _ _ _ _ hqB, read8_write64_outside _ _ _ _ hqA]
    rcases hstep1 with hnr1 | ⟨hs1_pc, hs1_sp, hs1_x0, hs1_x1, hs1_l1, hs1_l3, hs1_perm, hs1_lazy, hs1_rx, hs1_read30, hs1_mem_eq⟩
    · rcases hw1 with ⟨hrun1, _, _, _⟩ | ⟨hrun1, _, _, _⟩ <;> exact absurd hrun1 hnr1
    · have hf1 : prog1.fetchMem s1.mem (c1Base + 4#64) = Arm64.decode c1Arr[1] := by
        simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s1.mem hs1_l1 ⟨1, by rw [hc1Arr_sz]; omega⟩
      rcases hw1 with ⟨_, hfetch1, hisret1, _⟩ | ⟨_, hfetch1, _, hw2⟩
      · rw [hs1_pc, hf1, hdec1] at hfetch1; cases hfetch1; simp [isReturn, ci1] at hisret1
      · rw [hs1_pc, hf1, hdec1] at hfetch1; cases hfetch1
        let s2 := prog1.evalInst ci1 s1
        have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
          dsimp only [s2, ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
        have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
        have hs2_pc : s2.pc = c1Base + 8#64 := by rw [hs2_eq]; simp [State.advancePC, State.writeReg64, hs1_pc]; bv_omega
        have hs2_sp : s2.sp = s.sp - 16#64 := by rw [hs2_eq]; exact hs1_sp
        have hs2_x0 : s2.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) := by
          rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]; exact hs1_x0
        have hs2_x1 : s2.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
          rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide)]; exact hs1_x1
        have hf2 : prog1.fetchMem s2.mem (c1Base + 8#64) = Arm64.decode (c1Arr[2]'(by rw [hc1Arr_sz]; omega)) := by
          rw [hs2_mem]; simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s1.mem hs1_l1 ⟨2, by rw [hc1Arr_sz]; omega⟩
        rcases hw2 with ⟨_, hfetch2, hisret2, _⟩ | ⟨_, hfetch2, _, hw3⟩
        · rw [hs2_pc, hf2, hdec2] at hfetch2; cases hfetch2; simp [isReturn, ci2] at hisret2
        · rw [hs2_pc, hf2, hdec2] at hfetch2; cases hfetch2
          let s3 := prog1.evalInst ci2 s2
          have hs3_eq : s3 = (s2.writeReg64 (.gpr 0#5) (s2.readReg64 (.gpr 0#5) + 48#64)).advancePC := by
            dsimp only [s3, ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
            simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
          have hs3_mem : s3.mem = s1.mem := by rw [hs3_eq]; exact hs2_mem
          have hs3_pc : s3.pc = c1Base + 12#64 := by rw [hs3_eq]; simp [State.advancePC, State.writeReg64, hs2_pc]; bv_omega
          have hs3_sp : s3.sp = s.sp - 16#64 := by rw [hs3_eq]; exact hs2_sp
          have hs3_x0 : s3.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) + 48#64 := by
            rw [hs3_eq, readReg64_advancePC, writeReg64_readReg64_same _ 0#5 (by decide), hs2_x0]
          have hs3_x1 : s3.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
            rw [hs3_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 0#5 1#5 _ (by decide)]; exact hs2_x1
          have hf3 : prog1.fetchMem s3.mem (c1Base + 12#64) = Arm64.decode (c1Arr[3]'(by rw [hc1Arr_sz]; omega)) := by
            rw [hs3_mem]; simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s1.mem hs1_l1 ⟨3, by rw [hc1Arr_sz]; omega⟩
          rcases hw3 with ⟨_, hfetch3, hisret3, _⟩ | ⟨_, hfetch3, _, hw4⟩
          · rw [hs3_pc, hf3, hdec3] at hfetch3; cases hfetch3; simp [isReturn, ci3] at hisret3
          · rw [hs3_pc, hf3, hdec3] at hfetch3; cases hfetch3
            let s4 := prog1.evalInst ci3 s3
            have hs4_eq : s4 = (s3.writeReg64 (.gpr 30#5) (s3.pc + 4#64)).setPC
                (s3.pc + (((c1CallImm (c1Base + 12#64) c3Base).signExtend 64) <<< 2)) := rfl
            have hs4_mem : s4.mem = s1.mem := by rw [hs4_eq]; exact hs3_mem
            have hs4_pc : s4.pc = c3Base := by
              rw [hs4_eq]; simp only [State.setPC, hs3_pc]; exact callReach_add hReach3
            have hs4_sp : s4.sp = s.sp - 16#64 := by rw [hs4_eq]; exact hs3_sp
            have hs4_x0 : s4.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) + 48#64 := by
              rw [hs4_eq]; exact (writeReg64_readReg64_diff s3 30#5 0#5 _ (by decide)).trans hs3_x0
            have hs4_x1 : s4.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
              rw [hs4_eq]; exact (writeReg64_readReg64_diff s3 30#5 1#5 _ (by decide)).trans hs3_x1
            have hs4_lr : s4.readReg64 (.gpr 30#5) = c1Base + 16#64 := by
              rw [hs4_eq, readReg64_setPC, writeReg64_readReg64_same _ 30#5 (by decide), hs3_pc]; bv_omega
            dsimp only [depthAfter] at hw4
            have hc3_sz : (c3Words p).size = 5 := by cases p <;> rfl
            have hf_c3_0 : prog1.fetchMem s4.mem c3Base = Arm64.decode (c3Words p)[0]! := by
              rw [hs4_mem, fetchMem_ofWords_eq c1Base c3Base _ (c3Words p).toList]
              have h := fetch_word_at c3Base (c3Words p) s1.mem hs1_l3 ⟨0, by rw [hc3_sz]; omega⟩
              simpa [getElem!_pos (c3Words p) 0 (by rw [hc3_sz]; omega)] using h
            have hdec_c3_0 : Arm64.decode (c3Words p)[0]! = some Lantern.ARM64.lantern_compute_epoch_at_slot.inst0 :=
              Lantern.ARM64.lantern_compute_epoch_at_slot.decode_presetWord p 0 (by decide)
            cases hw4 with
            | step _ hfetch4 _ hw5 =>
              rw [hs4_pc, hf_c3_0, hdec_c3_0] at hfetch4; cases hfetch4
              let c3i0 := Lantern.ARM64.lantern_compute_epoch_at_slot.inst0
              let s5 := prog1.evalInst c3i0 s4
              have hstep5 : s5.status ≠ .Running ∨
                  (s5.mem = s1.mem ∧ s5.pc = c3Base + 4#64 ∧ s5.sp = s.sp - 16#64 ∧
                   s5.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) ∧
                   s5.readReg64 (.gpr 30#5) = c1Base + 16#64) := by
                dsimp only [s5, c3i0, Lantern.ARM64.lantern_compute_epoch_at_slot.inst0,
                  Arm64.Program.evalInst, execInstWithSvc, execLdr]
                by_cases h1 : (!checkAddrSPAligned s4 (.Offset (.gpr 0#5) 0#64)) = true
                · left; simp [h1, State.setStatus]
                · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                  by_cases h2 : (!s4.mem.canRead (evalAddrMode s4 (.Offset (.gpr 0#5) 0#64)).1 MemWidth.X64.bytes) = true
                  · left; simp [h2, State.setStatus]
                  · right
                    simp only [h2, Bool.false_eq_true, ↓reduceIte]
                    refine ⟨hs4_mem, by simp [evalAddrMode, State.advancePC, State.writeReg64, State.writeReg, hs4_pc],
                      hs4_sp,
                      (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s4 2#5 1#5 _ (by decide)).trans hs4_x1),
                      (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s4 2#5 30#5 _ (by decide)).trans hs4_lr)⟩
              rcases hstep5 with hnr5 | ⟨hs5_mem, hs5_pc, hs5_sp, hs5_x1, hs5_lr⟩
              · cases hw5 with | step hrun5 _ _ _ => exact absurd hrun5 hnr5
              · have hf_c3_1 : prog1.fetchMem s5.mem (c3Base + 4#64) = Arm64.decode (c3Words p)[1]! := by
                  rw [hs5_mem, fetchMem_ofWords_eq c1Base c3Base _ (c3Words p).toList]
                  have h := fetch_word_at c3Base (c3Words p) s1.mem hs1_l3 ⟨1, by rw [hc3_sz]; omega⟩
                  simpa [getElem!_pos (c3Words p) 1 (by rw [hc3_sz]; omega)] using h
                have hdec_c3_1 : Arm64.decode (c3Words p)[1]! = some (Lantern.ARM64.lantern_compute_epoch_at_slot.inst1 p) :=
                  Lantern.ARM64.lantern_compute_epoch_at_slot.decode_presetWord p 1 (by decide)
                cases hw5 with
                | step _ hfetch5 _ hw6 =>
                  rw [hs5_pc, hf_c3_1, hdec_c3_1] at hfetch5; cases hfetch5
                  let c3i1 := Lantern.ARM64.lantern_compute_epoch_at_slot.inst1 p
                  let s6 := prog1.evalInst c3i1 s5
                  have hs6_mem : s6.mem = s1.mem := by
                    dsimp only [s6, c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                      Arm64.Program.evalInst, execInstWithSvc, execBitfield]
                    cases p <;> simpa [State.advancePC, State.writeReg64, State.writeReg] using hs5_mem
                  have hs6_pc : s6.pc = c3Base + 8#64 := by
                    dsimp only [s6, c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                      Arm64.Program.evalInst, execInstWithSvc, execBitfield]
                    cases p <;> · simp [State.advancePC, State.writeReg64, State.writeReg, hs5_pc]; bv_omega
                  have hs6_sp : s6.sp = s.sp - 16#64 := by
                    dsimp only [s6, c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                      Arm64.Program.evalInst, execInstWithSvc, execBitfield]
                    cases p <;> simpa [State.advancePC, State.writeReg64, State.writeReg] using hs5_sp
                  have hs6_x1 : s6.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
                    dsimp only [s6, c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                      Arm64.Program.evalInst, execInstWithSvc, execBitfield]
                    cases p <;> · rw [readReg64_advancePC]; exact (writeReg64_readReg64_diff s5 2#5 1#5 _ (by decide)).trans hs5_x1
                  have hs6_lr : s6.readReg64 (.gpr 30#5) = c1Base + 16#64 := by
                    dsimp only [s6, c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                      Arm64.Program.evalInst, execInstWithSvc, execBitfield]
                    cases p <;> · rw [readReg64_advancePC]; exact (writeReg64_readReg64_diff s5 2#5 30#5 _ (by decide)).trans hs5_lr
                  have hs6_da : dataAccesses c3i1 s5 = [] := by cases p <;> rfl
                  have hs6_tgt : (mkEvent c3i1 s5).target = none := by cases p <;> rfl
                  have hf_c3_2 : prog1.fetchMem s6.mem (c3Base + 8#64) = Arm64.decode (c3Words p)[2]! := by
                    rw [hs6_mem, fetchMem_ofWords_eq c1Base c3Base _ (c3Words p).toList]
                    have h := fetch_word_at c3Base (c3Words p) s1.mem hs1_l3 ⟨2, by rw [hc3_sz]; omega⟩
                    simpa [getElem!_pos (c3Words p) 2 (by rw [hc3_sz]; omega)] using h
                  have hdec_c3_2 : Arm64.decode (c3Words p)[2]! = some Lantern.ARM64.lantern_compute_epoch_at_slot.inst2 :=
                    Lantern.ARM64.lantern_compute_epoch_at_slot.decode_presetWord p 2 (by decide)
                  cases hw6 with
                  | step _ hfetch6 _ hw7 =>
                    rw [hs6_pc, hf_c3_2, hdec_c3_2] at hfetch6; cases hfetch6
                    let c3i2 := Lantern.ARM64.lantern_compute_epoch_at_slot.inst2
                    let s7 := prog1.evalInst c3i2 s6
                    have hstep7 : s7.status ≠ .Running ∨
                        (s7.pc = c3Base + 12#64 ∧ s7.sp = s.sp - 16#64 ∧
                         s7.readReg64 (.gpr 30#5) = c1Base + 16#64 ∧
                         prog1.CodeLoaded s7.mem ∧ prog3.CodeLoaded s7.mem ∧
                         (∀ q, s7.mem.perm q = s.mem.perm q) ∧
                         (∀ q, s.mem.isLazyFree q = false → s7.mem.isLazyFree q = false) ∧
                         (∀ q, s.mem.perm q = some Perm.rx → s7.mem.read8 q = s.mem.read8 q) ∧
                         s7.mem.read64 (s.sp - 8#64) = s.readReg64 (argReg 30) ∧
                         (∀ q, (∀ j < 8, q ≠ s.readReg64 (argReg 1) + BitVec.ofNat 64 j) →
                               (∀ j < 8, q ≠ s.sp - 16#64 + BitVec.ofNat 64 j) →
                               (∀ j < 8, q ≠ s.sp - 8#64 + BitVec.ofNat 64 j) →
                               s7.mem.read8 q = s.mem.read8 q)) := by
                      dsimp only [s7, c3i2, Lantern.ARM64.lantern_compute_epoch_at_slot.inst2,
                        Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
                      by_cases h1 : (!checkAddrSPAligned s6 (.Offset (.gpr 1#5) 0#64)) = true
                      · left; simp [h1, State.setStatus]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        have hea6 : evalAddrMode s6 (.Offset (.gpr 1#5) 0#64) = (s6.readReg64 (.gpr 1#5), none) := by
                          simp [evalAddrMode, BitVec.add_zero]
                        rw [hea6]; dsimp only
                        by_cases h2 : (!s6.mem.canWrite (s6.readReg64 (.gpr 1#5)) 8) = true
                        · left; simp [h2, State.setStatus]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                          have hcw6 : s6.mem.canWrite (s6.readReg64 (.gpr 1#5)) 8 = true := by
                            by_cases ht : s6.mem.canWrite (s6.readReg64 (.gpr 1#5)) 8 = true
                            · exact ht
                            · exfalso; apply h2; simp [ht]
                          right
                          refine ⟨?_, hs6_sp, hs6_lr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · simp [State.advancePC, State.setMem, hs6_pc]; bv_omega
                          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact codeLoaded_write64_of_canWrite prog1 _ _ _ hs1_l1 (hs6_mem ▸ hcw6)
                          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact codeLoaded_write64_of_canWrite prog3 _ _ _ hs1_l3 (hs6_mem ▸ hcw6)
                          · intro q
                            simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact (perm_write64 _ _ q _).trans (hs1_perm q)
                          · intro q hq
                            simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact isLazyFree_write64_false _ _ _ _ (hs1_lazy q hq)
                          · intro q hrx
                            simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            rw [read8_write64_of_rx s1.mem _ _ q (hs6_mem ▸ hcw6) ((hs1_perm q).trans hrx)]
                            exact hs1_rx q hrx
                          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            rw [show s6.readReg64 (.gpr 1#5) = s.readReg64 (argReg 1) from hs6_x1]
                            have hsame : ∀ k < 8, (s1.mem.write64 (s.readReg64 (argReg 1)) (s6.readReg64 (.gpr 2#5))).read8
                                (s.sp - 8#64 + BitVec.ofNat 64 k) = s1.mem.read8 (s.sp - 8#64 + BitVec.ofNat 64 k) := fun k hk =>
                              read8_write64_outside _ _ _ _ fun j hj heq => hx1_no_lr j hj k hk heq.symm
                            rw [← hs1_read30]
                            unfold Arm64.Memory.read64; dsimp only
                            rw [show s.sp - 8#64 + 0#64 = s.sp - 8#64 + BitVec.ofNat 64 0 from rfl,
                              hsame 0 (by omega), hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
                              hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
                          · intro q hq1 hqA hqB
                            simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            rw [show s6.readReg64 (.gpr 1#5) = s.readReg64 (argReg 1) from hs6_x1]
                            rw [read8_write64_outside _ _ _ _ hq1]
                            exact hs1_mem_eq q hqA hqB
                    rcases hstep7 with hnr7 | ⟨hs7_pc, hs7_sp, hs7_lr, hs7_l1, hs7_l3, hs7_perm, hs7_lazy, hs7_rx, hs7_read30, hs7_mem_eq⟩
                    · cases hw7 with | step hrun7 _ _ _ => exact absurd hrun7 hnr7
                    · have hf_c3_3 : prog1.fetchMem s7.mem (c3Base + 12#64) = Arm64.decode (c3Words p)[3]! := by
                        rw [fetchMem_ofWords_eq c1Base c3Base _ (c3Words p).toList]
                        have h := fetch_word_at c3Base (c3Words p) s7.mem hs7_l3 ⟨3, by rw [hc3_sz]; omega⟩
                        simpa [getElem!_pos (c3Words p) 3 (by rw [hc3_sz]; omega)] using h
                      have hdec_c3_3 : Arm64.decode (c3Words p)[3]! = some Lantern.ARM64.lantern_compute_epoch_at_slot.inst3 :=
                        Lantern.ARM64.lantern_compute_epoch_at_slot.decode_presetWord p 3 (by decide)
                      cases hw7 with
                      | step _ hfetch7 _ hw8 =>
                        rw [hs7_pc, hf_c3_3, hdec_c3_3] at hfetch7; cases hfetch7
                        let c3i3 := Lantern.ARM64.lantern_compute_epoch_at_slot.inst3
                        let s8 := prog1.evalInst c3i3 s7
                        have hs8_mem : s8.mem = s7.mem := rfl
                        have hs8_pc : s8.pc = c3Base + 16#64 := by
                          dsimp only [s8, c3i3, Lantern.ARM64.lantern_compute_epoch_at_slot.inst3,
                            Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
                          simp only [State.advancePC, State.writeReg, State.writeReg64]
                          rw [hs7_pc]; exact (BitVec.add_assoc _ _ _).symm ▸ by simp only [show (12#64 + 4#64 : BitVec 64) = 16#64 from rfl]
                        have hs8_sp : s8.sp = s.sp - 16#64 := hs7_sp
                        have hs8_lr : s8.readReg64 (.gpr 30#5) = c1Base + 16#64 := by
                          dsimp only [s8, c3i3, Lantern.ARM64.lantern_compute_epoch_at_slot.inst3,
                            Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
                          rw [readReg64_advancePC]
                          exact (writeReg64_readReg64_diff s7 0#5 30#5 _ (by decide)).trans hs7_lr
                        have hf_c3_4 : prog1.fetchMem s8.mem (c3Base + 16#64) = Arm64.decode (c3Words p)[4]! := by
                          rw [hs8_mem, fetchMem_ofWords_eq c1Base c3Base _ (c3Words p).toList]
                          have h := fetch_word_at c3Base (c3Words p) s7.mem hs7_l3 ⟨4, by rw [hc3_sz]; omega⟩
                          simpa [getElem!_pos (c3Words p) 4 (by rw [hc3_sz]; omega)] using h
                        have hdec_c3_4 : Arm64.decode (c3Words p)[4]! = some Lantern.ARM64.lantern_compute_epoch_at_slot.inst4 :=
                          Lantern.ARM64.lantern_compute_epoch_at_slot.decode_presetWord p 4 (by decide)
                        cases hw8 with
                        | step _ hfetch8 _ hw9 =>
                          rw [hs8_pc, hf_c3_4, hdec_c3_4] at hfetch8; cases hfetch8
                          let c3i4 := Lantern.ARM64.lantern_compute_epoch_at_slot.inst4
                          let s9 := prog1.evalInst c3i4 s8
                          have hs9_mem : s9.mem = s7.mem := rfl
                          have hs9_pc : s9.pc = c1Base + 16#64 := by
                            dsimp only [s9, c3i4, Lantern.ARM64.lantern_compute_epoch_at_slot.inst4,
                              Arm64.Program.evalInst, execInstWithSvc]
                            simpa [State.setPC] using hs8_lr
                          have hs9_sp : s9.sp = s.sp - 16#64 := hs8_sp
                          dsimp only [depthAfter] at hw9
                          have hf4 : prog1.fetchMem s9.mem (c1Base + 16#64) = Arm64.decode c1Arr[4] := by
                            rw [hs9_mem]; simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s7.mem hs7_l1 ⟨4, by rw [hc1Arr_sz]; omega⟩
                          rcases hw9 with ⟨_, hfetch9, hisret9, _⟩ | ⟨_, hfetch9, _, hw10⟩
                          · rw [hs9_pc, hf4, hdec4] at hfetch9; cases hfetch9; simp [isReturn, ci4] at hisret9
                          · rw [hs9_pc, hf4, hdec4] at hfetch9; cases hfetch9
                            let s10 := prog1.evalInst ci4 s9
                            have hstep10 : s10.status ≠ .Running ∨
                                (s10.mem = s7.mem ∧ s10.pc = c1Base + 20#64 ∧ s10.sp = s.sp ∧
                                 s10.readReg64 (argReg 30) = s.readReg64 (argReg 30)) := by
                              dsimp only [s10, ci4, Arm64.Program.evalInst, execInstWithSvc, execLdp]
                              by_cases h1 : (!checkAddrSPAligned s9 (.PostIndex .sp 16#64)) = true
                              · left; simp [h1, State.setStatus]
                              · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                                have hea : evalAddrMode s9 (.PostIndex .sp 16#64) = (s.sp - 16#64, some (.sp, s.sp)) := by
                                  simp [evalAddrMode, State.readReg64, hs9_sp, bv_sub16_add_16]
                                rw [hea]; dsimp only
                                by_cases h2 : (!(s9.mem.canRead (s.sp - 16#64) 8 && s9.mem.canRead (s.sp - 16#64 + 8#64) 8)) = true
                                · left; simp [h2, State.setStatus]
                                · right
                                  simp only [h2, Bool.false_eq_true, ↓reduceIte]
                                  refine ⟨hs9_mem, ?_, ?_, ?_⟩
                                  · change s9.pc + 4#64 = c1Base + 20#64
                                    rw [hs9_pc, BitVec.add_assoc]; rfl
                                  · simp [State.advancePC, State.writeReg64, State.writeReg]
                                  · rw [ldp_read_reg30', hs9_mem, bv_sub16_add_8,
                                      show ∀ (m : Arm64.Memory) a, m.readSized .X64 false a = m.read64 a from fun _ _ => rfl]
                                    exact hs7_read30
                            rcases hstep10 with hnr10 | ⟨hs10_mem, hs10_pc, hs10_sp, hs10_lr⟩
                            · rcases hw10 with ⟨hrun10, _, _, _⟩ | ⟨hrun10, _, _, _⟩ <;> exact absurd hrun10 hnr10
                            · have hf5 : prog1.fetchMem s10.mem (c1Base + 20#64) = Arm64.decode c1Arr[5] := by
                                rw [hs10_mem]; simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s7.mem hs7_l1 ⟨5, by rw [hc1Arr_sz]; omega⟩
                              rcases hw10 with ⟨_, hfetch10, _, _⟩ | ⟨_, hfetch10, hinner10, _⟩
                              · rw [hs10_pc, hf5, hdec5] at hfetch10; cases hfetch10
                                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
                                · intro q; rw [show (prog1.evalInst ci5 s10).mem = s10.mem from rfl, hs10_mem]; exact hs7_perm q
                                · intro q hq; rw [show (prog1.evalInst ci5 s10).mem = s10.mem from rfl, hs10_mem]; exact hs7_lazy q hq
                                · intro q hrx; rw [show (prog1.evalInst ci5 s10).mem = s10.mem from rfl, hs10_mem]; exact hs7_rx q hrx
                                · change (s10.setPC (s10.readReg64 (argReg 30))).pc = s.readReg64 (argReg 30); exact hs10_lr
                                · change (s10.setPC (s10.readReg64 (argReg 30))).sp = s.sp; exact hs10_sp
                                · intro q h1 h2 h3; rw [show (prog1.evalInst ci5 s10).mem = s10.mem from rfl, hs10_mem]; exact hs7_mem_eq q h1 h2 h3
                                · simp only [List.map_cons, List.map_nil, mkEvent,
                                    Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
                                    ci0, ci1, ci2, ci3, ci4, ci5,
                                    Lantern.ARM64.lantern_compute_epoch_at_slot.inst0,
                                    Lantern.ARM64.lantern_compute_epoch_at_slot.inst2,
                                    Lantern.ARM64.lantern_compute_epoch_at_slot.inst3,
                                    Lantern.ARM64.lantern_compute_epoch_at_slot.inst4]
                                  by_cases hp : p = .mainnet <;>
                                    · simp only [hp, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1, ↓reduceIte]
                                      change [none, none, none,
                                        some (s3.pc + (((callImm (c1Base + 12#64) c3Base).signExtend 64) <<< 2)),
                                        none, none, none, none, none, none, none] = _
                                      rw [hs3_pc, callReach_add hReach3]
                                · intro ev hev
                                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
                                  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                  · left; rfl
                                  · right; exact hs1_sp
                                  · right; exact hs2_sp
                                  · right; exact hs3_sp
                                  · right; exact hs4_sp
                                  · right; exact hs5_sp
                                  · right; exact hs6_sp
                                  · right; exact hs7_sp
                                  · right; exact hs8_sp
                                  · right; exact hs9_sp
                                  · left; exact hs10_sp
                                · simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
                                    ci0, ci1, ci2, ci3, ci4, ci5,
                                    Lantern.ARM64.lantern_compute_epoch_at_slot.inst0,
                                    Lantern.ARM64.lantern_compute_epoch_at_slot.inst2,
                                    Lantern.ARM64.lantern_compute_epoch_at_slot.inst3,
                                    Lantern.ARM64.lantern_compute_epoch_at_slot.inst4,
                                    dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
                                    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
                                    List.filter_cons, beq_self_eq_true,
                                    show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                                  change ([⟨false, s4.readReg64 (.gpr 0#5) + 0#64, 8⟩,
                                    ⟨false, s9.sp, 8⟩,
                                    ⟨false, s9.sp + 8#64, 8⟩] : List DataAccess) = _
                                  rw [BitVec.add_zero, hs4_x0, hs9_sp, bv_sub16_add_8,
                                    show argReg 0 = .gpr 0#5 from rfl]
                                · simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
                                    ci0, ci1, ci2, ci3, ci4, ci5,
                                    Lantern.ARM64.lantern_compute_epoch_at_slot.inst0,
                                    Lantern.ARM64.lantern_compute_epoch_at_slot.inst2,
                                    Lantern.ARM64.lantern_compute_epoch_at_slot.inst3,
                                    Lantern.ARM64.lantern_compute_epoch_at_slot.inst4,
                                    dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
                                    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
                                    List.filter_cons, beq_self_eq_true,
                                    show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                                  change ([⟨true, s.sp + -16#64, 8⟩,
                                    ⟨true, s.sp + -16#64 + 8#64, 8⟩,
                                    ⟨true, s6.readReg64 (.gpr 1#5) + 0#64, 8⟩] : List DataAccess) = _
                                  rw [BitVec.add_zero, hs6_x1,
                                    show s.sp + (-16#64) = s.sp - 16#64 from by bv_omega,
                                    bv_sub16_add_8, show argReg 1 = .gpr 1#5 from rfl]
                              · rw [hs10_pc, hf5, hdec5] at hfetch10; cases hfetch10
                                exact absurd ⟨rfl, rfl⟩ hinner10

set_option maxHeartbeats 800000 in
private theorem callee0_trace_info (p : Preset) {c0Base c1Base c2Base c3Base : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hc0Load : (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded s.mem)
    (hc1Load : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s.mem)
    (hc2Load : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s.mem)
    (hc3Load : (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded s.mem)
    (hReach1 : CallReach (c0Base + 16#64) c1Base)
    (hReach2 : CallReach (c0Base + 40#64) c2Base)
    (hReach3 : c1CallReach (c1Base + 12#64) c3Base)
    (hpc : s.pc = c0Base)
    (hw : DWalk (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)) mkEvent 0 s f evs) :
    (∀ q, f.mem.perm q = s.mem.perm q) ∧
    (∀ q, s.mem.isLazyFree q = false → f.mem.isLazyFree q = false) ∧
    (∀ q, s.mem.perm q = some Perm.rx → f.mem.read8 q = s.mem.read8 q) ∧
    evs.length = 31 ∧
    evs.map Event.target =
      [none, none, none, none, some c1Base,
       none, none, none, some c3Base, none, none, none, none, none, none, none,
       none, none, none, none, none, some c2Base,
       none, none, none, none, none, none, none,
       none, none] ∧
    (∀ ev ∈ evs, ev.low = s.sp ∨ ev.low = s.sp - 48#64 ∨ ev.low = s.sp - 64#64) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := s.readReg64 (argReg 0) + 48#64, bytes := 8 },
       { write := false, address := s.sp - 64#64, bytes := 8 },
       { write := false, address := s.sp - 56#64, bytes := 8 },
       { write := false, address := s.sp - 32#64, bytes := 8 },
       { write := false, address := s.sp - 24#64, bytes := 8 },
       { write := false, address := s.sp - 16#64, bytes := 8 },
       { write := false, address := s.sp - 48#64, bytes := 8 },
       { write := false, address := s.sp - 40#64, bytes := 8 }] ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s.sp - 48#64, bytes := 8 },
       { write := true, address := s.sp - 40#64, bytes := 8 },
       { write := true, address := s.sp - 32#64, bytes := 8 },
       { write := true, address := s.sp - 64#64, bytes := 8 },
       { write := true, address := s.sp - 56#64, bytes := 8 },
       { write := true, address := s.sp - 24#64, bytes := 8 },
       { write := true, address := s.sp - 16#64, bytes := 8 },
       { write := true, address := s.readReg64 (argReg 1), bytes := 8 }] := by
  let prog0 := Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)
  let prog1 := Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList
  let prog2 := Arm64.Program.ofWords c2Base c2Words.toList
  let prog3 := Arm64.Program.ofWords c3Base (c3Words p).toList
  let c0Arr := Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr c0Base c1Base c2Base
  let ci0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
  let ci1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
  let ci2 : Arm64.Instr := .str .X64 (.gpr 1#5) (.Offset .sp 16#64)
  let ci3 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 24#12 false
  let ci4 : Arm64.Instr := .bl (((callImm (c0Base + 16#64) c1Base).signExtend 64) <<< 2)
  let ci5 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 9#5) 1#16 0
  let ci6 : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset .sp 32#64)
  let ci7 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) .sp 24#12 false
  let ci8 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 32#12 false
  let ci9 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset .sp 16#64)
  let ci10 : Arm64.Instr := .bl (((callImm (c0Base + 40#64) c2Base).signExtend 64) <<< 2)
  let ci11 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
  let ci12 : Arm64.Instr := .ret (.gpr 30#5)
  have hdec0 : decode c0Words[0] = some ci0 := by decide
  have hdec1 : decode c0Words[1] = some ci1 := by decide
  have hdec2 : decode c0Words[2] = some ci2 := by decide
  have hdec3 : decode c0Words[3] = some ci3 := by decide
  have hc0Arr_sz : c0Arr.size = 13 := rfl
  have hdec4 : decode (c0Arr[4]'(by rw [hc0Arr_sz]; omega)) = some ci4 :=
    decode_blWord (callImm (c0Base + 16#64) c1Base)
  have hdec5 : decode c0Words[5] = some ci5 := by decide
  have hdec6 : decode c0Words[6] = some ci6 := by decide
  have hdec7 : decode c0Words[7] = some ci7 := by decide
  have hdec8 : decode c0Words[8] = some ci8 := by decide
  have hdec9 : decode c0Words[9] = some ci9 := by decide
  have hdec10 : decode (c0Arr[10]'(by rw [hc0Arr_sz]; omega)) = some ci10 :=
    decode_blWord (callImm (c0Base + 40#64) c2Base)
  have hdec11 : decode c0Words[11] = some ci11 := by decide
  have hdec12 : decode c0Words[12] = some ci12 := by decide
  have hfAt : ∀ (m : Arm64.Memory) (k : Fin 13),
      (Arm64.Program.ofWords c0Base c0Arr.toList).CodeLoaded m →
      prog0.fetchMem m (c0Base + BitVec.ofNat 64 (4 * k.val)) = Arm64.decode (c0Arr[k.val]'(by rw [hc0Arr_sz]; exact k.isLt)) :=
    fun m k hl => by simpa [prog0, c0Arr, c0LinkedWords, Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedWords] using fetch_word_at c0Base c0Arr m hl ⟨k.val, by rw [hc0Arr_sz]; exact k.isLt⟩
  have hc0Loaded' : (Arm64.Program.ofWords c0Base c0Arr.toList).CodeLoaded s.mem := hc0Load
  have hf0 : prog0.fetchMem s.mem c0Base = some ci0 := by
    have hf := hfAt s.mem ⟨0, by decide⟩ hc0Loaded'
    dsimp only [c0Arr, Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr] at hf
    simpa [hdec0] using hf
  rcases hw with ⟨_, hfetch0, hisret0, _⟩ | ⟨_, hfetch0, _, hw1⟩
  · rw [hpc, hf0] at hfetch0; cases hfetch0; simp [isReturn, ci0] at hisret0
  · rw [hpc, hf0] at hfetch0; cases hfetch0
    let s1 := prog0.evalInst ci0 s
    have hstep1 : s1.status ≠ .Running ∨
        (s1.pc = c0Base + 4#64 ∧ s1.sp = s.sp - 48#64 ∧
         s1.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) ∧
         s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) ∧
         prog0.CodeLoaded s1.mem ∧ prog1.CodeLoaded s1.mem ∧ prog2.CodeLoaded s1.mem ∧ prog3.CodeLoaded s1.mem ∧
         (∀ q, s1.mem.perm q = s.mem.perm q) ∧
         (∀ q, s.mem.isLazyFree q = false → s1.mem.isLazyFree q = false) ∧
         (∀ q, s.mem.perm q = some Perm.rx → s1.mem.read8 q = s.mem.read8 q) ∧
         (∀ q, (∀ j < 8, q ≠ s.sp - 48#64 + BitVec.ofNat 64 j) →
               (∀ j < 8, q ≠ s.sp - 40#64 + BitVec.ofNat 64 j) →
               s1.mem.read8 q = s.mem.read8 q)) := by
      dsimp only [s1, ci0, Arm64.Program.evalInst, execInstWithSvc, execStp]
      by_cases h1 : (!checkAddrSPAligned s (.PreIndex .sp (-48#64))) = true
      · left; simp only [h1, ↓reduceIte, State.setStatus]; intro h; cases h
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have hea : evalAddrMode s (.PreIndex .sp (-48#64)) = (s.sp - 48#64, some (.sp, s.sp - 48#64)) := by
          simp only [evalAddrMode, State.readReg64, bv_add_neg48_eq]
        rw [hea]; dsimp only
        by_cases h2 : (!(s.mem.canWrite (s.sp - 48#64) 8 && s.mem.canWrite (s.sp - 48#64 + 8#64) 8)) = true
        · left; simp [h2, State.setStatus]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          have hcwA : s.mem.canWrite (s.sp - 48#64) 8 = true := by
            by_cases ht : s.mem.canWrite (s.sp - 48#64) 8 = true; exact ht; exfalso; apply h2; simp [ht]
          have hcwB : s.mem.canWrite (s.sp - 48#64 + 8#64) 8 = true := by
            by_cases ht : s.mem.canWrite (s.sp - 48#64 + 8#64) 8 = true; exact ht; exfalso; apply h2; simp [ht]
          have hm1_cwB : (s.mem.write64 (s.sp - 48#64) (s.readReg64 (.gpr 29#5))).canWrite (s.sp - 48#64 + 8#64) 8 = true := by
            rw [canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]; exact hcwB
          right
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [State.advancePC, State.writeReg64, State.setMem, hpc]
          · simp [State.advancePC, State.writeReg64, State.setMem]
          · simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64, RegFile.read]
          · simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64, RegFile.read]
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog0 _ _ _ (codeLoaded_write64_of_canWrite prog0 s.mem _ _ hc0Load hcwA) hm1_cwB
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog1 _ _ _ (codeLoaded_write64_of_canWrite prog1 s.mem _ _ hc1Load hcwA) hm1_cwB
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog2 _ _ _ (codeLoaded_write64_of_canWrite prog2 s.mem _ _ hc2Load hcwA) hm1_cwB
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog3 _ _ _ (codeLoaded_write64_of_canWrite prog3 s.mem _ _ hc3Load hcwA) hm1_cwB
          · intro q
            simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact (perm_write64 _ _ q _).trans (perm_write64 _ _ q _)
          · intro q hq
            simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)
          · intro q hrx
            simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            rw [read8_write64_of_rx _ _ _ q hm1_cwB ((perm_write64 _ _ q _).trans hrx)]
            exact read8_write64_of_rx s.mem _ _ q hcwA hrx
          · intro q hA hB
            simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            rw [bv_sub48_add_8]
            rw [read8_write64_outside _ _ _ _ hB, read8_write64_outside _ _ _ _ hA]
    rcases hstep1 with hnr1 | ⟨hs1_pc, hs1_sp, hs1_x0, hs1_x1, hs1_l0, hs1_l1, hs1_l2, hs1_l3, hs1_perm, hs1_lazy, hs1_rx, hs1_mem_eq⟩
    · rcases hw1 with ⟨hrun1, _, _, _⟩ | ⟨hrun1, _, _, _⟩ <;> exact absurd hrun1 hnr1
    · have hf1 : prog0.fetchMem s1.mem (c0Base + 4#64) = some ci1 := by
        have hf := hfAt s1.mem ⟨1, by decide⟩ hs1_l0
        dsimp only [c0Arr, Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr] at hf
        simpa [hdec1] using hf
      rcases hw1 with ⟨_, hfetch1, hisret1, _⟩ | ⟨_, hfetch1, _, hw2⟩
      · rw [hs1_pc, hf1] at hfetch1; cases hfetch1; simp [isReturn, ci1] at hisret1
      · rw [hs1_pc, hf1] at hfetch1; cases hfetch1
        let s2 := prog0.evalInst ci1 s1
        have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
          dsimp only [s2, ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
        have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
        have hs2_pc : s2.pc = c0Base + 8#64 := by rw [hs2_eq]; simp [State.advancePC, State.writeReg64, hs1_pc]; bv_omega
        have hs2_sp : s2.sp = s.sp - 48#64 := by rw [hs2_eq]; exact hs1_sp
        have hs2_x0 : s2.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) := by
          rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]; exact hs1_x0
        have hs2_x1 : s2.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
          rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide)]; exact hs1_x1
        have hf2 : prog0.fetchMem s2.mem (c0Base + 8#64) = some ci2 := by
          rw [hs2_mem]
          have hf := hfAt s1.mem ⟨2, by decide⟩ hs1_l0
          dsimp only [c0Arr, Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr] at hf
          simpa [hdec2] using hf
        rcases hw2 with ⟨_, hfetch2, hisret2, _⟩ | ⟨_, hfetch2, _, hw3⟩
        · rw [hs2_pc, hf2] at hfetch2; cases hfetch2; simp [isReturn, ci2] at hisret2
        · rw [hs2_pc, hf2] at hfetch2; cases hfetch2
          let s3 := prog0.evalInst ci2 s2
          have hstep3 : s3.status ≠ .Running ∨
              (s3.pc = c0Base + 12#64 ∧ s3.sp = s.sp - 48#64 ∧
               s3.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) ∧
               prog0.CodeLoaded s3.mem ∧ prog1.CodeLoaded s3.mem ∧ prog2.CodeLoaded s3.mem ∧ prog3.CodeLoaded s3.mem ∧
               (∀ q, s3.mem.perm q = s.mem.perm q) ∧
               (∀ q, s.mem.isLazyFree q = false → s3.mem.isLazyFree q = false) ∧
               (∀ q, s.mem.perm q = some Perm.rx → s3.mem.read8 q = s.mem.read8 q) ∧
               s3.mem.read64 (s.sp - 32#64) = s.readReg64 (argReg 1)) := by
            dsimp only [s3, ci2, Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
            by_cases h1 : (!checkAddrSPAligned s2 (.Offset .sp 16#64)) = true
            · left; simp [h1, State.setStatus]
            · simp only [h1, Bool.false_eq_true, ↓reduceIte]
              have hea : evalAddrMode s2 (.Offset .sp 16#64) = (s.sp - 32#64, none) := by
                simp [evalAddrMode, State.readReg64, hs2_sp, bv_sub48_add_16]
              rw [hea]; dsimp only
              by_cases h2 : (!s2.mem.canWrite (s.sp - 32#64) 8) = true
              · left; simp [h2, State.setStatus]
              · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                have hcw3 : s2.mem.canWrite (s.sp - 32#64) 8 = true := by
                  by_cases ht : s2.mem.canWrite (s.sp - 32#64) 8 = true; exact ht; exfalso; apply h2; simp [ht]
                right
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp [State.advancePC, State.setMem, hs2_pc]; bv_omega
                · simp [State.advancePC, State.setMem, hs2_sp]
                · rw [← hs2_x0]; rfl
                · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs2_mem]
                  exact codeLoaded_write64_of_canWrite prog0 _ _ _ hs1_l0 (hs2_mem ▸ hcw3)
                · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs2_mem]
                  exact codeLoaded_write64_of_canWrite prog1 _ _ _ hs1_l1 (hs2_mem ▸ hcw3)
                · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs2_mem]
                  exact codeLoaded_write64_of_canWrite prog2 _ _ _ hs1_l2 (hs2_mem ▸ hcw3)
                · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs2_mem]
                  exact codeLoaded_write64_of_canWrite prog3 _ _ _ hs1_l3 (hs2_mem ▸ hcw3)
                · intro q
                  simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs2_mem]
                  exact (perm_write64 _ _ q _).trans (hs1_perm q)
                · intro q hq
                  simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs2_mem]
                  exact isLazyFree_write64_false _ _ _ _ (hs1_lazy q hq)
                · intro q hrx
                  simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs2_mem]
                  rw [read8_write64_of_rx _ _ _ q (hs2_mem ▸ hcw3) ((hs1_perm q).trans hrx)]
                  exact hs1_rx q hrx
                · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs2_mem]
                  rw [read64_write64]; exact hs2_x1
          rcases hstep3 with hnr3 | ⟨hs3_pc, hs3_sp, hs3_x0, hs3_l0, hs3_l1, hs3_l2, hs3_l3, hs3_perm, hs3_lazy, hs3_rx, hs3_saved_out⟩
          · rcases hw3 with ⟨hrun3, _, _, _⟩ | ⟨hrun3, _, _, _⟩ <;> exact absurd hrun3 hnr3
          · have hf3 : prog0.fetchMem s3.mem (c0Base + 12#64) = some ci3 := by
              have hf := hfAt s3.mem ⟨3, by decide⟩ hs3_l0
              dsimp only [c0Arr, Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr] at hf
              simpa [hdec3] using hf
            rcases hw3 with ⟨_, hfetch3, hisret3, _⟩ | ⟨_, hfetch3, _, hw4⟩
            · rw [hs3_pc, hf3] at hfetch3; cases hfetch3; simp [isReturn, ci3] at hisret3
            · rw [hs3_pc, hf3] at hfetch3; cases hfetch3
              let s4 := prog0.evalInst ci3 s3
              have hs4_eq : s4 = (s3.writeReg64 (.gpr 1#5) (s3.sp + 24#64)).advancePC := by
                dsimp only [s4, ci3, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
                simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
              have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; rfl
              have hs4_pc : s4.pc = c0Base + 16#64 := by rw [hs4_eq]; simp [State.advancePC, State.writeReg64, hs3_pc]; bv_omega
              have hs4_sp : s4.sp = s.sp - 48#64 := by rw [hs4_eq]; exact hs3_sp
              have hs4_x0 : s4.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) := by
                rw [hs4_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide)]; exact hs3_x0
              have hs4_x1 : s4.readReg64 (.gpr 1#5) = s.sp - 24#64 := by
                rw [hs4_eq, readReg64_advancePC, writeReg64_readReg64_same _ 1#5 (by decide), hs3_sp, bv_sub48_add_24]
              have hf4 : prog0.fetchMem s4.mem (c0Base + 16#64) = some ci4 := by
                rw [hs4_mem]; simpa [c0Arr, hdec4] using hfAt s3.mem ⟨4, by decide⟩ hs3_l0
              rcases hw4 with ⟨_, hfetch4, hisret4, _⟩ | ⟨_, hfetch4, _, hw5⟩
              · rw [hs4_pc, hf4] at hfetch4; cases hfetch4; simp [isReturn, ci4] at hisret4
              · rw [hs4_pc, hf4] at hfetch4; cases hfetch4
                let s5 := prog0.evalInst ci4 s4
                have hs5_eq : s5 = (s4.writeReg64 (.gpr 30#5) (s4.pc + 4#64)).setPC
                    (s4.pc + (((callImm (c0Base + 16#64) c1Base).signExtend 64) <<< 2)) := rfl
                have hs5_mem : s5.mem = s3.mem := by rw [hs5_eq]; exact hs4_mem
                have hs5_pc : s5.pc = c1Base := by
                  rw [hs5_eq]; simp only [State.setPC, hs4_pc]; exact callReach_add hReach1
                have hs5_sp : s5.sp = s.sp - 48#64 := by rw [hs5_eq]; exact hs4_sp
                have hs5_x0 : s5.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) := by
                  rw [hs5_eq]; exact (writeReg64_readReg64_diff s4 30#5 0#5 _ (by decide)).trans hs4_x0
                have hs5_x1 : s5.readReg64 (.gpr 1#5) = s.sp - 24#64 := by
                  rw [hs5_eq]; exact (writeReg64_readReg64_diff s4 30#5 1#5 _ (by decide)).trans hs4_x1
                dsimp only [depthAfter] at hw5
                obtain ⟨fc1, evsC1, evsAfterC1, hwC1_0, hwRest1, hevs1⟩ := dwalk_split_call hw5
                have hwC1_p : DWalk prog1 mkEvent 0 s5 fc1 evsC1 := dwalk_change_prog hwC1_0
                have hs5_lr : s5.readReg64 (argReg 30) = c0Base + 20#64 := by
                  change s5.readReg64 (.gpr 30#5) = c0Base + 20#64
                  rw [hs5_eq, readReg64_setPC, writeReg64_readReg64_same _ 30#5 (by decide), hs4_pc]; bv_omega
                have hs5_x1_disj : ∀ j < 8, ∀ k < 8,
                    s5.readReg64 (argReg 1) + BitVec.ofNat 64 j ≠ s5.sp - 8#64 + BitVec.ofNat 64 k := by
                  intro j hj k hk heq
                  rw [show s5.readReg64 (argReg 1) = s.sp - 24#64 from hs5_x1, hs5_sp, bv_c0_sub48_sub8] at heq; bv_omega
                obtain ⟨hc1_perm, hc1_lazy, hc1_rx, hc1_pc, hc1_sp, hc1_mem_eq, hc1_len, hc1_tgt, hc1_low, hc1_rd, hc1_wr⟩ :=
                  callee1_trace_info p (hs5_mem ▸ hs3_l1) (hs5_mem ▸ hs3_l3) hReach3 hs5_pc hs5_x1_disj hwC1_p
                have hfc1_pc : fc1.pc = c0Base + 20#64 := hc1_pc.trans hs5_lr
                have hfc1_sp : fc1.sp = s.sp - 48#64 := hc1_sp.trans hs5_sp
                have hfc1_perm : ∀ q, fc1.mem.perm q = s.mem.perm q := fun q =>
                  (hc1_perm q).trans (hs5_mem ▸ hs3_perm q)
                have hfc1_lazy : ∀ q, s.mem.isLazyFree q = false → fc1.mem.isLazyFree q = false := fun q hq =>
                  hc1_lazy q (hs5_mem ▸ hs3_lazy q hq)
                have hfc1_rx : ∀ q, s.mem.perm q = some Perm.rx → fc1.mem.read8 q = s.mem.read8 q := fun q hrx =>
                  (hc1_rx q (hs5_mem ▸ (hs3_perm q).trans hrx)).trans (hs5_mem ▸ hs3_rx q hrx)
                have hfc1_l0 : prog0.CodeLoaded fc1.mem :=
                  codeLoaded_of_rx_eq hc0Load hfc1_rx hfc1_perm hfc1_lazy
                have hfc1_l2 : prog2.CodeLoaded fc1.mem :=
                  codeLoaded_of_rx_eq hc2Load hfc1_rx hfc1_perm hfc1_lazy
                have hfc1_read_out : fc1.mem.read64 (s.sp - 32#64) = s.readReg64 (argReg 1) := by
                  have hdisj1 : ∀ j < 8, ∀ k < 8, s.sp - 32#64 + BitVec.ofNat 64 j ≠ s5.readReg64 (argReg 1) + BitVec.ofNat 64 k := by
                    intro j hj k hk heq
                    rw [show s5.readReg64 (argReg 1) = s.sp - 24#64 from hs5_x1] at heq
                    bv_omega
                  have hdisj2 : ∀ j < 8, ∀ k < 8, s.sp - 32#64 + BitVec.ofNat 64 j ≠ s5.sp - 16#64 + BitVec.ofNat 64 k := by
                    intro j hj k hk heq; rw [hs5_sp, bv_sub48_sub16] at heq; bv_omega
                  have hdisj3 : ∀ j < 8, ∀ k < 8, s.sp - 32#64 + BitVec.ofNat 64 j ≠ s5.sp - 8#64 + BitVec.ofNat 64 k := by
                    intro j hj k hk heq; rw [hs5_sp, bv_c0_sub48_sub8] at heq; bv_omega
                  have hsame : ∀ j < 8, fc1.mem.read8 (s.sp - 32#64 + BitVec.ofNat 64 j) =
                      s3.mem.read8 (s.sp - 32#64 + BitVec.ofNat 64 j) := fun j hj => by
                    rw [← hs5_mem]
                    exact hc1_mem_eq _ (hdisj1 j hj) (hdisj2 j hj) (hdisj3 j hj)
                  rw [← hs3_saved_out]
                  unfold Arm64.Memory.read64; dsimp only
                  have h0 : fc1.mem.read8 (s.sp - 32#64 + 0#64) = s3.mem.read8 (s.sp - 32#64 + 0#64) := hsame 0 (by omega)
                  rw [h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
                    hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
                -- Step 5: mov x9, #1
                have hf5 : prog0.fetchMem fc1.mem (c0Base + 20#64) = some ci5 := by
                  have hf := hfAt fc1.mem ⟨5, by decide⟩ hfc1_l0
                  dsimp only [c0Arr, Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr] at hf
                  simpa [hdec5] using hf
                rcases hwRest1 with ⟨_, hfetch5, hisret5, _⟩ | ⟨_, hfetch5, _, hw6⟩
                · rw [hfc1_pc, hf5] at hfetch5; cases hfetch5; simp [isReturn, ci5] at hisret5
                · rw [hfc1_pc, hf5] at hfetch5; cases hfetch5
                  let s6 := prog0.evalInst ci5 fc1
                  have hs6_mem : s6.mem = fc1.mem := rfl
                  have hs6_pc : s6.pc = c0Base + 24#64 := by
                    dsimp only [s6, ci5, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
                    simp [State.advancePC, State.writeReg, State.writeReg64, hfc1_pc]; bv_omega
                  have hs6_sp : s6.sp = s.sp - 48#64 := hfc1_sp
                  -- Step 6: str x9, [sp, #32]
                  have hf6 : prog0.fetchMem s6.mem (c0Base + 24#64) = some ci6 := by
                    rw [hs6_mem]
                    have hf := hfAt fc1.mem ⟨6, by decide⟩ hfc1_l0
                    dsimp only [c0Arr, Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr] at hf
                    simpa [hdec6] using hf
                  rcases hw6 with ⟨_, hfetch6, hisret6, _⟩ | ⟨_, hfetch6, _, hw7⟩
                  · rw [hs6_pc, hf6] at hfetch6; cases hfetch6; simp [isReturn, ci6] at hisret6
                  · rw [hs6_pc, hf6] at hfetch6; cases hfetch6
                    let s7 := prog0.evalInst ci6 s6
                    have hstep7 : s7.status ≠ .Running ∨
                        (s7.pc = c0Base + 28#64 ∧ s7.sp = s.sp - 48#64 ∧
                         prog0.CodeLoaded s7.mem ∧ prog2.CodeLoaded s7.mem ∧
                         (∀ q, s7.mem.perm q = s.mem.perm q) ∧
                         (∀ q, s.mem.isLazyFree q = false → s7.mem.isLazyFree q = false) ∧
                         (∀ q, s.mem.perm q = some Perm.rx → s7.mem.read8 q = s.mem.read8 q) ∧
                         s7.mem.read64 (s.sp - 32#64) = s.readReg64 (argReg 1)) := by
                      dsimp only [s7, ci6, Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
                      by_cases h1 : (!checkAddrSPAligned s6 (.Offset .sp 32#64)) = true
                      · left; simp [h1, State.setStatus]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        have hea : evalAddrMode s6 (.Offset .sp 32#64) = (s.sp - 16#64, none) := by
                          simp [evalAddrMode, State.readReg64, hs6_sp, bv_sub48_add_32]
                        rw [hea]; dsimp only
                        by_cases h2 : (!s6.mem.canWrite (s.sp - 16#64) 8) = true
                        · left; simp [h2, State.setStatus]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                          have hcw7 : s6.mem.canWrite (s.sp - 16#64) 8 = true := by
                            by_cases ht : s6.mem.canWrite (s.sp - 16#64) 8 = true; exact ht; exfalso; apply h2; simp [ht]
                          right
                          refine ⟨?_, hs6_sp, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · simp [State.advancePC, State.setMem, hs6_pc]; bv_omega
                          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact codeLoaded_write64_of_canWrite prog0 _ _ _ hfc1_l0 (hs6_mem ▸ hcw7)
                          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact codeLoaded_write64_of_canWrite prog2 _ _ _ hfc1_l2 (hs6_mem ▸ hcw7)
                          · intro q
                            simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact (perm_write64 _ _ q _).trans (hfc1_perm q)
                          · intro q hq
                            simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact isLazyFree_write64_false _ _ _ _ (hfc1_lazy q hq)
                          · intro q hrx
                            simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            rw [read8_write64_of_rx _ _ _ q (hs6_mem ▸ hcw7) ((hfc1_perm q).trans hrx)]
                            exact hfc1_rx q hrx
                          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            have hsame : ∀ j < 8,
                                (fc1.mem.write64 (s.sp - 16#64) (s6.readReg64 (.gpr 9#5))).read8 (s.sp - 32#64 + BitVec.ofNat 64 j) =
                                fc1.mem.read8 (s.sp - 32#64 + BitVec.ofNat 64 j) := fun j hj =>
                              read8_write64_outside _ _ _ _ (fun k hk heq => by bv_omega)
                            rw [← hfc1_read_out]
                            unfold Arm64.Memory.read64; dsimp only
                            have h0 := hsame 0 (by omega)
                            rw [show s.sp - 32#64 + 0#64 = s.sp - 32#64 + BitVec.ofNat 64 0 from rfl,
                              h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
                              hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
                    rcases hstep7 with hnr7 | ⟨hs7_pc, hs7_sp, hs7_l0, hs7_l2, hs7_perm, hs7_lazy, hs7_rx, hs7_read_out⟩
                    · rcases hw7 with ⟨hrun7, _, _, _⟩ | ⟨hrun7, _, _, _⟩ <;> exact absurd hrun7 hnr7
                    · -- Step 7: add x0, sp, #24
                      have hf7 : prog0.fetchMem s7.mem (c0Base + 28#64) = some ci7 := by
                        have hf := hfAt s7.mem ⟨7, by decide⟩ hs7_l0
                        dsimp only [c0Arr, Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr] at hf
                        simpa [hdec7] using hf
                      rcases hw7 with ⟨_, hfetch7, hisret7, _⟩ | ⟨_, hfetch7, _, hw8⟩
                      · rw [hs7_pc, hf7] at hfetch7; cases hfetch7; simp [isReturn, ci7] at hisret7
                      · rw [hs7_pc, hf7] at hfetch7; cases hfetch7
                        let s8 := prog0.evalInst ci7 s7
                        have hs8_eq : s8 = (s7.writeReg64 (.gpr 0#5) (s7.sp + 24#64)).advancePC := by
                          dsimp only [s8, ci7, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
                          simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
                        have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq]; rfl
                        have hs8_pc : s8.pc = c0Base + 32#64 := by rw [hs8_eq]; simp [State.advancePC, State.writeReg64, hs7_pc]; bv_omega
                        have hs8_sp : s8.sp = s.sp - 48#64 := by rw [hs8_eq]; exact hs7_sp
                        have hs8_x0 : s8.readReg64 (.gpr 0#5) = s.sp - 24#64 := by
                          rw [hs8_eq, readReg64_advancePC, writeReg64_readReg64_same _ 0#5 (by decide), hs7_sp, bv_sub48_add_24]
                        -- Step 8: add x1, sp, #32
                        have hf8 : prog0.fetchMem s8.mem (c0Base + 32#64) = some ci8 := by
                          rw [hs8_mem]
                          have hf := hfAt s7.mem ⟨8, by decide⟩ hs7_l0
                          dsimp only [c0Arr, Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr] at hf
                          simpa [hdec8] using hf
                        rcases hw8 with ⟨_, hfetch8, hisret8, _⟩ | ⟨_, hfetch8, _, hw9⟩
                        · rw [hs8_pc, hf8] at hfetch8; cases hfetch8; simp [isReturn, ci8] at hisret8
                        · rw [hs8_pc, hf8] at hfetch8; cases hfetch8
                          let s9 := prog0.evalInst ci8 s8
                          have hs9_eq : s9 = (s8.writeReg64 (.gpr 1#5) (s8.sp + 32#64)).advancePC := by
                            dsimp only [s9, ci8, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
                            simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
                          have hs9_mem : s9.mem = s7.mem := by rw [hs9_eq]; exact hs8_mem
                          have hs9_pc : s9.pc = c0Base + 36#64 := by rw [hs9_eq]; simp [State.advancePC, State.writeReg64, hs8_pc]; bv_omega
                          have hs9_sp : s9.sp = s.sp - 48#64 := by rw [hs9_eq]; exact hs8_sp
                          have hs9_x0 : s9.readReg64 (.gpr 0#5) = s.sp - 24#64 := by
                            rw [hs9_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide)]; exact hs8_x0
                          have hs9_x1 : s9.readReg64 (.gpr 1#5) = s.sp - 16#64 := by
                            rw [hs9_eq, readReg64_advancePC, writeReg64_readReg64_same _ 1#5 (by decide), hs8_sp, bv_sub48_add_32]
                          -- Step 9: ldr x2, [sp, #16]
                          have hf9 : prog0.fetchMem s9.mem (c0Base + 36#64) = some ci9 := by
                            rw [hs9_mem]
                            have hf := hfAt s7.mem ⟨9, by decide⟩ hs7_l0
                            dsimp only [c0Arr, Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr] at hf
                            simpa [hdec9] using hf
                          rcases hw9 with ⟨_, hfetch9, hisret9, _⟩ | ⟨_, hfetch9, _, hw10⟩
                          · rw [hs9_pc, hf9] at hfetch9; cases hfetch9; simp [isReturn, ci9] at hisret9
                          · rw [hs9_pc, hf9] at hfetch9; cases hfetch9
                            let s10 := prog0.evalInst ci9 s9
                            have hstep10 : s10.status ≠ .Running ∨
                                (s10.mem = s7.mem ∧ s10.pc = c0Base + 40#64 ∧ s10.sp = s.sp - 48#64 ∧
                                 s10.readReg64 (.gpr 0#5) = s.sp - 24#64 ∧
                                 s10.readReg64 (.gpr 1#5) = s.sp - 16#64 ∧
                                 s10.readReg64 (.gpr 2#5) = s.readReg64 (argReg 1)) := by
                              dsimp only [s10, ci9, Arm64.Program.evalInst, execInstWithSvc, execLdr, MemWidth.bytes]
                              by_cases h1 : (!checkAddrSPAligned s9 (.Offset .sp 16#64)) = true
                              · left; simp [h1, State.setStatus]
                              · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                                have hea : evalAddrMode s9 (.Offset .sp 16#64) = (s.sp - 32#64, none) := by
                                  simp [evalAddrMode, State.readReg64, hs9_sp, bv_sub48_add_16]
                                rw [hea]; dsimp only
                                by_cases h2 : (!s9.mem.canRead (s.sp - 32#64) 8) = true
                                · left; simp [h2, State.setStatus]
                                · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                                  right
                                  refine ⟨hs9_mem, ?_, hs9_sp, ?_, ?_, ?_⟩
                                  · simp [State.advancePC, State.writeReg64, State.writeReg, hs9_pc]; bv_omega
                                  · rw [readReg64_advancePC]; exact (writeReg64_readReg64_diff s9 2#5 0#5 _ (by decide)).trans hs9_x0
                                  · rw [readReg64_advancePC]; exact (writeReg64_readReg64_diff s9 2#5 1#5 _ (by decide)).trans hs9_x1
                                  · change (s9.writeReg64 (.gpr 2#5) (s9.mem.read64 (s.sp - 32#64))).readReg64 (.gpr 2#5) = _
                                    rw [writeReg64_readReg64_same _ 2#5 (by decide), hs9_mem]; exact hs7_read_out
                            rcases hstep10 with hnr10 | ⟨hs10_mem, hs10_pc, hs10_sp, hs10_x0, hs10_x1, hs10_x2⟩
                            · rcases hw10 with ⟨hrun10, _, _, _⟩ | ⟨hrun10, _, _, _⟩ <;> exact absurd hrun10 hnr10
                            · -- Step 10: bl c2Base
                              have hf10 : prog0.fetchMem s10.mem (c0Base + 40#64) = some ci10 := by
                                rw [hs10_mem]; simpa [hdec10] using hfAt s7.mem ⟨10, by decide⟩ hs7_l0
                              rcases hw10 with ⟨_, hfetch10, hisret10, _⟩ | ⟨_, hfetch10, _, hw11⟩
                              · rw [hs10_pc, hf10] at hfetch10; cases hfetch10; simp [isReturn, ci10] at hisret10
                              · rw [hs10_pc, hf10] at hfetch10; cases hfetch10
                                let s11 := prog0.evalInst ci10 s10
                                have hs11_eq : s11 = (s10.writeReg64 (.gpr 30#5) (s10.pc + 4#64)).setPC
                                    (s10.pc + (((callImm (c0Base + 40#64) c2Base).signExtend 64) <<< 2)) := rfl
                                have hs11_mem : s11.mem = s7.mem := by rw [hs11_eq]; exact hs10_mem
                                have hs11_pc : s11.pc = c2Base := by
                                  rw [hs11_eq]; simp only [State.setPC, hs10_pc]; exact callReach_add hReach2
                                have hs11_sp : s11.sp = s.sp - 48#64 := by rw [hs11_eq]; exact hs10_sp
                                have hs11_x0 : s11.readReg64 (.gpr 0#5) = s.sp - 24#64 := by
                                  rw [hs11_eq]; exact (writeReg64_readReg64_diff s10 30#5 0#5 _ (by decide)).trans hs10_x0
                                have hs11_x1 : s11.readReg64 (.gpr 1#5) = s.sp - 16#64 := by
                                  rw [hs11_eq]; exact (writeReg64_readReg64_diff s10 30#5 1#5 _ (by decide)).trans hs10_x1
                                have hs11_x2 : s11.readReg64 (.gpr 2#5) = s.readReg64 (argReg 1) := by
                                  rw [hs11_eq]; exact (writeReg64_readReg64_diff s10 30#5 2#5 _ (by decide)).trans hs10_x2
                                have hs11_lr : s11.readReg64 (.gpr 30#5) = c0Base + 44#64 := by
                                  rw [hs11_eq, readReg64_setPC, writeReg64_readReg64_same _ 30#5 (by decide), hs10_pc]; bv_omega
                                dsimp only [depthAfter] at hw11
                                obtain ⟨fc2, evsC2, evsAfterC2, hwC2_0, hwRest2, hevs2⟩ := dwalk_split_call hw11
                                have hwC2_p : DWalk prog2 mkEvent 0 s11 fc2 evsC2 := dwalk_change_prog hwC2_0
                                obtain ⟨hc2_perm, hc2_lazy, hc2_rx, hc2_pc, hc2_sp, hc2_len, hc2_tgt, hc2_low, hc2_rd, hc2_wr⟩ :=
                                  callee2_trace_info (hs11_mem ▸ hs7_l2) hs11_pc hwC2_p
                                have hfc2_pc : fc2.pc = c0Base + 44#64 := hc2_pc.trans hs11_lr
                                have hfc2_sp : fc2.sp = s.sp - 48#64 := hc2_sp.trans hs11_sp
                                have hfc2_perm : ∀ q, fc2.mem.perm q = s.mem.perm q := fun q =>
                                  (hc2_perm q).trans (hs11_mem ▸ hs7_perm q)
                                have hfc2_lazy : ∀ q, s.mem.isLazyFree q = false → fc2.mem.isLazyFree q = false := fun q hq =>
                                  hc2_lazy q (hs11_mem ▸ hs7_lazy q hq)
                                have hfc2_rx : ∀ q, s.mem.perm q = some Perm.rx → fc2.mem.read8 q = s.mem.read8 q := fun q hrx =>
                                  (hc2_rx q (hs11_mem ▸ (hs7_perm q).trans hrx)).trans (hs11_mem ▸ hs7_rx q hrx)
                                have hfc2_l0 : prog0.CodeLoaded fc2.mem :=
                                  codeLoaded_of_rx_eq hc0Load hfc2_rx hfc2_perm hfc2_lazy
                                -- Step 11: ldp x29, x30, [sp], #48
                                have hf11 : prog0.fetchMem fc2.mem (c0Base + 44#64) = some ci11 := by
                                  have hf := hfAt fc2.mem ⟨11, by decide⟩ hfc2_l0
                                  dsimp only [c0Arr, Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr] at hf
                                  simpa [hdec11] using hf
                                rcases hwRest2 with ⟨_, hfetch11, hisret11, _⟩ | ⟨_, hfetch11, _, hw12⟩
                                · rw [hfc2_pc, hf11] at hfetch11; cases hfetch11; simp [isReturn, ci11] at hisret11
                                · rw [hfc2_pc, hf11] at hfetch11; cases hfetch11
                                  let s12 := prog0.evalInst ci11 fc2
                                  have hstep12 : s12.status ≠ .Running ∨
                                      (s12.mem = fc2.mem ∧ s12.pc = c0Base + 48#64 ∧ s12.sp = s.sp) := by
                                    dsimp only [s12, ci11, Arm64.Program.evalInst, execInstWithSvc, execLdp]
                                    by_cases h1 : (!checkAddrSPAligned fc2 (.PostIndex .sp 48#64)) = true
                                    · left; simp [h1, State.setStatus]
                                    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                                      have hea : evalAddrMode fc2 (.PostIndex .sp 48#64) = (s.sp - 48#64, some (.sp, s.sp)) := by
                                        simp [evalAddrMode, State.readReg64, hfc2_sp, bv_sub48_add_48]
                                      rw [hea]; dsimp only
                                      by_cases h2 : (!(fc2.mem.canRead (s.sp - 48#64) 8 && fc2.mem.canRead (s.sp - 48#64 + 8#64) 8)) = true
                                      · left; simp [h2, State.setStatus]
                                      · right
                                        simp only [h2, Bool.false_eq_true, ↓reduceIte]
                                        refine ⟨rfl, ?_, ?_⟩
                                        · change fc2.pc + 4#64 = c0Base + 48#64
                                          rw [hfc2_pc, BitVec.add_assoc]; rfl
                                        · simp [State.advancePC, State.writeReg64, State.writeReg]
                                  rcases hstep12 with hnr12 | ⟨hs12_mem, hs12_pc, hs12_sp⟩
                                  · rcases hw12 with ⟨hrun12, _, _, _⟩ | ⟨hrun12, _, _, _⟩ <;> exact absurd hrun12 hnr12
                                  · -- Step 12: ret
                                    have hf12 : prog0.fetchMem s12.mem (c0Base + 48#64) = some ci12 := by
                                      rw [hs12_mem]
                                      have hf := hfAt fc2.mem ⟨12, by decide⟩ hfc2_l0
                                      dsimp only [c0Arr, Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr] at hf
                                      simpa [hdec12] using hf
                                    rcases hw12 with ⟨_, hfetch12, _, _⟩ | ⟨_, hfetch12, hinner12, _⟩
                                    · rw [hs12_pc, hf12] at hfetch12; cases hfetch12
                                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                      · intro q; change (prog0.evalInst ci12 s12).mem.perm q = s.mem.perm q
                                        rw [show (prog0.evalInst ci12 s12).mem = s12.mem from rfl, hs12_mem]
                                        exact hfc2_perm q
                                      · intro q hq; change (prog0.evalInst ci12 s12).mem.isLazyFree q = false
                                        rw [show (prog0.evalInst ci12 s12).mem = s12.mem from rfl, hs12_mem]
                                        exact hfc2_lazy q hq
                                      · intro q hrx; change (prog0.evalInst ci12 s12).mem.read8 q = s.mem.read8 q
                                        rw [show (prog0.evalInst ci12 s12).mem = s12.mem from rfl, hs12_mem]
                                        exact hfc2_rx q hrx
                                      · rw [hevs1, hevs2]; simp only [List.length_cons, List.length_nil, List.length_append]
                                        omega
                                      · rw [hevs1, hevs2]; simp only [List.map_append, List.map_cons, List.map_nil, hc1_tgt]
                                        have ht4 : (mkEvent ci4 s4).target = some c1Base := by
                                          dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent, ci4]
                                          rw [hs4_pc]; exact congrArg some (callReach_add hReach1)
                                        have ht10 : (mkEvent ci10 s10).target = some c2Base := by
                                          dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent, ci10]
                                          rw [hs10_pc]; exact congrArg some (callReach_add hReach2)
                                        have hmc2 : evsC2.map Event.target = [none, none, none, none, none, none, none] := by
                                          rw [show [none, none, none, none, none, none, none] = List.replicate 7 (none : Option (BitVec 64)) from rfl,
                                            List.eq_replicate_iff]
                                          refine ⟨by simp [hc2_len], fun t ht => ?_⟩
                                          simp only [List.mem_map] at ht
                                          obtain ⟨ev, hev, rfl⟩ := ht
                                          exact hc2_tgt ev hev
                                        rw [ht4, ht10, hmc2]
                                        rfl
                                      · intro ev hev; rw [hevs1, hevs2] at hev
                                        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
                                        rcases hev with rfl | rfl | rfl | rfl | rfl | hev1 | rfl | rfl | rfl | rfl | rfl | rfl | hev2 | rfl | rfl
                                        · left; rfl
                                        · right; left; exact hs1_sp
                                        · right; left; exact hs2_sp
                                        · right; left; exact hs3_sp
                                        · right; left; exact hs4_sp
                                        · rcases hc1_low ev hev1 with hl | hl
                                          · right; left; exact hl.trans hs5_sp
                                          · right; right; rw [hl, hs5_sp, bv_sub48_sub16]
                                        · right; left; exact hfc1_sp
                                        · right; left; exact hs6_sp
                                        · right; left; exact hs7_sp
                                        · right; left; exact hs8_sp
                                        · right; left; exact hs9_sp
                                        · right; left; exact hs10_sp
                                        · right; left; exact (hc2_low ev hev2).trans hs11_sp
                                        · right; left; exact hfc2_sp
                                        · left; exact hs12_sp
                                      · rw [hevs1, hevs2]
                                        simp only [List.flatMap_append, List.filter_append, hc1_rd, hc2_rd,
                                          mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
                                          ci0, ci1, ci2, ci3, ci4, ci5, ci6, ci7, ci8, ci9, ci10, ci11, ci12,
                                          dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
                                          List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
                                          beq_self_eq_true, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                                          List.cons_append, List.nil_append, List.append_nil]
                                        rw [show argReg 0 = .gpr 0#5 from rfl, show argReg 1 = .gpr 1#5 from rfl,
                                          show ((Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).evalInst ci8
                                            ((Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).evalInst ci7
                                              ((Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).evalInst ci6
                                                ((Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).evalInst ci5 fc1)))).readReg64 .sp = s9.sp from rfl,
                                          show fc2.readReg64 .sp = fc2.sp from rfl,
                                          hs5_x0, hs5_sp, hs9_sp, hs11_x0, hs11_x1, hfc2_sp,
                                          bv_sub48_sub16, bv_c0_sub48_sub8, bv_sub48_add_16, bv_sub48_add_8]
                                      · rw [hevs1, hevs2]
                                        simp only [List.flatMap_append, List.filter_append, hc1_wr, hc2_wr,
                                          mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
                                          ci0, ci1, ci2, ci3, ci4, ci5, ci6, ci7, ci8, ci9, ci10, ci11, ci12,
                                          dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
                                          List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
                                          beq_self_eq_true, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                                          List.cons_append, List.nil_append, List.append_nil]
                                        rw [show argReg 1 = .gpr 1#5 from rfl, show argReg 2 = .gpr 2#5 from rfl,
                                          show s.readReg64 .sp + -48#64 = s.sp - 48#64 from bv_add_neg48_eq s.sp,
                                          show ((Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).evalInst ci1
                                            ((Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).evalInst ci0 s)).readReg64 .sp = s2.sp from rfl,
                                          show ((Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).evalInst ci5 fc1).readReg64 .sp = s6.sp from rfl,
                                          hs2_sp, hs5_x1, hs5_sp, hs6_sp, hs11_x2,
                                          bv_sub48_add_16, bv_sub48_sub16, bv_c0_sub48_sub8, bv_sub48_add_32, bv_sub48_add_8]
                                        rfl
                                    · rw [hs12_pc, hf12] at hfetch12; cases hfetch12
                                      exact absurd ⟨rfl, rfl⟩ hinner12

/-! ### Caller Execution Segments (`prefix`, `load_fin`, `tail`) -/

set_option maxHeartbeats 400000 in
private theorem caller_prefix (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (adm : machine.admissible e m a) :
    ∃ (c0Base c1Base c2Base c3Base : BitVec 64)
      (s1 s2 s3 s4 s5 : Arm64.State),
      e.textBytes = (presetBytes a.preset).size ∧
      e.entryOffset = 0 ∧
      e.mkEvent = mkEvent ∧
      e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base) ∧
      CallReach (e.base + 16#64) c0Base ∧
      CallReach (c0Base + 16#64) c1Base ∧
      CallReach (c0Base + 40#64) c2Base ∧
      c1CallReach (c1Base + 12#64) c3Base ∧
      e.calleeName c0Base = "lantern_get_previous_epoch" ∧
      e.calleeName c1Base = "lantern_get_current_epoch" ∧
      e.calleeName c2Base = "lantern_saturating_sub" ∧
      e.calleeName c3Base = "lantern_compute_epoch_at_slot" ∧
      (∀ addr, Within c0Base.toNat 52 addr → ¬Contract.stack e addr) ∧
      (∀ addr, Within c1Base.toNat 24 addr → ¬Contract.stack e addr) ∧
      (∀ addr, Within c2Base.toNat 28 addr → ¬Contract.stack e addr) ∧
      (∀ addr, Within c3Base.toNat 20 addr → ¬Contract.stack e addr) ∧
      e.state.status = .Running ∧
      s1 = e.prog.evalInst i0 e.state ∧
      s2 = e.prog.evalInst i1 s1 ∧
      s3 = e.prog.evalInst i2 s2 ∧
      s4 = e.prog.evalInst i3 s3 ∧
      s5 = e.prog.evalInst (Arm64.Instr.bl (((callImm (e.base + 16#64) c0Base).signExtend 64) <<< 2)) s4 ∧
      e.prog.fetchMem e.state.mem e.state.pc = some i0 ∧
      e.prog.fetchMem s1.mem s1.pc = some i1 ∧
      e.prog.fetchMem s2.mem s2.pc = some i2 ∧
      e.prog.fetchMem s3.mem s3.pc = some i3 ∧
      e.prog.fetchMem s4.mem s4.pc = some (Arm64.Instr.bl (((callImm (e.base + 16#64) c0Base).signExtend 64) <<< 2)) ∧
      s1.status = .Running ∧ s2.status = .Running ∧ s3.status = .Running ∧ s4.status = .Running ∧ s5.status = .Running ∧
      s1.sp = e.state.sp - 48#64 ∧ s2.sp = e.state.sp - 48#64 ∧
      s3.sp = e.state.sp - 48#64 ∧ s4.sp = e.state.sp - 48#64 ∧ s5.sp = e.state.sp - 48#64 ∧
      s4.pc = e.base + 16#64 ∧
      s5.pc = c0Base ∧
      s5.readReg64 (argReg 0) = BitVec.ofNat 64 a.state ∧
      s5.readReg64 (argReg 1) = e.state.sp - 16#64 ∧
      s5.readReg64 (argReg 29) = e.state.sp - 48#64 ∧
      s5.readReg64 (argReg 30) = e.base + 20#64 ∧
      (∀ k, 18 ≤ k → k ≤ 28 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      (∀ p, s5.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → s5.mem.isLazyFree p = false) ∧
      (∀ q, e.state.mem.perm q = some Perm.rx → s5.mem.read8 q = e.state.mem.read8 q) ∧
      (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base)).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c3Base (c3Words a.preset).toList).CodeLoaded s5.mem ∧
      (∀ q, ¬Contract.stack e q → s5.mem.read8 q = e.state.mem.read8 q) ∧
      s5.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29) ∧
      s5.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 30) ∧
      s5.mem.read64 (e.state.sp - 32#64) = BitVec.ofNat 64 a.state ∧
      s5.mem.read64 (e.state.sp - 24#64) = BitVec.ofNat 64 a.out := by
  rcases adm with ⟨⟨_, hadm⟩, hpreset⟩
  rcases hpreset with ⟨hText, hOff, hMkEv, c0Base, c1Base, c2Base, c3Base,
    hProg, hReach0, hReach1, hReach2, hReach3, hName0, hName1, hName2, hName3,
    hc0Load, hc1Load, hc2Load, hc3Load, hc0NoStk, hc1NoStk, hc2NoStk, hc3NoStk⟩
  let s0 := e.state
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by simpa [s0, hOff] using hadm.pc
  have hsp16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 112 := by
    have := hadm.stackBytes; simp [spec] at this; exact this
  have hsp112 : 112 ≤ s0.sp.toNat := by
    have := hadm.stackRoom; simp [spec] at this; exact this
  have hstackIn : ∀ (off : Nat) (hge : 8 ≤ off) (hle : off ≤ 112) (j : Nat) (hj : j < 8),
      Contract.stack e (s0.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off hge hle j hj
    unfold Contract.stack
    rw [hsb]
    exact bv_sub_off_add_lt s0.sp off j ⟨hge, hle⟩ (by omega) hsp112
  have hin_stk : ∀ (q : BitVec 64), Contract.stack e q →
      s0.mem.canRead q 1 = true ∧ s0.mem.canWrite q 1 = true := hadm.stackPerm
  have hload0 : (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base)).CodeLoaded s0.mem := by
    rw [← hProg]; exact hadm.loaded
  have hfetchAt : ∀ (k : Nat) (hk : k < (linkedArr a.preset e.base c0Base).size) (m' : Arm64.Memory),
      (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base)).CodeLoaded m' →
      e.prog.fetchMem m' (e.base + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode (linkedArr a.preset e.base c0Base)[k]! := by
    intro k hk m' hm'
    rw [hProg]
    have hm'' : (Arm64.Program.ofWords e.base (linkedArr a.preset e.base c0Base).toList).CodeLoaded m' := by
      simpa [linkedWords] using hm'
    have h := fetch_word_at e.base (linkedArr a.preset e.base c0Base) m' hm'' ⟨k, hk⟩
    simpa [linkedWords, getElem!_pos (linkedArr a.preset e.base c0Base) k hk] using h
  have hsz_ge5 : 5 ≤ (linkedArr a.preset e.base c0Base).size := by
    cases a.preset <;> simp [linkedArr_size]
  have hdec0 : Arm64.decode (linkedArr a.preset e.base c0Base)[0]! = some i0 := by
    cases a.preset <;> first | exact dec_w0_0 | exact dec_w1_0
  have hdec1 : Arm64.decode (linkedArr a.preset e.base c0Base)[1]! = some i1 := by
    cases a.preset <;> first | exact dec_w0_1 | exact dec_w1_1
  have hdec2 : Arm64.decode (linkedArr a.preset e.base c0Base)[2]! = some i2 := by
    cases a.preset <;> first | exact dec_w0_2 | exact dec_w1_2
  have hdec3 : Arm64.decode (linkedArr a.preset e.base c0Base)[3]! = some i3 := by
    cases a.preset <;> first | exact dec_w0_3 | exact dec_w1_3
  have hdec4 : Arm64.decode (linkedArr a.preset e.base c0Base)[4]! =
      some (.bl (((callImm (e.base + 16#64) c0Base).signExtend 64) <<< 2)) := by
    cases a.preset <;> exact decode_blWord (callImm (e.base + 16#64) c0Base)
  have hx0_0 : s0.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
    simpa [argsList, Lantern.Reference.GetFinalityDelay.argsList] using hadm.argRegs 0 (by simp [argsList, Lantern.Reference.GetFinalityDelay.argsList])
  have hx1_0 : s0.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
    simpa [argsList, Lantern.Reference.GetFinalityDelay.argsList] using hadm.argRegs 1 (by simp [argsList, Lantern.Reference.GetFinalityDelay.argsList])
  -- Step 0: i0 = stp x29, x30, [sp, #-48]!
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0]; have h := hfetchAt 0 (by omega) s0.mem hload0; simpa [hdec0] using h
  have hspAligned0 : checkAddrSPAligned s0 (.PreIndex .sp (-48#64)) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; exact hsp16
  have hcw0A : s0.mem.canWrite (s0.sp - 48#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 48#64) fun j hj => (hin_stk _ (hstackIn 48 (by omega) (by omega) j hj)).2
  have hcw0B : s0.mem.canWrite (s0.sp - 40#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 40#64) fun j hj => (hin_stk _ (hstackIn 40 (by omega) (by omega) j hj)).2
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hm0_cw0B : (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (.gpr 29#5))).canWrite (s0.sp - 40#64) 8 = true := by
    rw [canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]; exact hcw0B
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (.gpr 29#5))).write64
      (s0.sp - 40#64) (s0.readReg64 (.gpr 30#5)))).writeReg64 .sp (s0.sp - 48#64)).advancePC) := by
    rw [hs1_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i0, execStp, MemWidth.bytes]
    have hea : evalAddrMode s0 (.PreIndex .sp (-48#64)) = (s0.sp - 48#64, some (.sp, s0.sp - 48#64)) := by
      simp only [evalAddrMode, State.readReg64, Prod.mk.injEq, Option.some.injEq]
      exact ⟨by bv_omega, trivial, by bv_omega⟩
    rw [hea]; dsimp only
    rw [ite_eq_right (fun h => by simp only [hspAligned0, Bool.not_true, Bool.false_eq_true] at h)]
    have hcw0_both : (s0.mem.canWrite (s0.sp - 48#64) 8 && s0.mem.canWrite (s0.sp - 48#64 + 8#64) 8) = true := by
      rw [bv_sub48_add_8, hcw0A, hcw0B]; rfl
    rw [ite_eq_right (fun h => by simp [hcw0_both] at h), bv_sub48_add_8]; rfl
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun0
  have hs1_pc : s1.pc = e.base + 4#64 := by rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem, hpc0]
  have hs1_sp : s1.sp = s0.sp - 48#64 := by rw [hs1_eq]; rfl
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p := fun p => by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    exact (perm_write64 _ _ p _).trans (perm_write64 _ _ p _)
  have hs1_lazy : ∀ p, s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := fun p hp => by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hs1_rx : ∀ q, s0.mem.perm q = some Perm.rx → s1.mem.read8 q = s0.mem.read8 q := fun q hrx => by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    rw [read8_write64_of_rx _ _ _ q hm0_cw0B ((perm_write64 _ _ q _).trans hrx)]
    exact read8_write64_of_rx s0.mem _ _ q hcw0A hrx
  have hs1_load : (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base)).CodeLoaded s1.mem :=
    codeLoaded_of_rx_eq hload0 hs1_rx hs1_perm hs1_lazy
  have hs1_c0 : (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded s1.mem :=
    codeLoaded_of_rx_eq hc0Load hs1_rx hs1_perm hs1_lazy
  have hs1_c1 : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s1.mem :=
    codeLoaded_of_rx_eq hc1Load hs1_rx hs1_perm hs1_lazy
  have hs1_c2 : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s1.mem :=
    codeLoaded_of_rx_eq hc2Load hs1_rx hs1_perm hs1_lazy
  have hs1_c3 : (Arm64.Program.ofWords c3Base (c3Words a.preset).toList).CodeLoaded s1.mem :=
    codeLoaded_of_rx_eq hc3Load hs1_rx hs1_perm hs1_lazy
  have hs1_x0 : s1.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by rw [hs1_eq]; exact hx0_0
  have hs1_x1 : s1.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by rw [hs1_eq]; exact hx1_0
  have hs1_regs : ∀ k, 18 ≤ k → k ≤ 30 → s1.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k _ _ => by
    rw [hs1_eq]; rfl
  have hs1_out : ∀ q, ¬Contract.stack e q → s1.mem.read8 q = s0.mem.read8 q := fun q hns => by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    rw [read8_write64_outside _ _ _ _ (fun j hj heq => hns (by subst heq; exact hstackIn 40 (by omega) (by omega) j hj))]
    exact read8_write64_outside _ _ _ _ (fun j hj heq => hns (by subst heq; exact hstackIn 48 (by omega) (by omega) j hj))
  have hs1_read29 : s1.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    have hsame : ∀ j < 8,
        ((s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (.gpr 29#5))).write64 (s0.sp - 40#64) (s0.readReg64 (.gpr 30#5))).read8
          (s0.sp - 48#64 + BitVec.ofNat 64 j) =
        (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (.gpr 29#5))).read8 (s0.sp - 48#64 + BitVec.ofNat 64 j) :=
      fun j hj => read8_write64_outside _ _ _ _ (fun k hk heq => by bv_omega)
    unfold Arm64.Memory.read64; dsimp only
    rw [show s0.sp - 48#64 + 0#64 = s0.sp - 48#64 + BitVec.ofNat 64 0 from rfl,
      hsame 0 (by omega), hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
      hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
    exact read64_write64 s0.mem (s0.sp - 48#64) (s0.readReg64 (.gpr 29#5))
  have hs1_read30 : s1.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    exact read64_write64 _ (s0.sp - 40#64) (s0.readReg64 (.gpr 30#5))
  -- Step 1: i1 = add x29, sp, #0
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc]; have h := hfetchAt 1 (by omega) s1.mem hs1_load; simpa [hdec1] using h
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) (s0.sp - 48#64)).advancePC := by
    rw [hs2_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg, hs1_sp]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by rw [hs2_eq]; simp [State.advancePC, State.writeReg64, hs1_pc]; bv_omega
  have hs2_sp : s2.sp = s0.sp - 48#64 := by rw [hs2_eq]; exact hs1_sp
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  have hs2_x0 : s2.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
    rw [hs2_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s1 29#5 0#5 _ (by decide)).trans hs1_x0
  have hs2_x1 : s2.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
    rw [hs2_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s1 29#5 1#5 _ (by decide)).trans hs1_x1
  have hs2_x29 : s2.readReg64 (argReg 29) = s0.sp - 48#64 := by
    rw [hs2_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 29#5 (by decide) _
  have hs2_regs : ∀ k, (18 ≤ k ∧ k ≤ 28) ∨ k = 30 → s2.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk => by
    rw [hs2_eq, readReg64_advancePC]
    have hne : BitVec.ofNat 5 k ≠ 29#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff s1 29#5 (BitVec.ofNat 5 k) _ hne).trans (hs1_regs k (by omega) (by omega))
  -- Step 2: i2 = stp x0, x1, [sp, #16]
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_pc, hs2_mem]; have h := hfetchAt 2 (by omega) s1.mem hs1_load; simpa [hdec2] using h
  have hspAligned2 : checkAddrSPAligned s2 (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs2_sp]; exact sp_sub48_aligned16 s0.sp hsp16 (by omega)
  have hcw2A : s2.mem.canWrite (s0.sp - 32#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 32#64) fun j hj => (hin_stk _ (hstackIn 32 (by omega) (by omega) j hj)).2
  have hcw2B : s2.mem.canWrite (s0.sp - 24#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 24#64) fun j hj => (hin_stk _ (hstackIn 24 (by omega) (by omega) j hj)).2
  have hm2_cw2B : (s1.mem.write64 (s0.sp - 32#64) (BitVec.ofNat 64 a.state)).canWrite (s0.sp - 24#64) 8 = true := by
    rw [canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]; exact hs2_mem ▸ hcw2B
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = (s2.setMem ((s1.mem.write64 (s0.sp - 32#64) (BitVec.ofNat 64 a.state)).write64
      (s0.sp - 24#64) (BitVec.ofNat 64 a.out))).advancePC := by
    rw [hs3_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i2, execStp, MemWidth.bytes]
    have hea : evalAddrMode s2 (.Offset .sp 16#64) = (s0.sp - 32#64, none) := by
      simp [evalAddrMode, State.readReg64, hs2_sp, bv_sub48_add_16]
    rw [hea]; dsimp only
    rw [ite_eq_right (fun h => by simp [hspAligned2] at h)]
    have hcw2_both : (s2.mem.canWrite (s0.sp - 32#64) 8 && s2.mem.canWrite (s0.sp - 32#64 + 8#64) 8) = true := by
      rw [show s0.sp - 32#64 + 8#64 = s0.sp - 24#64 from by bv_omega, hcw2A, hcw2B]; rfl
    rw [ite_eq_right (fun h => by simp [hcw2_both] at h), hs2_mem,
      show s2.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.state from hs2_x0,
      show s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out from hs2_x1,
      show s0.sp - 32#64 + 8#64 = s0.sp - 24#64 from by bv_omega]; rfl
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + 12#64 := by rw [hs3_eq]; simp [State.advancePC, State.setMem, hs2_pc]; bv_omega
  have hs3_sp : s3.sp = s0.sp - 48#64 := by rw [hs3_eq]; exact hs2_sp
  have hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p := fun p => by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem]
    exact (perm_write64 _ _ p _).trans ((perm_write64 _ _ p _).trans (hs1_perm p))
  have hs3_lazy : ∀ p, s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false := fun p hp => by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs1_lazy p hp))
  have hs3_rx : ∀ q, s0.mem.perm q = some Perm.rx → s3.mem.read8 q = s0.mem.read8 q := fun q hrx => by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem]
    rw [read8_write64_of_rx _ _ _ q hm2_cw2B ((perm_write64 _ _ q _).trans ((hs1_perm q).trans hrx)),
      read8_write64_of_rx s1.mem _ _ q (hs2_mem ▸ hcw2A) ((hs1_perm q).trans hrx)]
    exact hs1_rx q hrx
  have hs3_load : (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base)).CodeLoaded s3.mem :=
    codeLoaded_of_rx_eq hload0 hs3_rx hs3_perm hs3_lazy
  have hs3_c0 : (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded s3.mem :=
    codeLoaded_of_rx_eq hc0Load hs3_rx hs3_perm hs3_lazy
  have hs3_c1 : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s3.mem :=
    codeLoaded_of_rx_eq hc1Load hs3_rx hs3_perm hs3_lazy
  have hs3_c2 : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s3.mem :=
    codeLoaded_of_rx_eq hc2Load hs3_rx hs3_perm hs3_lazy
  have hs3_c3 : (Arm64.Program.ofWords c3Base (c3Words a.preset).toList).CodeLoaded s3.mem :=
    codeLoaded_of_rx_eq hc3Load hs3_rx hs3_perm hs3_lazy
  have hs3_x0 : s3.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by rw [hs3_eq]; exact hs2_x0
  have hs3_x29 : s3.readReg64 (argReg 29) = s0.sp - 48#64 := by rw [hs3_eq]; exact hs2_x29
  have hs3_regs : ∀ k, (18 ≤ k ∧ k ≤ 28) ∨ k = 30 → s3.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk => by
    rw [hs3_eq]; exact hs2_regs k hk
  have hs3_out : ∀ q, ¬Contract.stack e q → s3.mem.read8 q = s0.mem.read8 q := fun q hns => by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem]
    rw [read8_write64_outside _ _ _ _ (fun j hj heq => hns (by subst heq; exact hstackIn 24 (by omega) (by omega) j hj)),
      read8_write64_outside _ _ _ _ (fun j hj heq => hns (by subst heq; exact hstackIn 32 (by omega) (by omega) j hj))]
    exact hs1_out q hns
  have hs3_read29 : s3.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem, ← hs1_read29]
    have hsame : ∀ j < 8,
        ((s1.mem.write64 (s0.sp - 32#64) (BitVec.ofNat 64 a.state)).write64 (s0.sp - 24#64) (BitVec.ofNat 64 a.out)).read8
          (s0.sp - 48#64 + BitVec.ofNat 64 j) = s1.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 j) := fun j hj => by
      rw [read8_write64_outside _ _ _ _ (fun k hk heq => by bv_omega),
        read8_write64_outside _ _ _ _ (fun k hk heq => by bv_omega)]
    unfold Arm64.Memory.read64; dsimp only
    rw [show s0.sp - 48#64 + 0#64 = s0.sp - 48#64 + BitVec.ofNat 64 0 from rfl,
      hsame 0 (by omega), hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
      hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
  have hs3_read30 : s3.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem, ← hs1_read30]
    have hsame : ∀ j < 8,
        ((s1.mem.write64 (s0.sp - 32#64) (BitVec.ofNat 64 a.state)).write64 (s0.sp - 24#64) (BitVec.ofNat 64 a.out)).read8
          (s0.sp - 40#64 + BitVec.ofNat 64 j) = s1.mem.read8 (s0.sp - 40#64 + BitVec.ofNat 64 j) := fun j hj => by
      rw [read8_write64_outside _ _ _ _ (fun k hk heq => by bv_omega),
        read8_write64_outside _ _ _ _ (fun k hk heq => by bv_omega)]
    unfold Arm64.Memory.read64; dsimp only
    rw [show s0.sp - 40#64 + 0#64 = s0.sp - 40#64 + BitVec.ofNat 64 0 from rfl,
      hsame 0 (by omega), hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
      hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
  have hs3_read_st : s3.mem.read64 (s0.sp - 32#64) = BitVec.ofNat 64 a.state := by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem]
    have hsame : ∀ j < 8,
        ((s1.mem.write64 (s0.sp - 32#64) (BitVec.ofNat 64 a.state)).write64 (s0.sp - 24#64) (BitVec.ofNat 64 a.out)).read8
          (s0.sp - 32#64 + BitVec.ofNat 64 j) =
        (s1.mem.write64 (s0.sp - 32#64) (BitVec.ofNat 64 a.state)).read8 (s0.sp - 32#64 + BitVec.ofNat 64 j) := fun j hj =>
      read8_write64_outside _ _ _ _ (fun k hk heq => by bv_omega)
    unfold Arm64.Memory.read64; dsimp only
    rw [show s0.sp - 32#64 + 0#64 = s0.sp - 32#64 + BitVec.ofNat 64 0 from rfl,
      hsame 0 (by omega), hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
      hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
    exact read64_write64 s1.mem (s0.sp - 32#64) (BitVec.ofNat 64 a.state)
  have hs3_read_out : s3.mem.read64 (s0.sp - 24#64) = BitVec.ofNat 64 a.out := by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem]
    exact read64_write64 _ (s0.sp - 24#64) (BitVec.ofNat 64 a.out)
  -- Step 3: i3 = add x1, sp, #32
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc]; have h := hfetchAt 3 (by omega) s3.mem hs3_load; simpa [hdec3] using h
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hs4_eq : s4 = (s3.writeReg64 (.gpr 1#5) (s0.sp - 16#64)).advancePC := by
    rw [hs4_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg,
      hs3_sp, bv_sub48_add_32]
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + 16#64 := by rw [hs4_eq]; simp [State.advancePC, State.writeReg64, hs3_pc]; bv_omega
  have hs4_sp : s4.sp = s0.sp - 48#64 := by rw [hs4_eq]; exact hs3_sp
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; rfl
  have hs4_x0 : s4.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
    rw [hs4_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s3 1#5 0#5 _ (by decide)).trans hs3_x0
  have hs4_x1 : s4.readReg64 (argReg 1) = s0.sp - 16#64 := by
    rw [hs4_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 1#5 (by decide) _
  have hs4_x29 : s4.readReg64 (argReg 29) = s0.sp - 48#64 := by
    rw [hs4_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s3 1#5 29#5 _ (by decide)).trans hs3_x29
  have hs4_regs : ∀ k, 18 ≤ k → k ≤ 28 → s4.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hs4_eq, readReg64_advancePC]
    have hne : BitVec.ofNat 5 k ≠ 1#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff s3 1#5 (BitVec.ofNat 5 k) _ hne).trans (hs3_regs k (Or.inl ⟨hk1, hk2⟩))
  -- Step 4: bl c0Base
  let i4 := Arm64.Instr.bl (((callImm (e.base + 16#64) c0Base).signExtend 64) <<< 2)
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hs4_pc, hs4_mem]; have h := hfetchAt 4 (by omega) s3.mem hs3_load; simpa [hdec4, i4] using h
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 30#5) (e.base + 20#64)).setPC c0Base := by
    rw [hs5_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i4]
    rw [hs4_pc, callReach_add hReach0, show e.base + 16#64 + 4#64 = e.base + 20#64 from by bv_omega]
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_pc : s5.pc = c0Base := by rw [hs5_eq]; rfl
  have hs5_sp : s5.sp = s0.sp - 48#64 := by rw [hs5_eq]; exact hs4_sp
  have hs5_mem : s5.mem = s3.mem := by rw [hs5_eq]; exact hs4_mem
  have hs5_x0 : s5.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
    rw [hs5_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff s4 30#5 0#5 _ (by decide)).trans hs4_x0
  have hs5_x1 : s5.readReg64 (argReg 1) = s0.sp - 16#64 := by
    rw [hs5_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff s4 30#5 1#5 _ (by decide)).trans hs4_x1
  have hs5_x29 : s5.readReg64 (argReg 29) = s0.sp - 48#64 := by
    rw [hs5_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff s4 30#5 29#5 _ (by decide)).trans hs4_x29
  have hs5_x30 : s5.readReg64 (argReg 30) = e.base + 20#64 := by
    rw [hs5_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
  have hs5_regs : ∀ k, 18 ≤ k → k ≤ 28 → s5.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hs5_eq, readReg64_setPC]
    have hne : BitVec.ofNat 5 k ≠ 30#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff s4 30#5 (BitVec.ofNat 5 k) _ hne).trans (hs4_regs k hk1 hk2)
  exact ⟨c0Base, c1Base, c2Base, c3Base, s1, s2, s3, s4, s5,
    hText, hOff, hMkEv, hProg, hReach0, hReach1, hReach2, hReach3,
    hName0, hName1, hName2, hName3, hc0NoStk, hc1NoStk, hc2NoStk, hc3NoStk,
    hrun0, hs1_def, hs2_def, hs3_def, hs4_def, hs5_def, hf0, hf1, hf2, hf3, hf4,
    hs1_run, hs2_run, hs3_run, hs4_run, hs5_run,
    hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs4_pc, hs5_pc,
    hs5_x0, hs5_x1, hs5_x29, hs5_x30, hs5_regs,
    hs5_mem ▸ hs3_perm, hs5_mem ▸ hs3_lazy, hs5_mem ▸ hs3_rx,
    hs5_mem ▸ hs3_load, hs5_mem ▸ hs3_c0, hs5_mem ▸ hs3_c1, hs5_mem ▸ hs3_c2, hs5_mem ▸ hs3_c3,
    hs5_mem ▸ hs3_out, hs5_mem ▸ hs3_read29, hs5_mem ▸ hs3_read30, hs5_mem ▸ hs3_read_st, hs5_mem ▸ hs3_read_out⟩

private def midTailIdx : Preset → Nat
  | .mainnet => 10
  | .minimal => 8

private def midTailOff : Preset → BitVec 64
  | .mainnet => 40#64
  | .minimal => 32#64

set_option maxHeartbeats 400000 in
private theorem caller_shared_after_c0 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c0Base : BitVec 64)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hent : spec.entry m a)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base))
    (fc0 : Arm64.State)
    (hfc0_run : fc0.status = .Running)
    (hfc0_pc : fc0.pc = e.base + 20#64)
    (hfc0_sp : fc0.sp = e.state.sp - 48#64)
    (hfc0_perm : ∀ q, fc0.mem.perm q = e.state.mem.perm q)
    (hfc0_lazy : ∀ q, e.state.mem.isLazyFree q = false → fc0.mem.isLazyFree q = false)
    (hfc0_load : (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base)).CodeLoaded fc0.mem)
    (hfc0_read_st : fc0.mem.read64 (e.state.sp - 32#64) = BitVec.ofNat 64 a.state)
    (hfc0_read_out : fc0.mem.read64 (e.state.sp - 24#64) = BitVec.ofNat 64 a.out)
    (hfc0_read_prev : fc0.mem.read64 (e.state.sp - 16#64) = BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state))
    (hfc0_fin_read : ∀ j < 8, fc0.mem.read8 (addr (a.state + finalizedCheckpointEpochOffset a.preset + j)) =
      m (addr (a.state + finalizedCheckpointEpochOffset a.preset + j)))
    (hfc0_cs : ∀ k, (18 ≤ k ∧ k ≤ 29) → fc0.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 48#64 else e.state.readReg64 (argReg k)) :
    ∃ s6 s7 : Arm64.State,
      s6 = e.prog.evalInst i5 fc0 ∧
      s7 = e.prog.evalInst i6 s6 ∧
      e.prog.fetchMem fc0.mem fc0.pc = some i5 ∧
      e.prog.fetchMem s6.mem s6.pc = some i6 ∧
      s6.status = .Running ∧ s7.status = .Running ∧
      s6.sp = e.state.sp - 48#64 ∧ s7.sp = e.state.sp - 48#64 ∧
      s7.pc = e.base + 28#64 ∧
      s7.mem = fc0.mem ∧
      s7.readReg64 (argReg 0) = BitVec.ofNat 64 a.state ∧
      s7.readReg64 (argReg 1) = BitVec.ofNat 64 a.out ∧
      s7.readReg64 (argReg 2) = BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state) ∧
      (∀ k, 18 ≤ k → k ≤ 29 → s7.readReg64 (argReg k) =
        if k = 29 then e.state.sp - 48#64 else e.state.readReg64 (argReg k)) ∧
      s7.mem.canRead (addr (a.state + finalizedCheckpointEpochOffset a.preset)) 8 = true ∧
      s7.mem.read64 (addr (a.state + finalizedCheckpointEpochOffset a.preset)) =
        BitVec.ofNat 64 (finalizedEpoch a.preset m a.state) := by
  have hsp16 : e.state.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 112 := by
    have := hadm.stackBytes; simp [spec] at this; exact this
  have hsp112 : 112 ≤ e.state.sp.toNat := by
    have := hadm.stackRoom; simp [spec] at this; exact this
  have hstackIn : ∀ (off : Nat) (hge : 8 ≤ off) (hle : off ≤ 112) (j : Nat) (hj : j < 8),
      Contract.stack e (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off hge hle j hj
    unfold Contract.stack; rw [hsb]
    exact bv_sub_off_add_lt e.state.sp off j ⟨hge, hle⟩ (by omega) hsp112
  have hfetchAt : ∀ (k : Nat) (hk : k < (linkedArr a.preset e.base c0Base).size),
      e.prog.fetchMem fc0.mem (e.base + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode (linkedArr a.preset e.base c0Base)[k]! := by
    intro k hk; rw [hProg]
    have hfc0_load' : (Arm64.Program.ofWords e.base (linkedArr a.preset e.base c0Base).toList).CodeLoaded fc0.mem := by
      simpa [linkedWords] using hfc0_load
    have h := fetch_word_at e.base (linkedArr a.preset e.base c0Base) fc0.mem hfc0_load' ⟨k, hk⟩
    simpa [linkedWords, getElem!_pos (linkedArr a.preset e.base c0Base) k hk] using h
  have hsz_ge8 : 8 ≤ (linkedArr a.preset e.base c0Base).size := by
    cases a.preset <;> simp [linkedArr_size]
  have hdec5 : Arm64.decode (linkedArr a.preset e.base c0Base)[5]! = some i5 := by
    cases a.preset <;> first | exact dec_w0_5 | exact dec_w1_5
  have hdec6 : Arm64.decode (linkedArr a.preset e.base c0Base)[6]! = some i6 := by
    cases a.preset <;> first | exact dec_w0_6 | exact dec_w1_6
  have hf5 : e.prog.fetchMem fc0.mem fc0.pc = some i5 := by
    rw [hfc0_pc]; have h := hfetchAt 5 (by omega); simpa [hdec5] using h
  have hspAligned5 : checkAddrSPAligned fc0 (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hfc0_sp]; exact sp_sub48_aligned16 e.state.sp hsp16 (by omega)
  have hcr5A : fc0.mem.canRead (e.state.sp - 32#64) 8 = true := by
    apply canRead_of_perm_mono hfc0_perm hfc0_lazy
    exact canRead8_of_canRead1 e.state.mem _ fun j hj => (hadm.stackPerm _ (hstackIn 32 (by omega) (by omega) j hj)).1
  have hcr5B : fc0.mem.canRead (e.state.sp - 24#64) 8 = true := by
    apply canRead_of_perm_mono hfc0_perm hfc0_lazy
    exact canRead8_of_canRead1 e.state.mem _ fun j hj => (hadm.stackPerm _ (hstackIn 24 (by omega) (by omega) j hj)).1
  let s6 := e.prog.evalInst i5 fc0
  have hs6_eq : s6 = ((fc0.writeReg64 (.gpr 0#5) (BitVec.ofNat 64 a.state)).writeReg64
      (.gpr 1#5) (BitVec.ofNat 64 a.out)).advancePC := by
    dsimp only [s6, Arm64.Program.evalInst, execInstWithSvc, i5, execLdp, MemWidth.bytes]
    have hea : evalAddrMode fc0 (.Offset .sp 16#64) = (e.state.sp - 32#64, none) := by
      simp [evalAddrMode, State.readReg64, hfc0_sp, bv_sub48_add_16]
    rw [hea]; dsimp only
    rw [ite_eq_right (fun h => by simp [hspAligned5] at h)]
    have hcr5_both : (fc0.mem.canRead (e.state.sp - 32#64) 8 && fc0.mem.canRead (e.state.sp - 32#64 + 8#64) 8) = true := by
      rw [show e.state.sp - 32#64 + 8#64 = e.state.sp - 24#64 from by bv_omega, hcr5A, hcr5B]; rfl
    rw [ite_eq_right (fun h => by simp [hcr5_both] at h)]
    change ((fc0.writeReg64 (.gpr 0#5) (fc0.mem.read64 (e.state.sp - 32#64))).writeReg64 (.gpr 1#5)
      (fc0.mem.read64 (e.state.sp - 32#64 + 8#64))).advancePC = _
    rw [show e.state.sp - 32#64 + 8#64 = e.state.sp - 24#64 from by bv_omega, hfc0_read_st, hfc0_read_out]
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hfc0_run
  have hs6_pc : s6.pc = e.base + 24#64 := by rw [hs6_eq]; simp [State.advancePC, State.writeReg64, hfc0_pc]; bv_omega
  have hs6_sp : s6.sp = e.state.sp - 48#64 := by rw [hs6_eq]; exact hfc0_sp
  have hs6_mem : s6.mem = fc0.mem := by rw [hs6_eq]; rfl
  have hs6_x0 : s6.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
    rw [hs6_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide)).trans (writeReg64_readReg64_same _ 0#5 (by decide) _)
  have hs6_x1 : s6.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
    rw [hs6_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 1#5 (by decide) _
  have hs6_cs : ∀ k, 18 ≤ k → k ≤ 29 → s6.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 48#64 else e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hs6_eq, readReg64_advancePC]
    have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    change ((fc0.writeReg64 (.gpr 0#5) (BitVec.ofNat 64 a.state)).writeReg64 (.gpr 1#5) (BitVec.ofNat 64 a.out)).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [writeReg64_readReg64_diff _ 1#5 _ _ hne1, writeReg64_readReg64_diff _ 0#5 _ _ hne0]
    exact hfc0_cs k ⟨hk1, hk2⟩
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hs6_pc, hs6_mem]; have h := hfetchAt 6 (by omega); simpa [hdec6] using h
  have hspAligned6 : checkAddrSPAligned s6 (.Offset .sp 32#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs6_sp]; exact sp_sub48_aligned16 e.state.sp hsp16 (by omega)
  have hcr6 : s6.mem.canRead (e.state.sp - 16#64) 8 = true := by
    rw [hs6_mem]; apply canRead_of_perm_mono hfc0_perm hfc0_lazy
    exact canRead8_of_canRead1 e.state.mem _ fun j hj => (hadm.stackPerm _ (hstackIn 16 (by omega) (by omega) j hj)).1
  let s7 := e.prog.evalInst i6 s6
  have hs7_eq : s7 = (s6.writeReg64 (.gpr 2#5) (BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state))).advancePC := by
    dsimp only [s7, Arm64.Program.evalInst, execInstWithSvc, i6, execLdr, MemWidth.bytes]
    have hea : evalAddrMode s6 (.Offset .sp 32#64) = (e.state.sp - 16#64, none) := by
      simp [evalAddrMode, State.readReg64, hs6_sp, bv_sub48_add_32]
    rw [hea]; dsimp only
    rw [ite_eq_right (fun h => by simp [hspAligned6] at h),
      ite_eq_right (fun h => by simp [hcr6] at h)]
    change (s6.writeReg64 (.gpr 2#5) (s6.mem.read64 (e.state.sp - 16#64))).advancePC = _
    rw [hs6_mem, hfc0_read_prev]
  have hs7_run : s7.status = .Running := by rw [hs7_eq]; exact hs6_run
  have hs7_pc : s7.pc = e.base + 28#64 := by rw [hs7_eq]; simp [State.advancePC, State.writeReg64, hs6_pc]; bv_omega
  have hs7_sp : s7.sp = e.state.sp - 48#64 := by rw [hs7_eq]; exact hs6_sp
  have hs7_mem : s7.mem = fc0.mem := by rw [hs7_eq]; exact hs6_mem
  have hs7_x0 : s7.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
    rw [hs7_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s6 2#5 0#5 _ (by decide)).trans hs6_x0
  have hs7_x1 : s7.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
    rw [hs7_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s6 2#5 1#5 _ (by decide)).trans hs6_x1
  have hs7_x2 : s7.readReg64 (argReg 2) = BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state) := by
    rw [hs7_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 2#5 (by decide) _
  have hs7_cs : ∀ k, 18 ≤ k → k ≤ 29 → s7.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 48#64 else e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hs7_eq, readReg64_advancePC]
    have hne : BitVec.ofNat 5 k ≠ 2#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff s6 2#5 _ _ hne).trans (hs6_cs k hk1 hk2)
  have hst_fit : Fits a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) := hent.2.1
  have hfin_off_bound : finalizedCheckpointEpochOffset a.preset + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have hfin_fit : a.state + finalizedCheckpointEpochOffset a.preset + 8 ≤ 2 ^ 64 := by
    unfold Fits at hst_fit; omega
  have hfin_cr : s7.mem.canRead (addr (a.state + finalizedCheckpointEpochOffset a.preset)) 8 = true := by
    rw [hs7_mem]; apply canRead_of_perm_mono hfc0_perm hfc0_lazy
    apply canRead8_of_canRead1 e.state.mem
    intro j hj
    apply hadm.readPerm
    change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
    rw [addr_add_toNat_eq (a.state + finalizedCheckpointEpochOffset a.preset) j (by omega)]
    unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hfin_val : s7.mem.read64 (addr (a.state + finalizedCheckpointEpochOffset a.preset)) =
      BitVec.ofNat 64 (finalizedEpoch a.preset m a.state) := by
    have hmem_m : ∀ j < 8, s7.mem.read8 (addr (a.state + finalizedCheckpointEpochOffset a.preset) + BitVec.ofNat 64 j) =
        m (addr (a.state + finalizedCheckpointEpochOffset a.preset + j)) := fun j hj => by
      rw [hs7_mem, addr_add_toNat_eq (a.state + finalizedCheckpointEpochOffset a.preset) j (by omega)]
      exact hfc0_fin_read j hj
    have htoNat : (s7.mem.read64 (addr (a.state + finalizedCheckpointEpochOffset a.preset))).toNat =
        finalizedEpoch a.preset m a.state := by
      have hread_eq := Mem.read64_toNat_eq_u64At s7.mem (fun p => s7.mem.read8 p) (fun _ => rfl)
        (a.state + finalizedCheckpointEpochOffset a.preset)
      rw [hread_eq]
      change u64At (fun p => s7.mem.read8 p) (a.state + finalizedCheckpointEpochOffset a.preset) =
        u64At m (a.state + finalizedCheckpointEpochOffset a.preset)
      unfold u64At
      exact readLE_eq_of_within _ m _ 8 (by omega) fun j hj => by
        have hadd := addr_add_toNat_eq (a.state + finalizedCheckpointEpochOffset a.preset) j (by omega)
        change s7.mem.read8 (BitVec.ofNat 64 (a.state + finalizedCheckpointEpochOffset a.preset + j)) = _
        rw [← hadd]
        exact hmem_m j hj
    apply BitVec.eq_of_toNat_eq
    rw [htoNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (finalizedEpoch_lt a.preset m a.state)]
  exact ⟨s6, s7, rfl, rfl, hf5, hf6, hs6_run, hs7_run, hs6_sp, hs7_sp, hs7_pc, hs7_mem,
    hs7_x0, hs7_x1, hs7_x2, hs7_cs, hfin_cr, hfin_val⟩

set_option maxHeartbeats 400000 in
private theorem caller_tail (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c0Base : BitVec 64)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hent : spec.entry m a)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base))
    (sTail : Arm64.State)
    (hsT_run : sTail.status = .Running)
    (hsT_pc : sTail.pc = e.base + midTailOff a.preset)
    (hsT_sp : sTail.sp = e.state.sp - 48#64)
    (hsT_perm : ∀ q, sTail.mem.perm q = e.state.mem.perm q)
    (hsT_lazy : ∀ q, e.state.mem.isLazyFree q = false → sTail.mem.isLazyFree q = false)
    (hsT_load : (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base)).CodeLoaded sTail.mem)
    (hsT_x1 : sTail.readReg64 (argReg 1) = BitVec.ofNat 64 a.out)
    (hsT_x2 : sTail.readReg64 (argReg 2) = BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state))
    (hsT_x3 : sTail.readReg64 (argReg 3) = BitVec.ofNat 64 (finalizedEpoch a.preset m a.state))
    (hsT_read29 : sTail.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29))
    (hsT_read30 : sTail.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 30))
    (hsT_cs : ∀ k, 18 ≤ k → k ≤ 29 → sTail.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 48#64 else e.state.readReg64 (argReg k)) :
    ∃ sT1 sT2 sT3 sT4 sFinal : Arm64.State,
      sT1 = e.prog.evalInst iTail0 sTail ∧
      sT2 = e.prog.evalInst iTail1 sT1 ∧
      sT3 = e.prog.evalInst iTail2 sT2 ∧
      sT4 = e.prog.evalInst iTail3 sT3 ∧
      sFinal = e.prog.evalInst iTail4 sT4 ∧
      e.prog.fetchMem sTail.mem sTail.pc = some iTail0 ∧
      e.prog.fetchMem sT1.mem sT1.pc = some iTail1 ∧
      e.prog.fetchMem sT2.mem sT2.pc = some iTail2 ∧
      e.prog.fetchMem sT3.mem sT3.pc = some iTail3 ∧
      e.prog.fetchMem sT4.mem sT4.pc = some iTail4 ∧
      sT1.status = .Running ∧ sT2.status = .Running ∧ sT3.status = .Running ∧ sT4.status = .Running ∧ sFinal.status = .Running ∧
      sT1.sp = e.state.sp - 48#64 ∧ sT2.sp = e.state.sp - 48#64 ∧ sT3.sp = e.state.sp - 48#64 ∧
      sT4.sp = e.state.sp ∧ sFinal.sp = e.state.sp ∧
      sFinal.pc = e.state.readReg64 (argReg 30) ∧
      sFinal.readReg64 (argReg 0) = 0#64 ∧
      (∀ k, 19 ≤ k → k ≤ 29 → sFinal.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      sFinal.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      (∀ q, ¬Within a.out 8 q → sFinal.mem.read8 q = sTail.mem.read8 q) ∧
      sFinal.mem.read64 (addr a.out) =
        BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state) := by
  have hsp16 : e.state.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 112 := by
    have := hadm.stackBytes; simp [spec] at this; exact this
  have hsp112 : 112 ≤ e.state.sp.toNat := by
    have := hadm.stackRoom; simp [spec] at this; exact this
  have hstackIn : ∀ (off : Nat) (hge : 8 ≤ off) (hle : off ≤ 112) (j : Nat) (hj : j < 8),
      Contract.stack e (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off hge hle j hj
    unfold Contract.stack; rw [hsb]
    exact bv_sub_off_add_lt e.state.sp off j ⟨hge, hle⟩ (by omega) hsp112
  have hfetchTail : ∀ (k : Nat) (hk : k < 5) (m' : Arm64.Memory),
      (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base)).CodeLoaded m' →
      e.prog.fetchMem m' (e.base + midTailOff a.preset + BitVec.ofNat 64 (4 * k)) =
        match k with
        | 0 => some iTail0
        | 1 => some iTail1
        | 2 => some iTail2
        | 3 => some iTail3
        | _ => some iTail4 := by
    intro k hk m' hm'
    rw [hProg]
    cases hp : a.preset
    · rw [hp] at hm'
      have hidx : midTailIdx .mainnet + k < (linkedArr .mainnet e.base c0Base).size := by
        rw [linkedArr_size]; simp [midTailIdx]; omega
      have hm'' : (Arm64.Program.ofWords e.base (linkedArr .mainnet e.base c0Base).toList).CodeLoaded m' := by
        simpa [linkedWords] using hm'
      have h := fetch_word_at e.base (linkedArr .mainnet e.base c0Base) m' hm'' ⟨midTailIdx .mainnet + k, hidx⟩
      have hadd : e.base + BitVec.ofNat 64 (4 * (midTailIdx .mainnet + k)) =
          e.base + midTailOff .mainnet + BitVec.ofNat 64 (4 * k) := by
        simp [midTailIdx, midTailOff]; bv_omega
      rw [hadd] at h
      rw [show linkedWords .mainnet e.base c0Base = (linkedArr .mainnet e.base c0Base).toList from rfl, h,
        ← getElem!_pos (linkedArr .mainnet e.base c0Base) (midTailIdx .mainnet + k) hidx,
        show midTailIdx .mainnet = 10 from rfl, linkedArr_mainnet_get e.base c0Base k hk]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
        first | exact dec_w0_10 | exact dec_w0_11 | exact dec_w0_12 | exact dec_w0_13 | exact dec_w0_14
    · rw [hp] at hm'
      have hidx : midTailIdx .minimal + k < (linkedArr .minimal e.base c0Base).size := by
        rw [linkedArr_size]; simp [midTailIdx]; omega
      have hm'' : (Arm64.Program.ofWords e.base (linkedArr .minimal e.base c0Base).toList).CodeLoaded m' := by
        simpa [linkedWords] using hm'
      have h := fetch_word_at e.base (linkedArr .minimal e.base c0Base) m' hm'' ⟨midTailIdx .minimal + k, hidx⟩
      have hadd : e.base + BitVec.ofNat 64 (4 * (midTailIdx .minimal + k)) =
          e.base + midTailOff .minimal + BitVec.ofNat 64 (4 * k) := by
        simp [midTailIdx, midTailOff]; bv_omega
      rw [hadd] at h
      rw [show linkedWords .minimal e.base c0Base = (linkedArr .minimal e.base c0Base).toList from rfl, h,
        ← getElem!_pos (linkedArr .minimal e.base c0Base) (midTailIdx .minimal + k) hidx,
        show midTailIdx .minimal = 8 from rfl, linkedArr_minimal_get e.base c0Base k hk]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
        first | exact dec_w1_8 | exact dec_w1_9 | exact dec_w1_10 | exact dec_w1_11 | exact dec_w1_12
  have hfT0 : e.prog.fetchMem sTail.mem sTail.pc = some iTail0 := by
    rw [hsT_pc]; simpa using hfetchTail 0 (by omega) sTail.mem hsT_load
  have hprev_lt : GetPreviousEpoch.ref a.preset m a.state < 2 ^ 64 :=
    GetPreviousEpoch.ref_lt a.preset m a.state
  have hfin_le : finalizedEpoch a.preset m a.state ≤ GetPreviousEpoch.ref a.preset m a.state := hent.2.2.2.2.2
  let sT1 := e.prog.evalInst iTail0 sTail
  have hsT1_eq : sT1 = (sTail.writeReg64 (.gpr 2#5)
      (BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state))).advancePC := by
    dsimp only [sT1, Arm64.Program.evalInst, execInstWithSvc, iTail0, execAddSubShift, evalAddSub]
    simp only [Bool.false_eq_true, ↓reduceIte, shiftVal, shift64]
    rw [show sTail.readReg .W64 (.gpr 3#5) <<< (0 % 64) = sTail.readReg64 (.gpr 3#5) from by
      simp [State.readReg, BitVec.shiftLeft_zero]]
    change (sTail.writeReg64 (.gpr 2#5) (AddWithCarry64 (sTail.readReg64 (.gpr 2#5)) (~~~(sTail.readReg64 (.gpr 3#5))) true).1).advancePC = _
    rw [addWithCarry64_not_true, show sTail.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state) from hsT_x2,
      show sTail.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (finalizedEpoch a.preset m a.state) from hsT_x3,
      u64_sub_eq_ofNat _ _ hprev_lt hfin_le]
  have hsT1_run : sT1.status = .Running := by rw [hsT1_eq]; exact hsT_run
  have hsT1_pc : sT1.pc = e.base + midTailOff a.preset + 4#64 := by
    rw [hsT1_eq]; simp [State.advancePC, State.writeReg64, hsT_pc]
  have hsT1_sp : sT1.sp = e.state.sp - 48#64 := by rw [hsT1_eq]; exact hsT_sp
  have hsT1_mem : sT1.mem = sTail.mem := by rw [hsT1_eq]; rfl
  have hsT1_x1 : sT1.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
    rw [hsT1_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff sTail 2#5 1#5 _ (by decide)).trans hsT_x1
  have hsT1_x2 : sT1.readReg64 (argReg 2) =
      BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state) := by
    rw [hsT1_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 2#5 (by decide) _
  have hsT1_cs : ∀ k, 18 ≤ k → k ≤ 29 → sT1.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 48#64 else e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hsT1_eq, readReg64_advancePC]
    have hne : BitVec.ofNat 5 k ≠ 2#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff sTail 2#5 _ _ hne).trans (hsT_cs k hk1 hk2)
  have hfT1 : e.prog.fetchMem sT1.mem sT1.pc = some iTail1 := by
    rw [hsT1_pc, hsT1_mem]; simpa using hfetchTail 1 (by omega) sTail.mem hsT_load
  have hcwOut : sT1.mem.canWrite (addr a.out) 8 = true := by
    rw [hsT1_mem, canWrite_of_perm_eq hsT_perm]
    apply canWrite8_of_canWrite1 e.state.mem
    intro j hj
    apply (hadm.writePerm _ _).2
    change Within a.out 8 _
    have hout_fit : Fits a.out 8 := hent.2.2.2.1
    rw [addr_add_toNat_eq a.out j (by unfold Fits at hout_fit; omega)]
    unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega
  let sT2 := e.prog.evalInst iTail1 sT1
  have hsT2_eq : sT2 = (sT1.setMem (sTail.mem.write64 (addr a.out)
      (BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state)))).advancePC := by
    dsimp only [sT2, Arm64.Program.evalInst, execInstWithSvc, iTail1, execStr, MemWidth.bytes]
    have hea : evalAddrMode sT1 (.Offset (.gpr 1#5) 0#64) = (addr a.out, none) := by
      rw [show evalAddrMode sT1 (.Offset (.gpr 1#5) 0#64) = (sT1.readReg64 (.gpr 1#5) + 0#64, none) from rfl,
        show sT1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out from hsT1_x1, BitVec.add_zero]
    rw [hea]; dsimp only
    rw [ite_eq_right (fun h => by simp [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned] at h),
      ite_eq_right (fun h => by simp [hcwOut] at h),
      show sT1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state) from hsT1_x2,
      hsT1_mem]
    rfl
  have hsT2_run : sT2.status = .Running := by rw [hsT2_eq]; exact hsT1_run
  have hsT2_pc : sT2.pc = e.base + midTailOff a.preset + 8#64 := by
    rw [hsT2_eq]; simp [State.advancePC, State.setMem, hsT1_pc]; bv_omega
  have hsT2_sp : sT2.sp = e.state.sp - 48#64 := by rw [hsT2_eq]; exact hsT1_sp
  have hsT2_perm : ∀ q, sT2.mem.perm q = e.state.mem.perm q := fun q => by
    rw [hsT2_eq]; simp only [State.advancePC, State.setMem]; exact (perm_write64 _ _ q _).trans (hsT_perm q)
  have hsT2_lazy : ∀ q, e.state.mem.isLazyFree q = false → sT2.mem.isLazyFree q = false := fun q hq => by
    rw [hsT2_eq]; simp only [State.advancePC, State.setMem]; exact isLazyFree_write64_false _ _ _ _ (hsT_lazy q hq)
  have hsT2_load : (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base)).CodeLoaded sT2.mem := by
    rw [hsT2_eq]; simp only [State.advancePC, State.setMem]
    exact codeLoaded_write64_of_canWrite _ _ _ _ hsT_load (hsT1_mem ▸ hcwOut)
  have hsT2_cs : ∀ k, 18 ≤ k → k ≤ 29 → sT2.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 48#64 else e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hsT2_eq]; exact hsT1_cs k hk1 hk2
  have hsT2_out_eq : ∀ q, ¬Within a.out 8 q → sT2.mem.read8 q = sTail.mem.read8 q := fun q hnw => by
    rw [hsT2_eq]; simp only [State.advancePC, State.setMem]
    apply read8_write64_outside
    intro j hj heq
    apply hnw; rw [heq]
    have hout_fit : Fits a.out 8 := hent.2.2.2.1
    rw [show (addr a.out : BitVec 64) = BitVec.ofNat 64 a.out from rfl, addr_add_toNat_eq a.out j (by unfold Fits at hout_fit; omega)]
    unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega
  have hsT2_out_val : sT2.mem.read64 (addr a.out) =
      BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state) := by
    rw [hsT2_eq]; simp only [State.advancePC, State.setMem]; exact read64_write64 _ _ _
  have hsT2_read29 : sT2.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29) := by
    have hdisj : ∀ j < 8, ¬Within a.out 8 (e.state.sp - 48#64 + BitVec.ofNat 64 j) := fun j hj hw =>
      (hadm.stackApart _ (hstackIn 48 (by omega) (by omega) j hj)).2.2 hw
    rw [← hsT_read29]; unfold Arm64.Memory.read64; dsimp only
    rw [show e.state.sp - 48#64 + 0#64 = e.state.sp - 48#64 + BitVec.ofNat 64 0 from rfl,
      hsT2_out_eq _ (hdisj 0 (by omega)), hsT2_out_eq _ (hdisj 1 (by omega)),
      hsT2_out_eq _ (hdisj 2 (by omega)), hsT2_out_eq _ (hdisj 3 (by omega)),
      hsT2_out_eq _ (hdisj 4 (by omega)), hsT2_out_eq _ (hdisj 5 (by omega)),
      hsT2_out_eq _ (hdisj 6 (by omega)), hsT2_out_eq _ (hdisj 7 (by omega))]
  have hsT2_read30 : sT2.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 30) := by
    have hdisj : ∀ j < 8, ¬Within a.out 8 (e.state.sp - 40#64 + BitVec.ofNat 64 j) := fun j hj hw =>
      (hadm.stackApart _ (hstackIn 40 (by omega) (by omega) j hj)).2.2 hw
    rw [← hsT_read30]; unfold Arm64.Memory.read64; dsimp only
    rw [show e.state.sp - 40#64 + 0#64 = e.state.sp - 40#64 + BitVec.ofNat 64 0 from rfl,
      hsT2_out_eq _ (hdisj 0 (by omega)), hsT2_out_eq _ (hdisj 1 (by omega)),
      hsT2_out_eq _ (hdisj 2 (by omega)), hsT2_out_eq _ (hdisj 3 (by omega)),
      hsT2_out_eq _ (hdisj 4 (by omega)), hsT2_out_eq _ (hdisj 5 (by omega)),
      hsT2_out_eq _ (hdisj 6 (by omega)), hsT2_out_eq _ (hdisj 7 (by omega))]
  have hfT2 : e.prog.fetchMem sT2.mem sT2.pc = some iTail2 := by
    rw [hsT2_pc]; simpa using hfetchTail 2 (by omega) sT2.mem hsT2_load
  let sT3 := e.prog.evalInst iTail2 sT2
  have hsT3_eq : sT3 = (sT2.writeReg64 (.gpr 0#5) 0#64).advancePC := rfl
  have hsT3_run : sT3.status = .Running := by rw [hsT3_eq]; exact hsT2_run
  have hsT3_pc : sT3.pc = e.base + midTailOff a.preset + 12#64 := by
    rw [hsT3_eq]; simp [State.advancePC, State.writeReg64, hsT2_pc]; bv_omega
  have hsT3_sp : sT3.sp = e.state.sp - 48#64 := by rw [hsT3_eq]; exact hsT2_sp
  have hsT3_mem : sT3.mem = sT2.mem := by rw [hsT3_eq]; rfl
  have hsT3_x0 : sT3.readReg64 (argReg 0) = 0#64 := by
    rw [hsT3_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 0#5 (by decide) _
  have hsT3_cs : ∀ k, 18 ≤ k → k ≤ 28 → sT3.readReg64 (argReg k) = e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hsT3_eq, readReg64_advancePC, show argReg k = .gpr (BitVec.ofNat 5 k) from rfl]
    have hne : BitVec.ofNat 5 k ≠ 0#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    rw [writeReg64_readReg64_diff sT2 0#5 (BitVec.ofNat 5 k) _ hne, ← show argReg k = .gpr (BitVec.ofNat 5 k) from rfl]
    have h := hsT2_cs k hk1 (by omega)
    simp only [show k ≠ 29 from by omega, ite_false] at h; exact h
  have hfT3 : e.prog.fetchMem sT3.mem sT3.pc = some iTail3 := by
    rw [hsT3_pc, hsT3_mem]; simpa using hfetchTail 3 (by omega) sT2.mem hsT2_load
  have hspAlignedT3 : checkAddrSPAligned sT3 (.PostIndex .sp 48#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hsT3_sp]; exact sp_sub48_aligned16 e.state.sp hsp16 (by omega)
  have hcrT3A : sT3.mem.canRead (e.state.sp - 48#64) 8 = true := by
    rw [hsT3_mem]; apply canRead_of_perm_mono hsT2_perm hsT2_lazy
    exact canRead8_of_canRead1 e.state.mem _ fun j hj => (hadm.stackPerm _ (hstackIn 48 (by omega) (by omega) j hj)).1
  have hcrT3B : sT3.mem.canRead (e.state.sp - 40#64) 8 = true := by
    rw [hsT3_mem]; apply canRead_of_perm_mono hsT2_perm hsT2_lazy
    exact canRead8_of_canRead1 e.state.mem _ fun j hj => (hadm.stackPerm _ (hstackIn 40 (by omega) (by omega) j hj)).1
  let sT4 := e.prog.evalInst iTail3 sT3
  have hsT4_eq : sT4 = (((sT3.writeReg64 .sp e.state.sp).writeReg64 (.gpr 29#5) (e.state.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (e.state.readReg64 (argReg 30))).advancePC := by
    dsimp only [sT4, Arm64.Program.evalInst, execInstWithSvc, iTail3, execLdp, MemWidth.bytes]
    have hea : evalAddrMode sT3 (.PostIndex .sp 48#64) = (e.state.sp - 48#64, some (.sp, e.state.sp)) := by
      simp [evalAddrMode, State.readReg64, hsT3_sp, bv_sub48_add_48]
    rw [hea]; dsimp only
    rw [ite_eq_right (fun h => by simp [hspAlignedT3] at h)]
    have hcr_both : (sT3.mem.canRead (e.state.sp - 48#64) 8 && sT3.mem.canRead (e.state.sp - 48#64 + 8#64) 8) = true := by
      rw [bv_sub48_add_8, hcrT3A, hcrT3B]; rfl
    rw [ite_eq_right (fun h => by simp [hcr_both] at h)]
    change (((sT3.writeReg64 .sp e.state.sp).writeReg64 (.gpr 29#5) (sT3.mem.read64 (e.state.sp - 48#64))).writeReg64 (.gpr 30#5)
      (sT3.mem.read64 (e.state.sp - 48#64 + 8#64))).advancePC = _
    rw [bv_sub48_add_8, hsT3_mem, hsT2_read29, hsT2_read30]
  have hsT4_run : sT4.status = .Running := by rw [hsT4_eq]; exact hsT3_run
  have hsT4_pc : sT4.pc = e.base + midTailOff a.preset + 16#64 := by
    rw [hsT4_eq]; simp [State.advancePC, State.writeReg64, hsT3_pc]; bv_omega
  have hsT4_sp : sT4.sp = e.state.sp := by rw [hsT4_eq]; rfl
  have hsT4_mem : sT4.mem = sT2.mem := by rw [hsT4_eq]; exact hsT3_mem
  have hsT4_x0 : sT4.readReg64 (argReg 0) = 0#64 := by
    rw [hsT4_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide)).trans
      ((writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)).trans hsT3_x0)
  have hsT4_x29 : sT4.readReg64 (argReg 29) = e.state.readReg64 (argReg 29) := by
    rw [hsT4_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide)).trans (writeReg64_readReg64_same _ 29#5 (by decide) _)
  have hsT4_x30 : sT4.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
    rw [hsT4_eq, readReg64_advancePC]
    exact writeReg64_readReg64_same _ 30#5 (by decide) _
  have hsT4_cs18 : ∀ k, 18 ≤ k → k ≤ 28 → sT4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hsT4_eq, readReg64_advancePC]
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    rw [show argReg k = .gpr (BitVec.ofNat 5 k) from rfl, writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30,
      writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29]
    exact hsT3_cs k hk1 hk2
  have hfT4 : e.prog.fetchMem sT4.mem sT4.pc = some iTail4 := by
    rw [hsT4_pc, hsT4_mem]; exact hfetchTail 4 (by omega) sT2.mem hsT2_load
  let sFinal := e.prog.evalInst iTail4 sT4
  have hsF_eq : sFinal = sT4.setPC (e.state.readReg64 (argReg 30)) := by
    dsimp only [sFinal, Arm64.Program.evalInst, execInstWithSvc, iTail4]
    rw [← show argReg 30 = .gpr 30#5 from rfl, hsT4_x30]
  refine ⟨sT1, sT2, sT3, sT4, sFinal, rfl, rfl, rfl, rfl, rfl, hfT0, hfT1, hfT2, hfT3, hfT4,
    hsT1_run, hsT2_run, hsT3_run, hsT4_run, (by rw [hsF_eq]; exact hsT4_run),
    hsT1_sp, hsT2_sp, hsT3_sp, hsT4_sp, (by rw [hsF_eq]; exact hsT4_sp), (by rw [hsF_eq]; rfl),
    (by rw [hsF_eq, readReg64_setPC]; exact hsT4_x0),
    (fun k hk1 hk2 => by
      rw [hsF_eq, readReg64_setPC]
      by_cases hk29 : k = 29
      · subst hk29; exact hsT4_x29
      · exact hsT4_cs18 k (by omega) (by omega)),
    (by rw [hsF_eq, readReg64_setPC]; exact hsT4_cs18 18 (by omega) (by omega)),
    (fun q hq => by rw [hsF_eq]; dsimp only [State.setPC]; rw [hsT4_mem]; exact hsT2_out_eq q hq),
    (by rw [hsF_eq]; dsimp only [State.setPC]; rw [hsT4_mem]; exact hsT2_out_val)⟩

private theorem filterMap_map_target (evs : List Event) (f : BitVec 64 → String) :
    evs.filterMap (fun ev => ev.target.map f) = (evs.filterMap Event.target).map f := by
  induction evs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : x.target <;> simp [hx, ih]

private theorem getPreviousEpoch_ref_eq_of_within (p : Preset) (m1 m2 : Lantern.Reference.Memory) (state : Nat)
    (h : ∀ j < 8, m1 (addr (state + 48 + j)) = m2 (addr (state + 48 + j))) :
    GetPreviousEpoch.ref p m1 state = GetPreviousEpoch.ref p m2 state := by
  have hu : u64At m1 (state + 48) = u64At m2 (state + 48) := by
    unfold u64At; exact readLE_eq_of_within m1 m2 (state + 48) 8 (by omega) h
  rw [GetPreviousEpoch.ref_eq_sub, GetCurrentEpoch.ref_eq_computeEpochAtSlot,
    show GetCurrentEpoch.beaconStateSlotOffset = 48 from rfl, hu]
  rw [← show GetCurrentEpoch.beaconStateSlotOffset = 48 from rfl,
    ← GetCurrentEpoch.ref_eq_computeEpochAtSlot, ← GetPreviousEpoch.ref_eq_sub]

set_option maxHeartbeats 2400000 in
private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (adm : machine.admissible e m a) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Contract.stack e) m a (project e f evs) ∧
      Returned e f ∧
      (dataBytes e false evs =
        ((DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩ ++
          DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + BitVec.ofNat 64 (finalizedCheckpointEpochOffset a.preset), 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p)))) ∧
      (dataBytes e true evs = DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩) ∧
      (calls e evs = ["lantern_get_previous_epoch", "lantern_get_current_epoch",
        "lantern_compute_epoch_at_slot", "lantern_saturating_sub"]) ∧
      (evs.length = if a.preset = .mainnet then 46 else 44) := by
  have adm0 := adm
  rcases adm with ⟨⟨_, hadm⟩, _⟩
  obtain ⟨c0Base, c1Base, c2Base, c3Base, s1, s2, s3, s4, s5,
    hText, hOff, hMkEv, hProg, hReach0, hReach1, hReach2, hReach3,
    hName0, hName1, hName2, hName3, hc0NoStk, hc1NoStk, hc2NoStk, hc3NoStk,
    hrun0, hs1_def, hs2_def, hs3_def, hs4_def, hs5_def, hf0, hf1, hf2, hf3, hf4,
    hs1_run, hs2_run, hs3_run, hs4_run, hs5_run,
    hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs4_pc, hs5_pc,
    hs5_x0, hs5_x1, hs5_x29, hs5_x30, hs5_regs,
    hs5_perm, hs5_lazy, hs5_rx, hs5_load, hs5_c0, hs5_c1, hs5_c2, hs5_c3,
    hs5_out, hs5_read29, hs5_read30, hs5_read_st, hs5_read_out⟩ := caller_prefix e m a adm0
  have hsp16 : e.state.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 112 := by
    have := hadm.stackBytes; simp [spec] at this; exact this
  have hsp112 : 112 ≤ e.state.sp.toNat := by
    have := hadm.stackRoom; simp [spec] at this; exact this
  have hstackIn : ∀ (off : Nat) (hge : 8 ≤ off) (hle : off ≤ 112) (j : Nat) (hj : j < 8),
      Contract.stack e (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off hge hle j hj
    unfold Contract.stack; rw [hsb]
    exact bv_sub_off_add_lt e.state.sp off j ⟨hge, hle⟩ (by omega) hsp112
  have hstackWithin : ∀ (off : Nat) (hge : 8 ≤ off) (hle : off ≤ 112) (q : BitVec 64),
      Within (e.state.sp - BitVec.ofNat 64 off).toNat 8 q → Contract.stack e q := by
    intro off hge hle q hq
    have hq_nat : (e.state.sp - BitVec.ofNat 64 off).toNat ≤ q.toNat ∧
        q.toNat < (e.state.sp - BitVec.ofNat 64 off).toNat + 8 := hq
    have hsub : (e.state.sp - BitVec.ofNat 64 off).toNat = e.state.sp.toNat - off := by
      have hoff64 : off < 2 ^ 64 := by omega
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64]
      have := e.state.sp.isLt; omega
    unfold Contract.stack; rw [hsb]; rw [hsub] at hq_nat; omega
  have hst_fit : Fits a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) := hent.2.1
  let tmpAddr : BitVec 64 := e.state.sp - 16#64
  have htmp_toNat : tmpAddr.toNat = e.state.sp.toNat - 16 := by
    change (e.state.sp - 16#64).toNat = e.state.sp.toNat - 16
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
    have := e.state.sp.isLt; omega
  have htmp_ofNat : BitVec.ofNat 64 tmpAddr.toNat = tmpAddr := BitVec.eq_of_toNat_eq (by simp)
  have htmp_fit : Fits tmpAddr.toNat 8 := by
    unfold Fits; rw [htmp_toNat]; have := e.state.sp.isLt; omega
  have htmp_within_stk : ∀ q, Within tmpAddr.toNat 8 q → Contract.stack e q :=
    hstackWithin 16 (by omega) (by omega)
  let a0 : GetPreviousEpoch.Args := { preset := a.preset, state := a.state, out := tmpAddr.toNat }
  let m0 : Lantern.Reference.Memory := fun p => s5.mem.read8 p
  let e0 : Contract.Env :=
    { state := s5
      prog := Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)
      base := c0Base
      textBytes := 52
      calleeName := e.calleeName
      mkEvent := Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent
      stackBytes := 64
      entryOffset := 0 }
  have hm0_state : ∀ q, Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) q → m0 q = m q := fun q hq => by
    have hns : ¬Contract.stack e q := fun hst => (hadm.stackApart q hst).2.1 hq
    exact (hs5_out q hns).trans (hadm.memory q)
  have hm0_ref : GetPreviousEpoch.ref a.preset m0 a.state = GetPreviousEpoch.ref a.preset m a.state := by
    apply getPreviousEpoch_ref_eq_of_within
    intro j hj
    apply hm0_state
    change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
    have hmin : 56 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hst_fit; omega)]
    omega
  have he0_stk_in_e : ∀ q, Contract.stack e0 q → Contract.stack e q := by
    intro q hq
    unfold Contract.stack at hq ⊢
    change s5.sp.toNat - 64 ≤ q.toNat ∧ q.toNat < s5.sp.toNat at hq
    have hs5_toNat : s5.sp.toNat = e.state.sp.toNat - 48 := by
      rw [hs5_sp, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64)]
      have := e.state.sp.isLt; omega
    rw [hs5_toNat] at hq
    rw [hsb]; omega
  have he0_stk_disj_tmp : ∀ q, Contract.stack e0 q → ¬Within tmpAddr.toNat 8 q := by
    intro q hq hwt
    unfold Contract.stack at hq
    change s5.sp.toNat - 64 ≤ q.toNat ∧ q.toNat < s5.sp.toNat at hq
    have hs5_toNat : s5.sp.toNat = e.state.sp.toNat - 48 := by
      rw [hs5_sp, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64)]
      have := e.state.sp.isLt; omega
    unfold Within at hwt
    rw [hs5_toNat] at hq; rw [htmp_toNat] at hwt
    omega
  have hent0 : GetPreviousEpoch.spec.entry m0 a0 := by
    refine ⟨hent.1, hent.2.1, ?_, htmp_fit, ?_⟩
    · dsimp only [a0]
      have := congrArg BitVec.toNat (sp_sub_aligned8 e.state.sp 16 hsp16 (by omega) (by omega) (by decide))
      rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at this
      exact this
    · dsimp only [a0]
      have hmin : 0 < GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
      by_cases h1 : tmpAddr.toNat + 8 ≤ a.state
      · exact Or.inl h1
      · by_cases h2 : a.state + GetCurrentEpoch.beaconStateMinBytes a.preset ≤ tmpAddr.toNat
        · exact Or.inr h2
        · exfalso
          let q : BitVec 64 := BitVec.ofNat 64 (max tmpAddr.toNat a.state)
          have hq_nat : q.toNat = max tmpAddr.toNat a.state := by
            simp only [q, BitVec.toNat_ofNat]
            unfold Fits at htmp_fit hst_fit; exact Nat.mod_eq_of_lt (by omega)
          have hqa : Within tmpAddr.toNat 8 q := by unfold Within; rw [hq_nat]; omega
          have hqb : Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) q := by unfold Within; rw [hq_nat]; omega
          exact (hadm.stackApart q (htmp_within_stk q hqa)).2.1 hqb
  have hc0_placed : c0Base.toNat + 52 ≤ 2 ^ 64 := by
    have hcl := hs5_c0
    rw [Arm64.Program.CodeLoaded] at hcl
    have hlen : (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).code.length = 52 := by
      rw [ofWords_code_length]; rfl
    rw [← hlen]; exact hcl.2.1
  have hadm0 : Lantern.ARM64.lantern_get_previous_epoch.machine.admissible e0 m0 a0 := by
    have hpreset0 : Lantern.Proofs.ARM64.lantern_get_previous_epoch.HasCalleePreset e0 a.preset := by
      refine ⟨rfl, rfl, rfl, c1Base, c2Base, c3Base, rfl, hReach1, hReach2, hReach3,
        hName1, hName2, hName3, hs5_c1, hs5_c2, hs5_c3, ?_, ?_, ?_⟩
      · intro p hp hst; exact hc1NoStk p hp (he0_stk_in_e p hst)
      · intro p hp hst; exact hc2NoStk p hp (he0_stk_in_e p hst)
      · intro p hp hst; exact hc3NoStk p hp (he0_stk_in_e p hst)
    refine ⟨⟨⟨a.preset, hpreset0⟩, ?_⟩, hpreset0⟩
    refine ⟨hs5_c0, hc0_placed, hs5_run, (by simp [e0, hs5_pc]), (fun _ => rfl),
      (by simp [GetPreviousEpoch.argsList]),
      ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [GetPreviousEpoch.argsList, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact hs5_x0
      · dsimp only [e0, a0]; change s5.readReg64 (argReg 1) = BitVec.ofNat 64 tmpAddr.toNat; rw [htmp_ofNat]; exact hs5_x1
    · intro x hx
      simp only [GetPreviousEpoch.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · dsimp only [a0]; unfold Fits at hst_fit
        have hmin : 0 < GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
        omega
      · dsimp only [a0]; exact tmpAddr.isLt
    · rw [show e0.state.sp = e.state.sp - 48#64 from hs5_sp]
      exact sp_sub48_aligned16 e.state.sp hsp16 (by omega)
    · rw [show e0.state.sp = e.state.sp - 48#64 from hs5_sp]
      have : (e.state.sp - 48#64).toNat = e.state.sp.toNat - 48 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64)]
        have := e.state.sp.isLt; omega
      rw [this]; change 64 ≤ _; omega
    · intro q hq
      have hqe := he0_stk_in_e q hq
      refine ⟨?_, (hadm.stackApart q hqe).2.1, he0_stk_disj_tmp q hq⟩
      intro him; exact hc0NoStk q him hqe
    · intro q hwt him
      exact hc0NoStk q him (htmp_within_stk q hwt)
    · intro q hq
      have hqe := he0_stk_in_e q hq
      have hp := hadm.stackPerm q hqe
      exact ⟨canRead_of_perm_mono hs5_perm hs5_lazy q 1 hp.1,
        by rw [canWrite_of_perm_eq hs5_perm]; exact hp.2⟩
    · intro q hr
      exact canRead_of_perm_mono hs5_perm hs5_lazy q 1 (hadm.readPerm q hr)
    · intro q hwt
      have hp := hadm.stackPerm q (htmp_within_stk q hwt)
      exact ⟨canRead_of_perm_mono hs5_perm hs5_lazy q 1 hp.1,
        by rw [canWrite_of_perm_eq hs5_perm]; exact hp.2⟩
  obtain ⟨⟨fc0_raw, run0, ⟨evsC0, hwC0, hrun0_eq⟩⟩, hspec0⟩ :=
    _root_.Lantern.ARM64.lantern_get_previous_epoch.equal e0 m0 a0 hent0 hadm0
  let fc0 : Arm64.State := fc0_raw
  obtain ⟨hGuar0, hRet0⟩ := hspec0 fc0 run0 ⟨evsC0, hwC0, hrun0_eq⟩
  have hfc0_run : fc0.status = .Running := DWalk.alive hwC0
  have hfc0_pc : fc0.pc = e.base + 20#64 := hRet0.1.trans hs5_x30
  have hfc0_sp : fc0.sp = e.state.sp - 48#64 := hRet0.2.1.trans hs5_sp
  have hfc0_cs : ∀ k, (18 ≤ k ∧ k ≤ 29) → fc0.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 48#64 else e.state.readReg64 (argReg k) := fun k ⟨hk1, hk2⟩ => by
    by_cases hk29 : k = 29
    · subst hk29; simpa using (hRet0.2.2.1 29 (by omega) (by omega)).trans hs5_x29
    · by_cases hk18 : k = 18
      · subst hk18; simpa using hRet0.2.2.2.trans (hs5_regs 18 (by omega) (by omega))
      · have h := (hRet0.2.2.1 k (by omega) (by omega)).trans (hs5_regs k (by omega) (by omega))
        simpa [hk29] using h
  obtain ⟨hfc0_perm', hfc0_lazy', hfc0_rx', hfc0_len, hfc0_tgt, hfc0_low, hfc0_rd, hfc0_wr⟩ :=
    callee0_trace_info a.preset hs5_c0 hs5_c1 hs5_c2 hs5_c3 hReach1 hReach2 hReach3 hs5_pc hwC0
  have hfc0_perm : ∀ q, fc0.mem.perm q = e.state.mem.perm q := fun q => (hfc0_perm' q).trans (hs5_perm q)
  have hfc0_lazy : ∀ q, e.state.mem.isLazyFree q = false → fc0.mem.isLazyFree q = false := fun q hq =>
    hfc0_lazy' q (hs5_lazy q hq)
  have hfc0_rx : ∀ q, e.state.mem.perm q = some Perm.rx → fc0.mem.read8 q = e.state.mem.read8 q := fun q hrx =>
    (hfc0_rx' q ((hs5_perm q).trans hrx)).trans (hs5_rx q hrx)
  have hfc0_load : (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base)).CodeLoaded fc0.mem :=
    codeLoaded_of_rx_eq (hProg ▸ hadm.loaded) hfc0_rx hfc0_perm hfc0_lazy
  have hfc0_unchanged : ∀ q, ¬Within tmpAddr.toNat 8 q → ¬Contract.stack e0 q → fc0.mem.read8 q = s5.mem.read8 q := by
    intro q hnt hns
    have hmem : fc0.mem.read8 q = run0.after q := by rw [hrun0_eq]; rfl
    rw [hmem]
    exact hGuar0.unchanged q hnt (fun hr => absurd hr (by simp [GetPreviousEpoch.spec])) hns
  have hfc0_out_e : ∀ q, ¬Contract.stack e q → fc0.mem.read8 q = e.state.mem.read8 q := by
    intro q hns
    have hnt : ¬Within tmpAddr.toNat 8 q := fun h => hns (htmp_within_stk q h)
    have hne0 : ¬Contract.stack e0 q := fun h => hns (he0_stk_in_e q h)
    exact (hfc0_unchanged q hnt hne0).trans (hs5_out q hns)
  have hfc0_slot_eq : ∀ (off : Nat) (hoff : off = 48 ∨ off = 40 ∨ off = 32 ∨ off = 24),
      fc0.mem.read64 (e.state.sp - BitVec.ofNat 64 off) = s5.mem.read64 (e.state.sp - BitVec.ofNat 64 off) := by
    intro off hoff
    have hsame : ∀ j < 8, fc0.mem.read8 (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        s5.mem.read8 (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      intro j hj
      apply hfc0_unchanged
      · intro hw; unfold Within at hw; rw [htmp_toNat] at hw
        have heq := bv_sub_off_add_eq e.state.sp off j (by rcases hoff with rfl | rfl | rfl | rfl <;> omega)
          (by rcases hoff with rfl | rfl | rfl | rfl <;> omega) (by omega) hsp112
        rcases hoff with rfl | rfl | rfl | rfl <;> omega
      · intro hst; unfold Contract.stack at hst
        change s5.sp.toNat - 64 ≤ _ ∧ _ < s5.sp.toNat at hst
        have hs5_toNat : s5.sp.toNat = e.state.sp.toNat - 48 := by
          rw [hs5_sp, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64)]
          have := e.state.sp.isLt; omega
        have heq := bv_sub_off_add_eq e.state.sp off j (by rcases hoff with rfl | rfl | rfl | rfl <;> omega)
          (by rcases hoff with rfl | rfl | rfl | rfl <;> omega) (by omega) hsp112
        rw [hs5_toNat, heq] at hst
        rcases hoff with rfl | rfl | rfl | rfl <;> omega
    unfold Arm64.Memory.read64; dsimp only
    rw [show e.state.sp - BitVec.ofNat 64 off + 0#64 = e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 0 from rfl,
      hsame 0 (by omega), hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
      hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
  have hfc0_read29 : fc0.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29) :=
    (hfc0_slot_eq 48 (Or.inl rfl)).trans hs5_read29
  have hfc0_read30 : fc0.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 30) :=
    (hfc0_slot_eq 40 (Or.inr (Or.inl rfl))).trans hs5_read30
  have hfc0_read_st : fc0.mem.read64 (e.state.sp - 32#64) = BitVec.ofNat 64 a.state :=
    (hfc0_slot_eq 32 (Or.inr (Or.inr (Or.inl rfl)))).trans hs5_read_st
  have hfc0_read_out : fc0.mem.read64 (e.state.sp - 24#64) = BitVec.ofNat 64 a.out :=
    (hfc0_slot_eq 24 (Or.inr (Or.inr (Or.inr rfl)))).trans hs5_read_out
  have hfc0_read_prev : fc0.mem.read64 (e.state.sp - 16#64) =
      BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state) := by
    have hres0 := hGuar0.result
    dsimp only [GetPreviousEpoch.spec, GetPreviousEpoch.result] at hres0
    have hok := hres0.2
    have htoNat : (fc0.mem.read64 tmpAddr).toNat = GetPreviousEpoch.ref a.preset m a.state := by
      have hread_eq := Mem.read64_toNat_eq_u64At fc0.mem (fun p => fc0.mem.read8 p) (fun _ => rfl) tmpAddr.toNat
      rw [show addr tmpAddr.toNat = tmpAddr from htmp_ofNat] at hread_eq
      rw [hread_eq, ← hm0_ref, show (fun p => fc0.mem.read8 p) = run0.after from by rw [hrun0_eq]; rfl]
      exact hok.2
    apply BitVec.eq_of_toNat_eq
    rw [htoNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetPreviousEpoch.ref_lt a.preset m a.state)]
  have hfc0_fin_read : ∀ j < 8, fc0.mem.read8 (addr (a.state + finalizedCheckpointEpochOffset a.preset + j)) =
      m (addr (a.state + finalizedCheckpointEpochOffset a.preset + j)) := fun j hj => by
    have hfin_off_bound : finalizedCheckpointEpochOffset a.preset + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    have hfit : a.state + finalizedCheckpointEpochOffset a.preset + 8 ≤ 2 ^ 64 := by
      unfold Fits at hst_fit; omega
    have hr_in : Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset)
        (addr (a.state + finalizedCheckpointEpochOffset a.preset + j)) := by
      unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hns : ¬Contract.stack e (addr (a.state + finalizedCheckpointEpochOffset a.preset + j)) := fun hst =>
      (hadm.stackApart _ hst).2.1 hr_in
    exact (hfc0_out_e _ hns).trans (hadm.memory _)
  obtain ⟨s6, s7, hs6_def, hs7_def, hf5, hf6, hs6_run, hs7_run, hs6_sp, hs7_sp, hs7_pc, hs7_mem,
    hs7_x0, hs7_x1, hs7_x2, hs7_cs, hfin_cr, hfin_val⟩ :=
    caller_shared_after_c0 e m a c0Base hadm hent hProg fc0 hfc0_run hfc0_pc hfc0_sp
      hfc0_perm hfc0_lazy hfc0_load hfc0_read_st hfc0_read_out hfc0_read_prev hfc0_fin_read hfc0_cs
  have hfin_addr_eq : BitVec.ofNat 64 a.state + BitVec.ofNat 64 (finalizedCheckpointEpochOffset a.preset) =
      addr (a.state + finalizedCheckpointEpochOffset a.preset) := by
    have hfin_off_bound : finalizedCheckpointEpochOffset a.preset + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    exact addr_add_toNat_eq a.state (finalizedCheckpointEpochOffset a.preset) (by unfold Fits at hst_fit; omega)
  have hfetchAt : ∀ (k : Nat) (hk : k < (linkedArr a.preset e.base c0Base).size),
      e.prog.fetchMem fc0.mem (e.base + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode (linkedArr a.preset e.base c0Base)[k]! := by
    intro k hk; rw [hProg]
    have hfc0_load' : (Arm64.Program.ofWords e.base (linkedArr a.preset e.base c0Base).toList).CodeLoaded fc0.mem := by
      simpa [linkedWords] using hfc0_load
    have h := fetch_word_at e.base (linkedArr a.preset e.base c0Base) fc0.mem hfc0_load' ⟨k, hk⟩
    simpa [linkedWords, getElem!_pos (linkedArr a.preset e.base c0Base) k hk] using h
  have hstk_flt : ∀ (off : Nat) (hge : 8 ≤ off) (hle : off ≤ 112),
      ((DataAccess.addresses ⟨false, e.state.sp - BitVec.ofNat 64 off, 8⟩).filter
        fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] ∧
      ((DataAccess.addresses ⟨true, e.state.sp - BitVec.ofNat 64 off, 8⟩).filter
        fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] := fun off hge hle => by
    constructor <;> ·
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      simp [hstackIn off hge hle j hj]
  have hout_flt : (DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩).filter
      (fun p => !decide (Contract.stack e p) && !decide (image e p)) =
      DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ := by
    rw [List.filter_eq_self]
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have hout_fit : Fits a.out 8 := hent.2.2.2.1
    have hw : spec.writable m a (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) := by
      change Within a.out 8 _
      rw [addr_add_toNat_eq a.out j (by unfold Fits at hout_fit; omega)]
      unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega
    have hns : ¬Contract.stack e (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) := fun hst => (hadm.stackApart _ hst).2.2 hw
    have hni : ¬image e (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) := hadm.dataApart _ hw
    simp [hns, hni]
  have hcalls_c0 : (evsC0.filterMap Event.target).map e.calleeName =
      ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot", "lantern_saturating_sub"] := by
    rw [filterMap_target_eq evsC0]
    rw [hfc0_tgt]; simp [hName1, hName3, hName2]
  have hfin_le : finalizedEpoch a.preset m a.state ≤ GetPreviousEpoch.ref a.preset m a.state := hent.2.2.2.2.2
  -- Shared closure from sTail + hwAfter + evsAfter
  let i4 := Arm64.Instr.bl (((callImm (e.base + 16#64) c0Base).signExtend 64) <<< 2)
  have ht0 : (e.mkEvent i0 e.state).target = none := by rw [hMkEv]; rfl
  have ht1 : (e.mkEvent i1 s1).target = none := by rw [hMkEv]; rfl
  have ht2 : (e.mkEvent i2 s2).target = none := by rw [hMkEv]; rfl
  have ht3 : (e.mkEvent i3 s3).target = none := by rw [hMkEv]; rfl
  have ht4 : (e.mkEvent i4 s4).target = some c0Base := by
    rw [hMkEv]; dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent, i4]
    rw [hs4_pc]; exact congrArg some (callReach_add hReach0)
  have hC0_rds_flt : (((evsC0.flatMap Event.accesses).filter fun a => a.write == false).flatMap DataAccess.addresses).filter
      (fun p => !decide (Contract.stack e p) && !decide (image e p)) =
      (DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (image e p)) := by
    rw [hfc0_rd, hs5_x0, hs5_sp]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [bv_sub48_sub48, bv_sub48_sub64, bv_c0_sub48_sub56, bv_c0_sub48_sub32, bv_c0_sub48_sub24, bv_sub48_sub16,
      bv_c0_sub48_sub40, (hstk_flt 112 (by omega) (by omega)).1, (hstk_flt 104 (by omega) (by omega)).1,
      (hstk_flt 80 (by omega) (by omega)).1, (hstk_flt 72 (by omega) (by omega)).1,
      (hstk_flt 64 (by omega) (by omega)).1, (hstk_flt 96 (by omega) (by omega)).1,
      (hstk_flt 88 (by omega) (by omega)).1]
    simp only [List.append_nil]
  have hC0_wrs_flt : (((evsC0.flatMap Event.accesses).filter fun a => a.write == true).flatMap DataAccess.addresses).filter
      (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] := by
    rw [hfc0_wr, hs5_sp, hs5_x1]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [bv_sub48_sub48, bv_c0_sub48_sub40, bv_sub48_sub64, bv_c0_sub48_sub56,
      bv_c0_sub48_sub32, bv_c0_sub48_sub24, bv_sub48_sub16,
      (hstk_flt 96 (by omega) (by omega)).2, (hstk_flt 88 (by omega) (by omega)).2,
      (hstk_flt 80 (by omega) (by omega)).2, (hstk_flt 112 (by omega) (by omega)).2,
      (hstk_flt 104 (by omega) (by omega)).2, (hstk_flt 72 (by omega) (by omega)).2,
      (hstk_flt 64 (by omega) (by omega)).2, (hstk_flt 16 (by omega) (by omega)).2]
    simp only [List.append_nil]
  have hC0_stk_low : ∀ ev ∈ evsC0, (e.state.sp - ev.low).toNat ≤ 112 := fun ev hev => by
    rcases hfc0_low ev hev with h | h | h
    · rw [h, hs5_sp]; exact bv_sub_diff_sub48 e.state.sp
    · rw [h, hs5_sp, bv_sub48_sub48]; exact bv_sub_diff_sub96 e.state.sp
    · rw [h, hs5_sp, bv_sub48_sub64]; exact bv_sub_diff_sub112 e.state.sp
  cases hp : a.preset with
  | mainnet =>
    have hf7 : e.prog.fetchMem s7.mem s7.pc = some iMain7 := by
      rw [hs7_pc, hs7_mem]
      have h := hfetchAt 7 (by rw [linkedArr_size, hp]; decide)
      simp only [hp, linkedArr] at h; simpa [dec_w0_7] using h
    let s8 := e.prog.evalInst iMain7 s7
    have hs8_eq : s8 = (s7.writeReg64 (.gpr 16#5) 0x1c0#64).advancePC := by
      dsimp only [s8, Arm64.Program.evalInst, execInstWithSvc, iMain7, execMoveWide]
      rw [movz_movk_finalized_offset.1]; rfl
    have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hs7_run
    have hs8_pc : s8.pc = e.base + 32#64 := by rw [hs8_eq]; simp [State.advancePC, State.writeReg64, hs7_pc]; bv_omega
    have hs8_sp : s8.sp = e.state.sp - 48#64 := by rw [hs8_eq]; exact hs7_sp
    have hs8_mem : s8.mem = fc0.mem := by rw [hs8_eq]; exact hs7_mem
    have hs8_x0 : s8.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
      rw [hs8_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s7 16#5 0#5 _ (by decide)).trans hs7_x0
    have hs8_x1 : s8.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
      rw [hs8_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s7 16#5 1#5 _ (by decide)).trans hs7_x1
    have hs8_x2 : s8.readReg64 (argReg 2) = BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state) := by
      rw [hs8_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s7 16#5 2#5 _ (by decide)).trans hs7_x2
    have hs8_x16 : s8.readReg64 (.gpr 16#5) = 0x1c0#64 := by
      rw [hs8_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 16#5 (by decide) _
    have hs8_cs : ∀ k, 18 ≤ k → k ≤ 29 → s8.readReg64 (argReg k) =
        if k = 29 then e.state.sp - 48#64 else e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
      rw [hs8_eq, readReg64_advancePC]
      have hne : BitVec.ofNat 5 k ≠ 16#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
      exact (writeReg64_readReg64_diff s7 16#5 _ _ hne).trans (hs7_cs k hk1 hk2)
    have hf8 : e.prog.fetchMem s8.mem s8.pc = some iMain8 := by
      rw [hs8_pc, hs8_mem]
      have h := hfetchAt 8 (by rw [linkedArr_size, hp]; decide)
      simp only [hp, linkedArr] at h; simpa [dec_w0_8] using h
    let s9 := e.prog.evalInst iMain8 s8
    have hs9_eq : s9 = (s8.writeReg64 (.gpr 16#5) 0x2901c0#64).advancePC := by
      dsimp only [s9, Arm64.Program.evalInst, execInstWithSvc, iMain8, execMoveWide]
      change (s8.writeReg64 (.gpr 16#5) (((s8.readReg64 (.gpr 16#5) &&& ~~~(0xffff#64 <<< 16)) |||
        ((0x0029#16 : BitVec 16).zeroExtend 64 <<< 16)))).advancePC = _
      rw [hs8_x16, movz_movk_finalized_offset.2]
    have hs9_run : s9.status = .Running := by rw [hs9_eq]; exact hs8_run
    have hs9_pc : s9.pc = e.base + 36#64 := by rw [hs9_eq]; simp [State.advancePC, State.writeReg64, hs8_pc]; bv_omega
    have hs9_sp : s9.sp = e.state.sp - 48#64 := by rw [hs9_eq]; exact hs8_sp
    have hs9_mem : s9.mem = fc0.mem := by rw [hs9_eq]; exact hs8_mem
    have hs9_x0 : s9.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
      rw [hs9_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s8 16#5 0#5 _ (by decide)).trans hs8_x0
    have hs9_x1 : s9.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
      rw [hs9_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s8 16#5 1#5 _ (by decide)).trans hs8_x1
    have hs9_x2 : s9.readReg64 (argReg 2) = BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state) := by
      rw [hs9_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s8 16#5 2#5 _ (by decide)).trans hs8_x2
    have hs9_x16 : s9.readReg64 (.gpr 16#5) = 0x2901c0#64 := by
      rw [hs9_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 16#5 (by decide) _
    have hs9_cs : ∀ k, 18 ≤ k → k ≤ 29 → s9.readReg64 (argReg k) =
        if k = 29 then e.state.sp - 48#64 else e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
      rw [hs9_eq, readReg64_advancePC]
      have hne : BitVec.ofNat 5 k ≠ 16#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
      exact (writeReg64_readReg64_diff s8 16#5 _ _ hne).trans (hs8_cs k hk1 hk2)
    have hf9 : e.prog.fetchMem s9.mem s9.pc = some iMain9 := by
      rw [hs9_pc, hs9_mem]
      have h := hfetchAt 9 (by rw [linkedArr_size, hp]; decide)
      simp only [hp, linkedArr] at h; simpa [dec_w0_9] using h
    have hea9 : evalAddrMode s9 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
        (addr (a.state + finalizedCheckpointEpochOffset a.preset), none) := by
      simp only [evalAddrMode, extendVal_uxtx0, hs9_x16]
      have hfin_main : finalizedCheckpointEpochOffset a.preset = 0x2901c0 := by rw [hp]; rfl
      rw [show s9.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.state from hs9_x0,
        ← hfin_addr_eq, hfin_main, show (0x2901c0#64 : BitVec 64) = BitVec.ofNat 64 0x2901c0 from rfl]
    let s10 := e.prog.evalInst iMain9 s9
    have hs10_eq : s10 = (s9.writeReg64 (.gpr 3#5) (BitVec.ofNat 64 (finalizedEpoch a.preset m a.state))).advancePC := by
      dsimp only [s10, Arm64.Program.evalInst, execInstWithSvc, iMain9, execLdr, MemWidth.bytes]
      rw [hea9]; dsimp only
      rw [ite_eq_right (fun h => by simp [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned] at h),
        ite_eq_right (fun h => by rw [hs9_mem, ← hs7_mem] at h; simp [hfin_cr] at h)]
      change (s9.writeReg64 (.gpr 3#5) (s9.mem.read64 (addr (a.state + finalizedCheckpointEpochOffset a.preset)))).advancePC = _
      rw [hs9_mem, ← hs7_mem, hfin_val]
    have hs10_run : s10.status = .Running := by rw [hs10_eq]; exact hs9_run
    have hs10_pc : s10.pc = e.base + midTailOff a.preset := by
      rw [hs10_eq, hp]; simp [State.advancePC, State.writeReg64, hs9_pc, midTailOff]; bv_omega
    have hs10_sp : s10.sp = e.state.sp - 48#64 := by rw [hs10_eq]; exact hs9_sp
    have hs10_mem : s10.mem = fc0.mem := by rw [hs10_eq]; exact hs9_mem
    have hs10_x1 : s10.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
      rw [hs10_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s9 3#5 1#5 _ (by decide)).trans hs9_x1
    have hs10_x2 : s10.readReg64 (argReg 2) = BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state) := by
      rw [hs10_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s9 3#5 2#5 _ (by decide)).trans hs9_x2
    have hs10_x3 : s10.readReg64 (argReg 3) = BitVec.ofNat 64 (finalizedEpoch a.preset m a.state) := by
      rw [hs10_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 3#5 (by decide) _
    have hs10_cs : ∀ k, 18 ≤ k → k ≤ 29 → s10.readReg64 (argReg k) =
        if k = 29 then e.state.sp - 48#64 else e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
      rw [hs10_eq, readReg64_advancePC]
      have hne : BitVec.ofNat 5 k ≠ 3#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
      exact (writeReg64_readReg64_diff s9 3#5 _ _ hne).trans (hs9_cs k hk1 hk2)
    obtain ⟨sT1, sT2, sT3, sT4, sFinal, hsT1_def, hsT2_def, hsT3_def, hsT4_def, hsF_def,
      hfT0, hfT1, hfT2, hfT3, hfT4, hsT1_run, hsT2_run, hsT3_run, hsT4_run, hsF_run,
      hsT1_sp, hsT2_sp, hsT3_sp, hsT4_sp, hsF_sp, hsF_pc, hsF_x0, hsF_cs, hsF_x18,
      hsF_out_eq, hsF_out_val⟩ :=
      caller_tail e m a c0Base hadm hent hProg s10 hs10_run hs10_pc hs10_sp
        (hs10_mem ▸ hfc0_perm) (hs10_mem ▸ hfc0_lazy) (hs10_mem ▸ hfc0_load)
        hs10_x1 hs10_x2 hs10_x3 (hs10_mem ▸ hfc0_read29) (hs10_mem ▸ hfc0_read30) hs10_cs
    let evsAfter := [e.mkEvent i5 fc0, e.mkEvent i6 s6, e.mkEvent iMain7 s7, e.mkEvent iMain8 s8, e.mkEvent iMain9 s9,
      e.mkEvent iTail0 s10, e.mkEvent iTail1 sT1, e.mkEvent iTail2 sT2, e.mkEvent iTail3 sT3, e.mkEvent iTail4 sT4]
    have hwAfter : DWalk e.prog e.mkEvent 0 fc0 sFinal evsAfter := by
      refine dwalk_flat_step hfc0_run hf5 (by decide) (by decide) ?_; rw [← hs6_def]
      refine dwalk_flat_step hs6_run hf6 (by decide) (by decide) ?_; rw [← hs7_def]
      refine dwalk_flat_step hs7_run hf7 (by decide) (by decide) ?_
      refine dwalk_flat_step hs8_run hf8 (by decide) (by decide) ?_
      refine dwalk_flat_step hs9_run hf9 (by decide) (by decide) ?_
      refine dwalk_flat_step hs10_run hfT0 (by decide) (by decide) ?_; rw [← hsT1_def]
      refine dwalk_flat_step hsT1_run hfT1 (by decide) (by decide) ?_; rw [← hsT2_def]
      refine dwalk_flat_step hsT2_run hfT2 (by decide) (by decide) ?_; rw [← hsT3_def]
      refine dwalk_flat_step hsT3_run hfT3 (by decide) (by decide) ?_; rw [← hsT4_def]
      rw [hsF_def]; exact .last hsT4_run hfT4 (by decide) (by rw [← hsF_def]; exact hsF_run)
    obtain ⟨evs, hevs_def⟩ : ∃ evs, evs = [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4] ++
      (evsC0 ++ evsAfter) := ⟨_, rfl⟩
    have hwAll : DWalk e.prog e.mkEvent 0 e.state sFinal evs := by
      rw [hevs_def]
      refine dwalk_flat_step hrun0 hf0 (by decide) (by decide) ?_; rw [← hs1_def]
      refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2_def]
      refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3_def]
      refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4_def]
      refine .step hs4_run hf4 (fun h => by simp [isReturn, i4] at h) ?_
      have hi4_da : depthAfter i4 0 = 1 := rfl
      rw [hi4_da, ← hs5_def]
      have hhwC0 : DWalk (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)) e.mkEvent 0 s5 fc0 evsC0 := by
        rw [hMkEv]; exact hwC0
      have hwAfter' : DWalk (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base)) e.mkEvent 0 fc0 sFinal evsAfter :=
        hProg ▸ hwAfter
      have hcomp := dwalk_compose_call (k := 1) (by omega) hhwC0 hwAfter'
      rw [Nat.zero_add] at hcomp; exact hProg ▸ hcomp
    have hlen : evs.length = if a.preset = .mainnet then 46 else 44 := by
      rw [hevs_def]; dsimp only [evsAfter]; simp only [List.length_append, List.length_cons, List.length_nil, hp]
      rw [hfc0_len]; decide
    have hcalls : calls e evs = ["lantern_get_previous_epoch", "lantern_get_current_epoch",
        "lantern_compute_epoch_at_slot", "lantern_saturating_sub"] := by
      unfold calls; rw [filterMap_map_target]
      rw [hevs_def]; dsimp only [evsAfter]
      simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      have ht5 : (e.mkEvent i5 fc0).target = none := by rw [hMkEv]; rfl
      have ht6 : (e.mkEvent i6 s6).target = none := by rw [hMkEv]; rfl
      have ht7 : (e.mkEvent iMain7 s7).target = none := by rw [hMkEv]; rfl
      have ht8 : (e.mkEvent iMain8 s8).target = none := by rw [hMkEv]; rfl
      have ht9 : (e.mkEvent iMain9 s9).target = none := by rw [hMkEv]; rfl
      have htT0 : (e.mkEvent iTail0 s10).target = none := by rw [hMkEv]; rfl
      have htT1 : (e.mkEvent iTail1 sT1).target = none := by rw [hMkEv]; rfl
      have htT2 : (e.mkEvent iTail2 sT2).target = none := by rw [hMkEv]; rfl
      have htT3 : (e.mkEvent iTail3 sT3).target = none := by rw [hMkEv]; rfl
      have htT4 : (e.mkEvent iTail4 sT4).target = none := by rw [hMkEv]; rfl
      rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, htT0, htT1, htT2, htT3, htT4]
      simp only [List.append_nil, List.map_cons, List.map_append]
      rw [hName0, hcalls_c0]; rfl
    have hreads_eq : dataBytes e false evs =
        ((DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩ ++
          DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + BitVec.ofNat 64 (finalizedCheckpointEpochOffset a.preset), 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p))) := by
      unfold dataBytes; rw [hevs_def]; dsimp only [evsAfter]
      simp only [List.flatMap_append, List.filter_append]
      have hevs_pre_post : ∀ (a5 a6 a9 aT3 : Event),
          ((([e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4].flatMap Event.accesses).filter
            fun da => da.write == false).flatMap DataAccess.addresses).filter
            (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] := by
        intro _ _ _ _
        simp only [hMkEv, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
          i0, i1, i2, i3, i4, dataAccesses, Arm64.MemWidth.bytes,
          List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append, List.append_nil]
      rw [hevs_pre_post (e.mkEvent i0 e.state) (e.mkEvent i0 e.state) (e.mkEvent i0 e.state) (e.mkEvent i0 e.state)]
      rw [hC0_rds_flt]
      have hrAfter :
          ((([e.mkEvent i5 fc0, e.mkEvent i6 s6, e.mkEvent iMain7 s7, e.mkEvent iMain8 s8, e.mkEvent iMain9 s9,
              e.mkEvent iTail0 s10, e.mkEvent iTail1 sT1, e.mkEvent iTail2 sT2, e.mkEvent iTail3 sT3, e.mkEvent iTail4 sT4].flatMap Event.accesses).filter
              fun da => da.write == false).flatMap DataAccess.addresses).filter
            (fun p => !decide (Contract.stack e p) && !decide (image e p)) =
          (DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + BitVec.ofNat 64 (finalizedCheckpointEpochOffset a.preset), 8⟩).filter
            (fun p => !decide (Contract.stack e p) && !decide (image e p)) := by
        simp only [hMkEv, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
          i5, i6, iMain7, iMain8, iMain9, iTail0, iTail1, iTail2, iTail3, iTail4,
          dataAccesses, Arm64.MemWidth.bytes,
          List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          beq_self_eq_true, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append, List.append_nil, List.filter_append]
        have hea5 : (evalAddrMode fc0 (.Offset .sp 16#64)).1 = e.state.sp - 32#64 := by
          simp [evalAddrMode, State.readReg64, hfc0_sp, bv_sub48_add_16]
        have hea6 : (evalAddrMode s6 (.Offset .sp 32#64)).1 = e.state.sp - 16#64 := by
          simp [evalAddrMode, State.readReg64, hs6_sp, bv_sub48_add_32]
        have heaT3 : (evalAddrMode sT3 (.PostIndex .sp 48#64)).1 = e.state.sp - 48#64 := by
          simp [evalAddrMode, State.readReg64, hsT3_sp]
        rw [hea5, hea6, hea9, heaT3, show e.state.sp - 32#64 + 8#64 = e.state.sp - 24#64 from by bv_omega,
          bv_sub48_add_8, ← hfin_addr_eq]
        rw [(hstk_flt 32 (by omega) (by omega)).1, (hstk_flt 24 (by omega) (by omega)).1,
          (hstk_flt 16 (by omega) (by omega)).1, (hstk_flt 48 (by omega) (by omega)).1,
          (hstk_flt 40 (by omega) (by omega)).1]
        simp only [List.nil_append, List.append_nil]
      rw [hrAfter, List.nil_append, ← List.filter_append]
    have hwrites_eq : dataBytes e true evs = DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ := by
      unfold dataBytes; rw [hevs_def]; dsimp only [evsAfter]
      simp only [List.flatMap_append, List.filter_append]
      have hwPre :
          ((([e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4].flatMap Event.accesses).filter
            fun da => da.write == true).flatMap DataAccess.addresses).filter
            (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] := by
        simp only [hMkEv, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
          i0, i1, i2, i3, i4,
          dataAccesses, Arm64.MemWidth.bytes,
          List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil, List.filter_append]
        have hea0 : (evalAddrMode e.state (.PreIndex .sp (-48#64))).1 = e.state.sp - 48#64 := by
          simp only [evalAddrMode, State.readReg64]; bv_omega
        have hea2 : (evalAddrMode s2 (.Offset .sp 16#64)).1 = e.state.sp - 32#64 := by
          simp [evalAddrMode, State.readReg64, hs2_sp, bv_sub48_add_16]
        rw [hea0, hea2, bv_sub48_add_8, show e.state.sp - 32#64 + 8#64 = e.state.sp - 24#64 from by bv_omega]
        rw [(hstk_flt 48 (by omega) (by omega)).2, (hstk_flt 40 (by omega) (by omega)).2,
          (hstk_flt 32 (by omega) (by omega)).2, (hstk_flt 24 (by omega) (by omega)).2]
        simp
      have hwAfter :
          ((([e.mkEvent i5 fc0, e.mkEvent i6 s6, e.mkEvent iMain7 s7, e.mkEvent iMain8 s8, e.mkEvent iMain9 s9,
              e.mkEvent iTail0 s10, e.mkEvent iTail1 sT1, e.mkEvent iTail2 sT2, e.mkEvent iTail3 sT3, e.mkEvent iTail4 sT4].flatMap Event.accesses).filter
              fun da => da.write == true).flatMap DataAccess.addresses).filter
            (fun p => !decide (Contract.stack e p) && !decide (image e p)) =
          DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ := by
        simp only [hMkEv, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
          i5, i6, iMain7, iMain8, iMain9, iTail0, iTail1, iTail2, iTail3, iTail4,
          dataAccesses, Arm64.MemWidth.bytes,
          List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          beq_self_eq_true, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append, List.append_nil]
        rw [show (evalAddrMode sT1 (.Offset (.gpr 1#5) 0#64)).1 = BitVec.ofNat 64 a.out from by
          simp [evalAddrMode, show sT1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out from by
            rw [hsT1_def]; dsimp only [iTail0, Arm64.Program.evalInst, execInstWithSvc, execAddSubShift]
            rw [readReg64_advancePC]
            exact (writeReg64_readReg64_diff s10 2#5 1#5 _ (by decide)).trans hs10_x1, BitVec.add_zero]]
        exact hout_flt
      rw [hwPre, hC0_wrs_flt, hwAfter]; simp
    have hStackUse : stackUse e evs ≤ 112 := by
      apply stackUse_le_of_all
      intro ev hev
      rw [hevs_def] at hev; dsimp only [evsAfter] at hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev0 | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · rw [show (e.mkEvent i0 e.state).low = e.state.sp from by rw [hMkEv]; rfl]; exact bv_sub_self_le112 e.state.sp
      · rw [show (e.mkEvent i1 s1).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs1_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent i2 s2).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs2_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent i3 s3).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs3_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent i4 s4).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs4_sp]; exact bv_sub_diff_sub48 e.state.sp
      · exact hC0_stk_low ev hev0
      · rw [show (e.mkEvent i5 fc0).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hfc0_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent i6 s6).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs6_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iMain7 s7).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs7_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iMain8 s8).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs8_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iMain9 s9).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs9_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iTail0 s10).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs10_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iTail1 sT1).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hsT1_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iTail2 sT2).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hsT2_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iTail3 sT3).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hsT3_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iTail4 sT4).low = e.state.sp from by rw [hMkEv]; exact hsT4_sp]; exact bv_sub_self_le112 e.state.sp
    have hRes : spec.result m a (sFinal.readReg64 (argReg 0)).toNat (fun p => sFinal.mem.read8 p) := by
      rw [show (spec.result : Lantern.Reference.Memory → Args → Nat → Lantern.Reference.Memory → Prop) = result from rfl,
        result_iff hfin_le]
      refine ⟨by rw [hsF_x0]; rfl, ?_⟩
      have hread_eq := Mem.read64_toNat_eq_u64At sFinal.mem (fun p => sFinal.mem.read8 p) (fun _ => rfl) a.out
      have hsub_lt : GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state < 2 ^ 64 := by
        have := GetPreviousEpoch.ref_lt a.preset m a.state; omega
      refine ⟨hsub_lt, ?_⟩
      change u64At (fun p => sFinal.mem.read8 p) a.out =
        GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state
      rw [← hread_eq, hsF_out_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt]
    have hG : spec.Guarantees .arm64 stepBound (Contract.stack e) m a (project e sFinal evs) :=
      { result := hRes
        writes := fun p hp => by
          change p ∈ dataBytes e true evs at hp; rw [hwrites_eq] at hp
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          obtain ⟨j, hj, rfl⟩ := hp
          have hout_fit : Fits a.out 8 := hent.2.2.2.1
          exact Or.inl (by
            change Within a.out 8 _
            rw [addr_add_toNat_eq a.out j (by unfold Fits at hout_fit; omega)]
            unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega)
        reads := fun p hp => by
          change p ∈ dataBytes e false evs at hp; rw [hreads_eq] at hp
          rw [List.mem_filter] at hp
          obtain ⟨hp_in, _⟩ := hp
          simp only [List.mem_append, DataAccess.addresses, List.mem_map, List.mem_range] at hp_in
          have hmin : 56 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
          have hfin_off_bound : finalizedCheckpointEpochOffset a.preset + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by
            cases a.preset <;> decide
          rcases hp_in with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact Or.inl (by
              change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
              rw [show BitVec.ofNat 64 a.state + 48#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (a.state + 48 + j) from by
                rw [addr_add_toNat_eq a.state 48 (by unfold Fits at hst_fit; omega),
                    addr_add_toNat_eq (a.state + 48) j (by unfold Fits at hst_fit; omega)]]
              unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hst_fit; omega)]; omega)
          · exact Or.inl (by
              change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
              rw [hfin_addr_eq, addr_add_toNat_eq (a.state + finalizedCheckpointEpochOffset a.preset) j
                (by unfold Fits at hst_fit; omega)]
              unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hst_fit; omega)]; omega)
        unchanged := fun q hnw _ hns => by
          change sFinal.mem.read8 q = m q
          rw [hsF_out_eq q hnw, hs10_mem, hfc0_out_e q hns, hadm.memory q]
        rollback := fun hne => absurd (by change (sFinal.readReg64 (argReg 0)).toNat = Status.OK; rw [hsF_x0]; rfl) hne
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          change c ∈ calls e evs at hc; rw [hcalls] at hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl <;> (dsimp only [spec]; decide)
        stack := by change stackUse e evs ≤ 112; exact hStackUse
        steps := by change evs.length ≤ stepBound m a; rw [hlen]; simp [stepBound, hp]
        effects := rfl }
    refine ⟨sFinal, evs, hwAll, hG, ⟨hsF_pc, hsF_sp, hsF_cs, hsF_x18⟩, ?_, ?_, ?_, ?_⟩
    · rw [← hp]; exact hreads_eq
    · exact hwrites_eq
    · exact hcalls
    · simpa [hp] using hlen
  | minimal =>
    have hf7 : e.prog.fetchMem s7.mem s7.pc = some iMin7 := by
      rw [hs7_pc, hs7_mem]
      have h := hfetchAt 7 (by rw [linkedArr_size, hp]; decide)
      simp only [hp, linkedArr] at h; simpa [dec_w1_7] using h
    have hea7 : evalAddrMode s7 (.Offset (.gpr 0#5) 0x1bc0#64) =
        (addr (a.state + finalizedCheckpointEpochOffset a.preset), none) := by
      simp only [evalAddrMode]
      have hfin_min : finalizedCheckpointEpochOffset a.preset = 0x1bc0 := by rw [hp]; rfl
      rw [show s7.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.state from hs7_x0,
        ← hfin_addr_eq, hfin_min, show (0x1bc0#64 : BitVec 64) = BitVec.ofNat 64 0x1bc0 from rfl]
    let s8 := e.prog.evalInst iMin7 s7
    have hs8_eq : s8 = (s7.writeReg64 (.gpr 3#5) (BitVec.ofNat 64 (finalizedEpoch a.preset m a.state))).advancePC := by
      dsimp only [s8, Arm64.Program.evalInst, execInstWithSvc, iMin7, execLdr, MemWidth.bytes]
      rw [hea7]; dsimp only
      rw [ite_eq_right (fun h => by simp [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned] at h),
        ite_eq_right (fun h => by simp [hfin_cr] at h)]
      change (s7.writeReg64 (.gpr 3#5) (s7.mem.read64 (addr (a.state + finalizedCheckpointEpochOffset a.preset)))).advancePC = _
      rw [hfin_val]
    have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hs7_run
    have hs8_pc : s8.pc = e.base + midTailOff a.preset := by
      rw [hs8_eq, hp]; simp [State.advancePC, State.writeReg64, hs7_pc, midTailOff]; bv_omega
    have hs8_sp : s8.sp = e.state.sp - 48#64 := by rw [hs8_eq]; exact hs7_sp
    have hs8_mem : s8.mem = fc0.mem := by rw [hs8_eq]; exact hs7_mem
    have hs8_x1 : s8.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
      rw [hs8_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s7 3#5 1#5 _ (by decide)).trans hs7_x1
    have hs8_x2 : s8.readReg64 (argReg 2) = BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state) := by
      rw [hs8_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s7 3#5 2#5 _ (by decide)).trans hs7_x2
    have hs8_x3 : s8.readReg64 (argReg 3) = BitVec.ofNat 64 (finalizedEpoch a.preset m a.state) := by
      rw [hs8_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 3#5 (by decide) _
    have hs8_cs : ∀ k, 18 ≤ k → k ≤ 29 → s8.readReg64 (argReg k) =
        if k = 29 then e.state.sp - 48#64 else e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
      rw [hs8_eq, readReg64_advancePC]
      have hne : BitVec.ofNat 5 k ≠ 3#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
      exact (writeReg64_readReg64_diff s7 3#5 _ _ hne).trans (hs7_cs k hk1 hk2)
    obtain ⟨sT1, sT2, sT3, sT4, sFinal, hsT1_def, hsT2_def, hsT3_def, hsT4_def, hsF_def,
      hfT0, hfT1, hfT2, hfT3, hfT4, hsT1_run, hsT2_run, hsT3_run, hsT4_run, hsF_run,
      hsT1_sp, hsT2_sp, hsT3_sp, hsT4_sp, hsF_sp, hsF_pc, hsF_x0, hsF_cs, hsF_x18,
      hsF_out_eq, hsF_out_val⟩ :=
      caller_tail e m a c0Base hadm hent hProg s8 hs8_run hs8_pc hs8_sp
        (hs8_mem ▸ hfc0_perm) (hs8_mem ▸ hfc0_lazy) (hs8_mem ▸ hfc0_load)
        hs8_x1 hs8_x2 hs8_x3 (hs8_mem ▸ hfc0_read29) (hs8_mem ▸ hfc0_read30) hs8_cs
    let evsAfter := [e.mkEvent i5 fc0, e.mkEvent i6 s6, e.mkEvent iMin7 s7,
      e.mkEvent iTail0 s8, e.mkEvent iTail1 sT1, e.mkEvent iTail2 sT2, e.mkEvent iTail3 sT3, e.mkEvent iTail4 sT4]
    have hwAfter : DWalk e.prog e.mkEvent 0 fc0 sFinal evsAfter := by
      refine dwalk_flat_step hfc0_run hf5 (by decide) (by decide) ?_; rw [← hs6_def]
      refine dwalk_flat_step hs6_run hf6 (by decide) (by decide) ?_; rw [← hs7_def]
      refine dwalk_flat_step hs7_run hf7 (by decide) (by decide) ?_
      refine dwalk_flat_step hs8_run hfT0 (by decide) (by decide) ?_; rw [← hsT1_def]
      refine dwalk_flat_step hsT1_run hfT1 (by decide) (by decide) ?_; rw [← hsT2_def]
      refine dwalk_flat_step hsT2_run hfT2 (by decide) (by decide) ?_; rw [← hsT3_def]
      refine dwalk_flat_step hsT3_run hfT3 (by decide) (by decide) ?_; rw [← hsT4_def]
      rw [hsF_def]; exact .last hsT4_run hfT4 (by decide) (by rw [← hsF_def]; exact hsF_run)
    obtain ⟨evs, hevs_def⟩ : ∃ evs, evs = [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4] ++
      (evsC0 ++ evsAfter) := ⟨_, rfl⟩
    have hwAll : DWalk e.prog e.mkEvent 0 e.state sFinal evs := by
      rw [hevs_def]
      refine dwalk_flat_step hrun0 hf0 (by decide) (by decide) ?_; rw [← hs1_def]
      refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2_def]
      refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3_def]
      refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4_def]
      refine .step hs4_run hf4 (fun h => by simp [isReturn, i4] at h) ?_
      have hi4_da : depthAfter i4 0 = 1 := rfl
      rw [hi4_da, ← hs5_def]
      have hhwC0 : DWalk (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)) e.mkEvent 0 s5 fc0 evsC0 := by
        rw [hMkEv]; exact hwC0
      have hwAfter' : DWalk (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c0Base)) e.mkEvent 0 fc0 sFinal evsAfter :=
        hProg ▸ hwAfter
      have hcomp := dwalk_compose_call (k := 1) (by omega) hhwC0 hwAfter'
      rw [Nat.zero_add] at hcomp; exact hProg ▸ hcomp
    have hlen : evs.length = if a.preset = .mainnet then 46 else 44 := by
      rw [hevs_def]; dsimp only [evsAfter]; simp only [List.length_append, List.length_cons, List.length_nil, hp]
      rw [hfc0_len]; decide
    have hcalls : calls e evs = ["lantern_get_previous_epoch", "lantern_get_current_epoch",
        "lantern_compute_epoch_at_slot", "lantern_saturating_sub"] := by
      unfold calls; rw [filterMap_map_target]
      rw [hevs_def]; dsimp only [evsAfter]
      simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      have ht5 : (e.mkEvent i5 fc0).target = none := by rw [hMkEv]; rfl
      have ht6 : (e.mkEvent i6 s6).target = none := by rw [hMkEv]; rfl
      have ht7 : (e.mkEvent iMin7 s7).target = none := by rw [hMkEv]; rfl
      have htT0 : (e.mkEvent iTail0 s8).target = none := by rw [hMkEv]; rfl
      have htT1 : (e.mkEvent iTail1 sT1).target = none := by rw [hMkEv]; rfl
      have htT2 : (e.mkEvent iTail2 sT2).target = none := by rw [hMkEv]; rfl
      have htT3 : (e.mkEvent iTail3 sT3).target = none := by rw [hMkEv]; rfl
      have htT4 : (e.mkEvent iTail4 sT4).target = none := by rw [hMkEv]; rfl
      rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, htT0, htT1, htT2, htT3, htT4]
      simp only [List.append_nil, List.map_cons, List.map_append]
      rw [hName0, hcalls_c0]; rfl
    have hreads_eq : dataBytes e false evs =
        ((DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩ ++
          DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + BitVec.ofNat 64 (finalizedCheckpointEpochOffset a.preset), 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p))) := by
      unfold dataBytes; rw [hevs_def]; dsimp only [evsAfter]
      simp only [List.flatMap_append, List.filter_append]
      have hevs_pre :
          ((([e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4].flatMap Event.accesses).filter
            fun da => da.write == false).flatMap DataAccess.addresses).filter
            (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] := by
        simp only [hMkEv, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
          i0, i1, i2, i3, i4, dataAccesses, Arm64.MemWidth.bytes,
          List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append, List.append_nil]
      rw [hevs_pre, hC0_rds_flt]
      have hrAfter :
          ((([e.mkEvent i5 fc0, e.mkEvent i6 s6, e.mkEvent iMin7 s7,
              e.mkEvent iTail0 s8, e.mkEvent iTail1 sT1, e.mkEvent iTail2 sT2, e.mkEvent iTail3 sT3, e.mkEvent iTail4 sT4].flatMap Event.accesses).filter
              fun da => da.write == false).flatMap DataAccess.addresses).filter
            (fun p => !decide (Contract.stack e p) && !decide (image e p)) =
          (DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + BitVec.ofNat 64 (finalizedCheckpointEpochOffset a.preset), 8⟩).filter
            (fun p => !decide (Contract.stack e p) && !decide (image e p)) := by
        simp only [hMkEv, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
          i5, i6, iMin7, iTail0, iTail1, iTail2, iTail3, iTail4,
          dataAccesses, Arm64.MemWidth.bytes,
          List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          beq_self_eq_true, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append, List.append_nil, List.filter_append]
        have hea5 : (evalAddrMode fc0 (.Offset .sp 16#64)).1 = e.state.sp - 32#64 := by
          simp [evalAddrMode, State.readReg64, hfc0_sp, bv_sub48_add_16]
        have hea6 : (evalAddrMode s6 (.Offset .sp 32#64)).1 = e.state.sp - 16#64 := by
          simp [evalAddrMode, State.readReg64, hs6_sp, bv_sub48_add_32]
        have heaT3 : (evalAddrMode sT3 (.PostIndex .sp 48#64)).1 = e.state.sp - 48#64 := by
          simp [evalAddrMode, State.readReg64, hsT3_sp]
        rw [hea5, hea6, hea7, heaT3, show e.state.sp - 32#64 + 8#64 = e.state.sp - 24#64 from by bv_omega,
          bv_sub48_add_8, ← hfin_addr_eq]
        rw [(hstk_flt 32 (by omega) (by omega)).1, (hstk_flt 24 (by omega) (by omega)).1,
          (hstk_flt 16 (by omega) (by omega)).1, (hstk_flt 48 (by omega) (by omega)).1,
          (hstk_flt 40 (by omega) (by omega)).1]
        simp only [List.nil_append, List.append_nil]
      rw [hrAfter, List.nil_append, ← List.filter_append]
    have hwrites_eq : dataBytes e true evs = DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ := by
      unfold dataBytes; rw [hevs_def]; dsimp only [evsAfter]
      simp only [List.flatMap_append, List.filter_append]
      have hwPre :
          ((([e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4].flatMap Event.accesses).filter
            fun da => da.write == true).flatMap DataAccess.addresses).filter
            (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] := by
        simp only [hMkEv, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
          i0, i1, i2, i3, i4,
          dataAccesses, Arm64.MemWidth.bytes,
          List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil, List.filter_append]
        have hea0 : (evalAddrMode e.state (.PreIndex .sp (-48#64))).1 = e.state.sp - 48#64 := by
          simp only [evalAddrMode, State.readReg64]; bv_omega
        have hea2 : (evalAddrMode s2 (.Offset .sp 16#64)).1 = e.state.sp - 32#64 := by
          simp [evalAddrMode, State.readReg64, hs2_sp, bv_sub48_add_16]
        rw [hea0, hea2, bv_sub48_add_8, show e.state.sp - 32#64 + 8#64 = e.state.sp - 24#64 from by bv_omega]
        rw [(hstk_flt 48 (by omega) (by omega)).2, (hstk_flt 40 (by omega) (by omega)).2,
          (hstk_flt 32 (by omega) (by omega)).2, (hstk_flt 24 (by omega) (by omega)).2]
        simp
      have hwAfter :
          ((([e.mkEvent i5 fc0, e.mkEvent i6 s6, e.mkEvent iMin7 s7,
              e.mkEvent iTail0 s8, e.mkEvent iTail1 sT1, e.mkEvent iTail2 sT2, e.mkEvent iTail3 sT3, e.mkEvent iTail4 sT4].flatMap Event.accesses).filter
              fun da => da.write == true).flatMap DataAccess.addresses).filter
            (fun p => !decide (Contract.stack e p) && !decide (image e p)) =
          DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ := by
        simp only [hMkEv, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
          i5, i6, iMin7, iTail0, iTail1, iTail2, iTail3, iTail4,
          dataAccesses, Arm64.MemWidth.bytes,
          List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          beq_self_eq_true, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append, List.append_nil]
        rw [show (evalAddrMode sT1 (.Offset (.gpr 1#5) 0#64)).1 = BitVec.ofNat 64 a.out from by
          simp [evalAddrMode, show sT1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out from by
            rw [hsT1_def]; dsimp only [iTail0, Arm64.Program.evalInst, execInstWithSvc, execAddSubShift]
            rw [readReg64_advancePC]
            exact (writeReg64_readReg64_diff s8 2#5 1#5 _ (by decide)).trans hs8_x1, BitVec.add_zero]]
        exact hout_flt
      rw [hwPre, hC0_wrs_flt, hwAfter]; simp
    have hStackUse : stackUse e evs ≤ 112 := by
      apply stackUse_le_of_all
      intro ev hev
      rw [hevs_def] at hev; dsimp only [evsAfter] at hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev0 | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · rw [show (e.mkEvent i0 e.state).low = e.state.sp from by rw [hMkEv]; rfl]; exact bv_sub_self_le112 e.state.sp
      · rw [show (e.mkEvent i1 s1).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs1_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent i2 s2).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs2_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent i3 s3).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs3_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent i4 s4).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs4_sp]; exact bv_sub_diff_sub48 e.state.sp
      · exact hC0_stk_low ev hev0
      · rw [show (e.mkEvent i5 fc0).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hfc0_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent i6 s6).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs6_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iMin7 s7).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs7_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iTail0 s8).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hs8_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iTail1 sT1).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hsT1_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iTail2 sT2).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hsT2_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iTail3 sT3).low = e.state.sp - 48#64 from by rw [hMkEv]; exact hsT3_sp]; exact bv_sub_diff_sub48 e.state.sp
      · rw [show (e.mkEvent iTail4 sT4).low = e.state.sp from by rw [hMkEv]; exact hsT4_sp]; exact bv_sub_self_le112 e.state.sp
    have hRes : spec.result m a (sFinal.readReg64 (argReg 0)).toNat (fun p => sFinal.mem.read8 p) := by
      rw [show (spec.result : Lantern.Reference.Memory → Args → Nat → Lantern.Reference.Memory → Prop) = result from rfl,
        result_iff hfin_le]
      refine ⟨by rw [hsF_x0]; rfl, ?_⟩
      have hread_eq := Mem.read64_toNat_eq_u64At sFinal.mem (fun p => sFinal.mem.read8 p) (fun _ => rfl) a.out
      have hsub_lt : GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state < 2 ^ 64 := by
        have := GetPreviousEpoch.ref_lt a.preset m a.state; omega
      refine ⟨hsub_lt, ?_⟩
      change u64At (fun p => sFinal.mem.read8 p) a.out =
        GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state
      rw [← hread_eq, hsF_out_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt]
    have hG : spec.Guarantees .arm64 stepBound (Contract.stack e) m a (project e sFinal evs) :=
      { result := hRes
        writes := fun p hp => by
          change p ∈ dataBytes e true evs at hp; rw [hwrites_eq] at hp
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          obtain ⟨j, hj, rfl⟩ := hp
          have hout_fit : Fits a.out 8 := hent.2.2.2.1
          exact Or.inl (by
            change Within a.out 8 _
            rw [addr_add_toNat_eq a.out j (by unfold Fits at hout_fit; omega)]
            unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega)
        reads := fun p hp => by
          change p ∈ dataBytes e false evs at hp; rw [hreads_eq] at hp
          rw [List.mem_filter] at hp
          obtain ⟨hp_in, _⟩ := hp
          simp only [List.mem_append, DataAccess.addresses, List.mem_map, List.mem_range] at hp_in
          have hmin : 56 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
          have hfin_off_bound : finalizedCheckpointEpochOffset a.preset + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by
            cases a.preset <;> decide
          rcases hp_in with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact Or.inl (by
              change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
              rw [show BitVec.ofNat 64 a.state + 48#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (a.state + 48 + j) from by
                rw [addr_add_toNat_eq a.state 48 (by unfold Fits at hst_fit; omega),
                    addr_add_toNat_eq (a.state + 48) j (by unfold Fits at hst_fit; omega)]]
              unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hst_fit; omega)]; omega)
          · exact Or.inl (by
              change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
              rw [hfin_addr_eq, addr_add_toNat_eq (a.state + finalizedCheckpointEpochOffset a.preset) j
                (by unfold Fits at hst_fit; omega)]
              unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hst_fit; omega)]; omega)
        unchanged := fun q hnw _ hns => by
          change sFinal.mem.read8 q = m q
          rw [hsF_out_eq q hnw, hs8_mem, hfc0_out_e q hns, hadm.memory q]
        rollback := fun hne => absurd (by change (sFinal.readReg64 (argReg 0)).toNat = Status.OK; rw [hsF_x0]; rfl) hne
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          change c ∈ calls e evs at hc; rw [hcalls] at hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl <;> (dsimp only [spec]; decide)
        stack := by change stackUse e evs ≤ 112; exact hStackUse
        steps := by change evs.length ≤ stepBound m a; rw [hlen]; simp [stepBound, hp]
        effects := rfl }
    refine ⟨sFinal, evs, hwAll, hG, ⟨hsF_pc, hsF_sp, hsF_cs, hsF_x18⟩, ?_, ?_, ?_, ?_⟩
    · rw [← hp]; exact hreads_eq
    · exact hwrites_eq
    · exact hcalls
    · simpa [hp] using hlen

/-! ### Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨f, evs, hw, hG, hRet, _, _, _, _⟩ := eval_fn e m a ent adm
  refine ⟨⟨f, project e f evs, evs, hw, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hrun'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw' hw
  rw [hrun']
  exact ⟨hG, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ hsp _ hEx₁ hEx₂
  change Lantern.Proofs.ARM64.Contract.Env at e₁ e₂
  obtain ⟨f₁', evs₁, hw₁, _, _, hreads₁, hwrites₁, hcalls₁, hsteps₁⟩ := eval_fn e₁ m₁ a ent₁ adm₁
  obtain ⟨f₂', evs₂, hw₂, _, _, hreads₂, hwrites₂, hcalls₂, hsteps₂⟩ := eval_fn e₂ m₂ a ent₂ adm₂
  rcases hEx₁ with ⟨evs₁', hw₁', rfl⟩
  rcases hEx₂ with ⟨evs₂', hw₂', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁' hw₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂' hw₂
  have hstk_eq : ∀ p, decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) := fun p => by
    rw [decide_eq_decide]; unfold Contract.stack; rw [hsp.2.2.2.1, hsp.2.2.2.2.2.1]
  have himg_eq : ∀ p, decide (image e₁ p) = decide (image e₂ p) := fun p => by
    rw [decide_eq_decide]; unfold image; rw [hsp.1, hsp.2.1]
  have hfilt : (fun p => !decide (Contract.stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (Contract.stack e₂ p) && !decide (image e₂ p)) := by
    funext p; rw [hstk_eq p, himg_eq p]
  let f₁s : Arm64.State := f₁
  let f₂s : Arm64.State := f₂
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change dataBytes e₁ false evs₁' = dataBytes e₂ false evs₂'
    rw [hreads₁, hreads₂, hfilt]
  · change dataBytes e₁ true evs₁' = dataBytes e₂ true evs₂'
    rw [hwrites₁, hwrites₂]
  · change calls e₁ evs₁' = calls e₂ evs₂'
    rw [hcalls₁, hcalls₂]
  · change evs₁'.length = evs₂'.length
    rw [hsteps₁, hsteps₂]

/-! ### Non-Vacuity Witness -/

private def wBase : BitVec 64 := 0x1000#64
private def wC0Base : BitVec 64 := 0x2000#64
private def wC1Base : BitVec 64 := 0x3000#64
private def wC2Base : BitVec 64 := 0x4000#64
private def wC3Base : BitVec 64 := 0x5000#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := { preset := .minimal, state := 0x100000, out := 0x200000 }

private def wProg : Arm64.Program :=
  Arm64.Program.ofWords wBase (linkedWords .minimal wBase wC0Base)
private def wC0Prog : Arm64.Program :=
  Arm64.Program.ofWords wC0Base (c0LinkedWords wC0Base wC1Base wC2Base)
private def wC1Prog : Arm64.Program :=
  Arm64.Program.ofWords wC1Base (c1LinkedArr wC1Base wC3Base).toList
private def wC2Prog : Arm64.Program :=
  Arm64.Program.ofWords wC2Base c2Words.toList
private def wC3Prog : Arm64.Program :=
  Arm64.Program.ofWords wC3Base (c3Words .minimal).toList

private def wCalleeName (addr : BitVec 64) : String :=
  if addr == wC0Base then "lantern_get_previous_epoch"
  else if addr == wC1Base then "lantern_get_current_epoch"
  else if addr == wC2Base then "lantern_saturating_sub"
  else if addr == wC3Base then "lantern_compute_epoch_at_slot"
  else ""

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) p then some (some Perm.rw, 0#8)
      else if Within wArgs.out 8 p then some (some Perm.rw, 0#8)
      else if Within (wSp.toNat - 112) 112 p then some (some Perm.rw, 0#8)
      else if Within wC0Base.toNat 52 p then (mkCodeMem wC0Base wC0Prog).cells p
      else if Within wC1Base.toNat 24 p then (mkCodeMem wC1Base wC1Prog).cells p
      else if Within wC2Base.toNat 28 p then (mkCodeMem wC2Base wC2Prog).cells p
      else if Within wC3Base.toNat 20 p then (mkCodeMem wC3Base wC3Prog).cells p
      else (mkCodeMem wBase wProg).cells p }

private def wState : Arm64.State :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (BitVec.ofNat 64 wArgs.state)
  let s2 := s1.writeReg64 (argReg 1) (BitVec.ofNat 64 wArgs.out)
  let s3 := s2.writeReg64 (argReg 30) 0x6000#64
  let s4 := s3.writeReg64 .sp wSp
  { s4 with pc := wBase, mem := wMem, status := .Running }

private def wEnv : Contract.Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 52
    calleeName := wCalleeName
    mkEvent := mkEvent
    stackBytes := 112
    entryOffset := 0 }

private theorem wLoaded_helper (b : BitVec 64) (words : Array (BitVec 32)) (bytes_sz : Nat) (hlen : 4 * words.size = bytes_sz)
    (hb : b.toNat + bytes_sz ≤ 2 ^ 64) (halign : b.toNat % 4 = 0)
    (hagree : ∀ i : Nat, i < bytes_sz →
      wMem.cells (b + BitVec.ofNat 64 i) =
        (mkCodeMem b (Arm64.Program.ofWords b words.toList)).cells (b + BitVec.ofNat 64 i)) :
    (Arm64.Program.ofWords b words.toList).CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded b words halign (by omega)
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hic : i < bytes_sz := by
    have hcl : (Arm64.Program.ofWords b words.toList).code.length = bytes_sz := by
      rw [ofWords_code_length]; simpa using hlen
    rwa [hcl] at hi
  have hpt := hbaseLoad.2.2 i hi
  have hcell := hagree i hic
  change wMem.read8 (b + BitVec.ofNat 64 i) = _ ∧
    wMem.perm (b + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (b + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wBase (linkedArr .minimal wBase wC0Base).toList).CodeLoaded wMem
  refine wLoaded_helper wBase (linkedArr .minimal wBase wC0Base) 52 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wBase + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i; bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wBase + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wBase + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 112) 112 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wC0Base.toNat 52 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC0Base.toNat = 0x2000 from rfl]; omega
  have hc5 : ¬Within wC1Base.toNat 24 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x3000 from rfl]; omega
  have hc6 : ¬Within wC2Base.toNat 28 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC2Base.toNat = 0x4000 from rfl]; omega
  have hc7 : ¬Within wC3Base.toNat 20 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC3Base.toNat = 0x5000 from rfl]; omega
  change wMem.cells (wBase + BitVec.ofNat 64 i) = (mkCodeMem wBase wProg).cells (wBase + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4, hc5, hc6, hc7]

private theorem wC0Prog_loaded : wC0Prog.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wC0Base (Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr wC0Base wC1Base wC2Base).toList).CodeLoaded wMem
  refine wLoaded_helper wC0Base (Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr wC0Base wC1Base wC2Base) 52 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wC0Base + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
    change (0x2000#64 + BitVec.ofNat 64 i).toNat = 0x2000 + i; bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wC0Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC0Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 112) 112 (wC0Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : Within wC0Base.toNat 52 (wC0Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC0Base.toNat = 0x2000 from rfl]; omega
  change wMem.cells (wC0Base + BitVec.ofNat 64 i) = (mkCodeMem wC0Base wC0Prog).cells (wC0Base + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4]

private theorem wC1Prog_loaded : wC1Prog.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wC1Base (c1LinkedArr wC1Base wC3Base).toList).CodeLoaded wMem
  refine wLoaded_helper wC1Base (c1LinkedArr wC1Base wC3Base) 24 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wC1Base + BitVec.ofNat 64 i).toNat = 0x3000 + i := by
    change (0x3000#64 + BitVec.ofNat 64 i).toNat = 0x3000 + i; bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 112) 112 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wC0Base.toNat 52 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC0Base.toNat = 0x2000 from rfl]; omega
  have hc5 : Within wC1Base.toNat 24 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x3000 from rfl]; omega
  change wMem.cells (wC1Base + BitVec.ofNat 64 i) = (mkCodeMem wC1Base wC1Prog).cells (wC1Base + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4, hc5]

private theorem wC2Prog_loaded : wC2Prog.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wC2Base c2Words.toList).CodeLoaded wMem
  refine wLoaded_helper wC2Base c2Words 28 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wC2Base + BitVec.ofNat 64 i).toNat = 0x4000 + i := by
    change (0x4000#64 + BitVec.ofNat 64 i).toNat = 0x4000 + i; bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 112) 112 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wC0Base.toNat 52 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC0Base.toNat = 0x2000 from rfl]; omega
  have hc5 : ¬Within wC1Base.toNat 24 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x3000 from rfl]; omega
  have hc6 : Within wC2Base.toNat 28 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC2Base.toNat = 0x4000 from rfl]; omega
  change wMem.cells (wC2Base + BitVec.ofNat 64 i) = (mkCodeMem wC2Base wC2Prog).cells (wC2Base + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4, hc5, hc6]

private theorem wC3Prog_loaded : wC3Prog.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wC3Base (c3Words .minimal).toList).CodeLoaded wMem
  refine wLoaded_helper wC3Base (c3Words .minimal) 20 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wC3Base + BitVec.ofNat 64 i).toNat = 0x5000 + i := by
    change (0x5000#64 + BitVec.ofNat 64 i).toNat = 0x5000 + i; bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 112) 112 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wC0Base.toNat 52 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC0Base.toNat = 0x2000 from rfl]; omega
  have hc5 : ¬Within wC1Base.toNat 24 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x3000 from rfl]; omega
  have hc6 : ¬Within wC2Base.toNat 28 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC2Base.toNat = 0x4000 from rfl]; omega
  have hc7 : Within wC3Base.toNat 20 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC3Base.toNat = 0x5000 from rfl]; omega
  change wMem.cells (wC3Base + BitVec.ofNat 64 i) = (mkCodeMem wC3Base wC3Prog).cells (wC3Base + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4, hc5, hc6, hc7]

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wC0Base, wC1Base, wC2Base, wC3Base, rfl,
    (by unfold CallReach callImm; decide), (by unfold CallReach callImm; decide),
    (by unfold CallReach callImm; decide), (by unfold c1CallReach CallReach callImm; decide),
    (by decide), (by decide), (by decide), (by decide),
    wC0Prog_loaded, wC1Prog_loaded, wC2Prog_loaded, wC3Prog_loaded,
    ?_, ?_, ?_, ?_⟩
  · intro addr h1 h2
    unfold Within at h1; unfold Contract.stack at h2
    change 0x2000 ≤ addr.toNat ∧ addr.toNat < 0x2000 + 52 at h1
    change 0x400000 - 112 ≤ addr.toNat ∧ addr.toNat < 0x400000 at h2; omega
  · intro addr h1 h2
    unfold Within at h1; unfold Contract.stack at h2
    change 0x3000 ≤ addr.toNat ∧ addr.toNat < 0x3000 + 24 at h1
    change 0x400000 - 112 ≤ addr.toNat ∧ addr.toNat < 0x400000 at h2; omega
  · intro addr h1 h2
    unfold Within at h1; unfold Contract.stack at h2
    change 0x4000 ≤ addr.toNat ∧ addr.toNat < 0x4000 + 28 at h1
    change 0x400000 - 112 ≤ addr.toNat ∧ addr.toNat < 0x400000 at h2; omega
  · intro addr h1 h2
    unfold Within at h1; unfold Contract.stack at h2
    change 0x5000 ≤ addr.toNat ∧ addr.toNat < 0x5000 + 20 at h1
    change 0x400000 - 112 ≤ addr.toNat ∧ addr.toNat < 0x400000 at h2; omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let m : Lantern.Reference.Memory := fun p => wMem.read8 p
  have hfin_zero : finalizedEpoch .minimal m wArgs.state = 0 := by
    have hread : ∀ j < 8, m (addr (wArgs.state + finalizedCheckpointEpochOffset .minimal + j)) = 0#8 := fun j hj => by
      have hw : Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal)
          (addr (wArgs.state + finalizedCheckpointEpochOffset .minimal + j)) := by
        unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes finalizedCheckpointEpochOffset addr
        dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      change wMem.read8 _ = 0#8; simp [Arm64.Memory.read8, wMem, hw]
    unfold finalizedEpoch u64At finalizedCheckpointEpochOffset readLE byteAt
    change (readLE m (0x100000 + 0x1bc0) 8) = 0
    have h0 := hread 0 (by omega); have h1 := hread 1 (by omega); have h2 := hread 2 (by omega)
    have h3 := hread 3 (by omega); have h4 := hread 4 (by omega); have h5 := hread 5 (by omega)
    have h6 := hread 6 (by omega); have h7 := hread 7 (by omega)
    unfold finalizedCheckpointEpochOffset wArgs at h0 h1 h2 h3 h4 h5 h6 h7
    dsimp only at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [readLE, byteAt]
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  refine ⟨wEnv, m, wArgs, ?_, ⟨⟨⟨.minimal, wCalleePreset⟩, ?_⟩, wCalleePreset⟩⟩
  · refine ⟨by decide, by unfold Fits wArgs GetCurrentEpoch.beaconStateMinBytes; decide, by decide,
      by unfold Fits wArgs; decide, ?_, ?_⟩
    · exact Or.inr (by unfold wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; omega)
    · change finalizedEpoch .minimal m wArgs.state ≤ _
      rw [hfin_zero]; exact Nat.zero_le _
  · refine
      { loaded := wProg_loaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          simp only [argsList, Lantern.Reference.GetFinalityDelay.argsList, List.length_cons, List.length_nil] at hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide +revert
        argFit := fun x hx => by
          simp only [argsList, Lantern.Reference.GetFinalityDelay.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hst => by
          unfold Contract.stack at hst; change 0x400000 - 112 ≤ p.toNat ∧ p.toNat < 0x400000 at hst
          refine ⟨?_, ?_, ?_⟩
          · unfold image Within; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 52); omega
          · intro hr
            change Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes wArgs.preset) p at hr
            unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes at hr; dsimp only at hr; omega
          · change ¬Within wArgs.out 8 p; unfold Within wArgs; dsimp only; omega
        dataApart := fun p hw him => by
          change Within wArgs.out 8 p at hw; unfold Within wArgs at hw; dsimp only at hw
          unfold image Within at him; change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 52 at him; omega
        stackPerm := fun p hst => by
          unfold Contract.stack at hst; change 0x400000 - 112 ≤ p.toNat ∧ p.toNat < 0x400000 at hst
          have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) p := by
            unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; omega
          have hc2 : ¬Within wArgs.out 8 p := by unfold Within wArgs; dsimp only; omega
          have hst' : Within (wSp.toNat - 112) 112 p := by
            unfold Within; change 0x400000 - 112 ≤ p.toNat ∧ p.toNat < 0x400000; exact hst
          have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
            simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hc1, hc2, hst', ite_false, ite_true]
            exact ⟨rfl, rfl⟩
          simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
          exact ⟨rfl, rfl⟩
        readPerm := fun p hr => by
          change Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes wArgs.preset) p at hr
          have hp' : Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) p := hr
          have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
            simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hp', ite_true]
            exact ⟨rfl, rfl⟩
          simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            wEnv, wState, hmemRw.1, hmemRw.2]
          rfl
        writePerm := fun p hw => by
          change Within wArgs.out 8 p at hw
          have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) p := by
            unfold Within wArgs at hw ⊢; unfold GetCurrentEpoch.beaconStateMinBytes; dsimp only at hw ⊢; omega
          have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
            simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hw, hc1, ite_false, ite_true]
            exact ⟨rfl, rfl⟩
          simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
          exact ⟨rfl, rfl⟩ }

end Lantern.Proofs.ARM64.lantern_get_finality_delay

namespace Lantern.ARM64.lantern_get_finality_delay

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetFinalityDelay.Args :=
  Lantern.Proofs.ARM64.lantern_get_finality_delay.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetFinalityDelay.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_finality_delay.stepBound

theorem equal : Lantern.Reference.GetFinalityDelay.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_finality_delay.equal

theorem publicTrace : Lantern.Reference.GetFinalityDelay.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_finality_delay.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetFinalityDelay.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_finality_delay.nonVacuity

end Lantern.ARM64.lantern_get_finality_delay
