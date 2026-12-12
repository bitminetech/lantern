import LanternReference.IsInInactivityLeak
import LanternModels.ARM64
import LanternModels.ARM64.lantern_is_in_inactivity_leakImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_get_finality_delay.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal equivalence proof for `lantern_is_in_inactivity_leak`.
Composes `_root_.Lantern.ARM64.lantern_get_finality_delay.equal` across the `bl`
relocation site in `bytes0` (52 bytes / 13 words, identical across all forks and presets).
-/
noncomputable section

namespace Lantern.Proofs.ARM64.lantern_is_in_inactivity_leak

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_in_inactivity_leak
open Lantern.Reference
open Lantern.Reference.IsInInactivityLeak
open Lantern.Contract
open Lantern.Proofs.ARM64
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

abbrev spec := Lantern.Reference.IsInInactivityLeak.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.IsInInactivityLeak.argsList a

def stepBound : Lantern.Reference.Memory → Args → Nat :=
  fun _ a => if a.preset = .mainnet then 59 else 57

abbrev mkEvent := Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent

def linkedArr (base fdBase : BitVec 64) : Array (BitVec 32) := #[
  words0[0], words0[1], words0[2], words0[3],
  blWord (callImm (base + 16#64) fdBase),
  words0[5], words0[6], words0[7], words0[8], words0[9],
  words0[10], words0[11], words0[12]
]

def linkedWords (base fdBase : BitVec 64) : List (BitVec 32) :=
  (linkedArr base fdBase).toList

abbrev fdWords (p : Preset) := Lantern.Proofs.ARM64.lantern_get_finality_delay.presetWords p
abbrev fdBytes (p : Preset) := Lantern.Proofs.ARM64.lantern_get_finality_delay.presetBytes p
abbrev fdLinkedArr := Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedArr
abbrev fdLinkedWords := Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords
abbrev c0Words := Lantern.Models.ARM64.lantern_get_previous_epoch.words0
abbrev c0LinkedWords := Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedWords
abbrev c1LinkedArr := Lantern.Proofs.ARM64.lantern_get_current_epoch.linkedArr
abbrev c1CallImm := callImm
abbrev c1CallReach := CallReach
abbrev c2Words := Lantern.Models.ARM64.lantern_saturating_sub.words0
abbrev c3Words (p : Preset) := Lantern.ARM64.lantern_compute_epoch_at_slot.presetWords p

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ fdBase c0Base c1Base c2Base c3Base : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords e.base fdBase) ∧
    CallReach (e.base + 16#64) fdBase ∧
    CallReach (fdBase + 16#64) c0Base ∧
    CallReach (c0Base + 16#64) c1Base ∧
    CallReach (c0Base + 40#64) c2Base ∧
    c1CallReach (c1Base + 12#64) c3Base ∧
    e.calleeName fdBase = "lantern_get_finality_delay" ∧
    e.calleeName c0Base = "lantern_get_previous_epoch" ∧
    e.calleeName c1Base = "lantern_get_current_epoch" ∧
    e.calleeName c2Base = "lantern_saturating_sub" ∧
    e.calleeName c3Base = "lantern_compute_epoch_at_slot" ∧
    (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded e.state.mem ∧
    (∀ addr, Within fdBase.toNat (fdBytes p).size addr → ¬Contract.stack e addr) ∧
    (∀ addr, Within c0Base.toNat 52 addr → ¬Contract.stack e addr) ∧
    (∀ addr, Within c1Base.toNat 24 addr → ¬Contract.stack e addr) ∧
    (∀ addr, Within c2Base.toNat 28 addr → ¬Contract.stack e addr) ∧
    (∀ addr, Within c3Base.toNat 20 addr → ¬Contract.stack e addr)

def fixEnv (e : Contract.Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ### Decoded Caller Instructions -/

private def i0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-32#64))
private def i1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2 : Arm64.Instr := .str .X64 (.gpr 1#5) (.Offset .sp 16#64)
private def i3 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 24#12 false
private def i5 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset .sp 24#64)
private def i6 : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 2#5) 4#12 false
private def i7 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 2#5) .xzr .xzr .LS
private def i8 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset .sp 16#64)
private def i9 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def i10 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i11 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64)
private def i12 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_0 : decode words0[0]! = some i0 := by decide
private theorem dec_1 : decode words0[1]! = some i1 := by decide
private theorem dec_2 : decode words0[2]! = some i2 := by decide
private theorem dec_3 : decode words0[3]! = some i3 := by decide
private theorem dec_5 : decode words0[5]! = some i5 := by decide
private theorem dec_6 : decode words0[6]! = some i6 := by decide
private theorem dec_7 : decode words0[7]! = some i7 := by decide
private theorem dec_8 : decode words0[8]! = some i8 := by decide
private theorem dec_9 : decode words0[9]! = some i9 := by decide
private theorem dec_10 : decode words0[10]! = some i10 := by decide
private theorem dec_11 : decode words0[11]! = some i11 := by decide
private theorem dec_12 : decode words0[12]! = some i12 := by decide

/-! ### Decoded `lantern_get_finality_delay` Instructions -/

private def fd_i0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
private def fd_i1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def fd_i2 : Arm64.Instr := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
private def fd_i3 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 0x20#12 false
private def fd_i5 : Arm64.Instr := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
private def fd_i6 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset .sp 32#64)
private def fd_iMain7 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x01c0#16 0
private def fd_iMain8 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x0029#16 16
private def fd_iMain9 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
private def fd_iMin7 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0x1bc0#64)
private def fd_iTail0 : Arm64.Instr := .addSubShift .W64 .SUB (.gpr 2#5) (.gpr 2#5) (.gpr 3#5) .LSL 0
private def fd_iTail1 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def fd_iTail2 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def fd_iTail3 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
private def fd_iTail4 : Arm64.Instr := .ret (.gpr 30#5)

private theorem fd_dec_w0_0 : decode (fdWords .mainnet)[0]! = some fd_i0 := by decide
private theorem fd_dec_w0_1 : decode (fdWords .mainnet)[1]! = some fd_i1 := by decide
private theorem fd_dec_w0_2 : decode (fdWords .mainnet)[2]! = some fd_i2 := by decide
private theorem fd_dec_w0_3 : decode (fdWords .mainnet)[3]! = some fd_i3 := by decide
private theorem fd_dec_w0_5 : decode (fdWords .mainnet)[5]! = some fd_i5 := by decide
private theorem fd_dec_w0_6 : decode (fdWords .mainnet)[6]! = some fd_i6 := by decide
private theorem fd_dec_w0_7 : decode (fdWords .mainnet)[7]! = some fd_iMain7 := by decide
private theorem fd_dec_w0_8 : decode (fdWords .mainnet)[8]! = some fd_iMain8 := by decide
private theorem fd_dec_w0_9 : decode (fdWords .mainnet)[9]! = some fd_iMain9 := by decide
private theorem fd_dec_w0_10 : decode (fdWords .mainnet)[10]! = some fd_iTail0 := by decide
private theorem fd_dec_w0_11 : decode (fdWords .mainnet)[11]! = some fd_iTail1 := by decide
private theorem fd_dec_w0_12 : decode (fdWords .mainnet)[12]! = some fd_iTail2 := by decide
private theorem fd_dec_w0_13 : decode (fdWords .mainnet)[13]! = some fd_iTail3 := by decide
private theorem fd_dec_w0_14 : decode (fdWords .mainnet)[14]! = some fd_iTail4 := by decide

private theorem fd_dec_w1_0 : decode (fdWords .minimal)[0]! = some fd_i0 := by decide
private theorem fd_dec_w1_1 : decode (fdWords .minimal)[1]! = some fd_i1 := by decide
private theorem fd_dec_w1_2 : decode (fdWords .minimal)[2]! = some fd_i2 := by decide
private theorem fd_dec_w1_3 : decode (fdWords .minimal)[3]! = some fd_i3 := by decide
private theorem fd_dec_w1_5 : decode (fdWords .minimal)[5]! = some fd_i5 := by decide
private theorem fd_dec_w1_6 : decode (fdWords .minimal)[6]! = some fd_i6 := by decide
private theorem fd_dec_w1_7 : decode (fdWords .minimal)[7]! = some fd_iMin7 := by decide
private theorem fd_dec_w1_8 : decode (fdWords .minimal)[8]! = some fd_iTail0 := by decide
private theorem fd_dec_w1_9 : decode (fdWords .minimal)[9]! = some fd_iTail1 := by decide
private theorem fd_dec_w1_10 : decode (fdWords .minimal)[10]! = some fd_iTail2 := by decide
private theorem fd_dec_w1_11 : decode (fdWords .minimal)[11]! = some fd_iTail3 := by decide
private theorem fd_dec_w1_12 : decode (fdWords .minimal)[12]! = some fd_iTail4 := by decide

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

private theorem bv_sub_off_add_eq144 (sp : BitVec 64) (k j : Nat) (hk8 : 8 ≤ k) (hk : k ≤ 144) (hj : j < k)
    (h144 : 144 ≤ sp.toNat) :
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

private theorem bv_sub_off_add_lt144 (sp : BitVec 64) (k j : Nat) (hk : 8 ≤ k ∧ k ≤ 144) (hj : j < k)
    (h144 : 144 ≤ sp.toNat) :
    sp.toNat - 144 ≤ (sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j).toNat ∧
    (sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j).toNat < sp.toNat := by
  rw [bv_sub_off_add_eq144 sp k j hk.1 hk.2 hj h144]
  omega

private theorem bv_add_neg32_eq (sp : BitVec 64) : sp + (-32#64) = sp - 32#64 := by bv_omega
private theorem bv_sub32_add_8 (sp : BitVec 64) : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
private theorem bv_sub32_add_16 (sp : BitVec 64) : sp - 32#64 + 16#64 = sp - 16#64 := by bv_omega
private theorem bv_sub32_add_24 (sp : BitVec 64) : sp - 32#64 + 24#64 = sp - 8#64 := by bv_omega
private theorem bv_sub32_add_32 (sp : BitVec 64) : sp - 32#64 + 32#64 = sp := by bv_omega
private theorem bv_sub32_sub48 (sp : BitVec 64) : sp - 32#64 - 48#64 = sp - 80#64 := by bv_omega
private theorem bv_sub32_sub96 (sp : BitVec 64) : sp - 32#64 - 96#64 = sp - 128#64 := by bv_omega
private theorem bv_sub32_sub112 (sp : BitVec 64) : sp - 32#64 - 112#64 = sp - 144#64 := by bv_omega
private theorem bv_fd_sub8 (sp : BitVec 64) : sp - 32#64 - 8#64 = sp - 40#64 := by bv_omega
private theorem bv_fd_sub16 (sp : BitVec 64) : sp - 32#64 - 16#64 = sp - 48#64 := by bv_omega
private theorem bv_fd_sub24 (sp : BitVec 64) : sp - 32#64 - 24#64 = sp - 56#64 := by bv_omega
private theorem bv_fd_sub32 (sp : BitVec 64) : sp - 32#64 - 32#64 = sp - 64#64 := by bv_omega
private theorem bv_fd_sub40 (sp : BitVec 64) : sp - 32#64 - 40#64 = sp - 72#64 := by bv_omega
private theorem bv_fd_sub56 (sp : BitVec 64) : sp - 32#64 - 56#64 = sp - 88#64 := by bv_omega
private theorem bv_fd_sub64 (sp : BitVec 64) : sp - 32#64 - 64#64 = sp - 96#64 := by bv_omega
private theorem bv_fd_sub72 (sp : BitVec 64) : sp - 32#64 - 72#64 = sp - 104#64 := by bv_omega
private theorem bv_fd_sub80 (sp : BitVec 64) : sp - 32#64 - 80#64 = sp - 112#64 := by bv_omega
private theorem bv_fd_sub88 (sp : BitVec 64) : sp - 32#64 - 88#64 = sp - 120#64 := by bv_omega
private theorem bv_fd_sub104 (sp : BitVec 64) : sp - 32#64 - 104#64 = sp - 136#64 := by bv_omega
private theorem bv_sub_diff_sub32 (sp : BitVec 64) : (sp - (sp - 32#64)).toNat ≤ 144 := by bv_omega
private theorem bv_sub_diff_sub80 (sp : BitVec 64) : (sp - (sp - 80#64)).toNat ≤ 144 := by bv_omega
private theorem bv_sub_diff_sub128 (sp : BitVec 64) : (sp - (sp - 128#64)).toNat ≤ 144 := by bv_omega
private theorem bv_sub_diff_sub144 (sp : BitVec 64) : (sp - (sp - 144#64)).toNat ≤ 144 := by bv_omega
private theorem bv_sub_self_le144 (sp : BitVec 64) : (sp - sp).toNat ≤ 144 := by bv_omega

private theorem sp_sub32_aligned16 (sp : BitVec 64) (h16 : sp.toNat % 16 = 0) (h32 : 32 ≤ sp.toNat) :
    (sp - 32#64).toNat % 16 = 0 := by
  have hsub : (sp - 32#64).toNat = sp.toNat - 32 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64)]
    have := sp.isLt; omega
  rw [hsub]; omega

private theorem sp_sub8_aligned8 (sp : BitVec 64) (h16 : sp.toNat % 16 = 0) (h8 : 8 ≤ sp.toNat) :
    ((sp - 8#64) &&& 7#64) = 0#64 := by
  have hsub : (sp - 8#64).toNat = sp.toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)]
    have := sp.isLt; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, hsub]
  change (sp.toNat - 8) % 8 = 0
  omega

private theorem sub_carry64_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_not]; exact Nat.mod_eq_of_lt (by omega)
  have hsum1 : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hy65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, show (1#65 : BitVec 65).toNat = 1 from rfl, hsum1,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.msb_eq_decide, sub_carry64_sum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem addWithCarry64_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64; dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x = y)
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [BitVec.truncate]
    have hx := x.isLt; have hy := y.isLt
    rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub,
      show 2 ^ 64 + x.toNat - y.toNat = 2 ^ 64 - y.toNat + x.toNat by omega]
  rw [hres]
  by_cases h : x = y
  · subst h; simp
  · have hne : x - y ≠ 0#64 := fun heq => h (by bv_omega)
    simp [h, beq_false_of_ne hne]

private theorem cond_ls_cmp (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, addWithCarry64_sub_c, addWithCarry64_sub_z]
  by_cases hle : x.toNat ≤ y.toNat
  · by_cases heq : x = y
    · subst heq; simp
    · have hnot : ¬(y.toNat ≤ x.toNat) := fun h =>
        heq (BitVec.eq_of_toNat_eq (Nat.le_antisymm hle h))
      simp [hle, hnot]
  · have hge : y.toNat ≤ x.toNat := by omega
    have hne : x ≠ y := fun h => hle (by subst h; omega)
    simp [hle, hge, hne]

private theorem fd_linkedArr_mainnet_get (base c0Base : BitVec 64) (k : Nat) (hk : k < 5) :
    (fdLinkedArr .mainnet base c0Base)[10 + k]! = (fdWords .mainnet)[10 + k]! := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem fd_linkedArr_minimal_get (base c0Base : BitVec 64) (k : Nat) (hk : k < 5) :
    (fdLinkedArr .minimal base c0Base)[8 + k]! = (fdWords .minimal)[8 + k]! := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem fd_linkedArr_size (p : Preset) (base c0Base : BitVec 64) :
    (fdLinkedArr p base c0Base).size = if p = .mainnet then 15 else 13 := by
  cases p <;> rfl

private theorem caller_linkedArr_size (base fdBase : BitVec 64) :
    (linkedArr base fdBase).size = 13 := rfl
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
    (∀ q, (∀ j < 8, q ≠ s.readReg64 (argReg 2) + BitVec.ofNat 64 j) → f.mem.read8 q = s.mem.read8 q) ∧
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
                     (∀ q, s.mem.perm q = some Perm.rx → s5.mem.read8 q = s.mem.read8 q) ∧
                     (∀ q, (∀ j < 8, q ≠ s.readReg64 (argReg 2) + BitVec.ofNat 64 j) → s5.mem.read8 q = s.mem.read8 q)) := by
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
                      refine ⟨by simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs4_pc]; bv_omega,
                        by simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]; exact hs4_sp,
                        by simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]; exact hs4_lr, ?_, ?_, ?_, ?_, ?_⟩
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
                      · intro q hq
                        simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs4_mem]
                        exact read8_write64_outside s.mem _ _ q (fun j hj => by rw [hs4_x2]; exact hq j hj)
                rcases hstep5 with hnr5 | ⟨hs5_pc, hs5_sp, hs5_lr, hs5_load, hs5_perm, hs5_lazy, hs5_rx, hs5_mem_eq⟩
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
                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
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
                      · intro q hq; change (prog.evalInst (.ret (.gpr 30#5)) s6).mem.read8 q = s.mem.read8 q
                        rw [show (prog.evalInst (.ret (.gpr 30#5)) s6).mem = s6.mem from rfl, hs6_mem]
                        exact hs5_mem_eq q hq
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
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized, hpc]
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
private theorem bv_sub64_add_off (sp : BitVec 64) (a b : Nat) (j : Nat) (h : a + b = 64) :
    sp - BitVec.ofNat 64 a + BitVec.ofNat 64 j = sp - 64#64 + BitVec.ofNat 64 (b + j) := by
  have h1 : BitVec.ofNat 64 a = 64#64 - BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega))]
    simp [BitVec.toNat_ofNat]; omega
  rw [h1]; bv_omega

set_option maxHeartbeats 1600000 in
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
    (hx1_no_lr : ∀ j < 8, ∀ k < 8, s.readReg64 (argReg 1) + BitVec.ofNat 64 j ≠ s.sp - 40#64 + BitVec.ofNat 64 k)
    (hw : DWalk (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)) mkEvent 0 s f evs) :
    (∀ q, f.mem.perm q = s.mem.perm q) ∧
    (∀ q, s.mem.isLazyFree q = false → f.mem.isLazyFree q = false) ∧
    (∀ q, s.mem.perm q = some Perm.rx → f.mem.read8 q = s.mem.read8 q) ∧
    f.pc = s.readReg64 (argReg 30) ∧
    f.sp = s.sp ∧
    (∀ q, (∀ j < 8, q ≠ s.readReg64 (argReg 1) + BitVec.ofNat 64 j) →
          (∀ k < 64, q ≠ s.sp - 64#64 + BitVec.ofNat 64 k) →
          f.mem.read8 q = s.mem.read8 q) ∧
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
               s1.mem.read8 q = s.mem.read8 q) ∧
         s1.mem.read64 (s.sp - 40#64) = s.readReg64 (argReg 30)) := by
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
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized, hpc]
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
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            rw [bv_sub48_add_8, read64_write64]; rfl
    rcases hstep1 with hnr1 | ⟨hs1_pc, hs1_sp, hs1_x0, hs1_x1, hs1_l0, hs1_l1, hs1_l2, hs1_l3, hs1_perm, hs1_lazy, hs1_rx, hs1_mem_eq, hs1_read30⟩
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
               s3.mem.read64 (s.sp - 32#64) = s.readReg64 (argReg 1) ∧
               (∀ q, (∀ j < 8, q ≠ s.sp - 32#64 + BitVec.ofNat 64 j) → s3.mem.read8 q = s1.mem.read8 q)) := by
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
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
                · intro q hq
                  simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs2_mem]
                  exact read8_write64_outside _ _ _ _ hq
          rcases hstep3 with hnr3 | ⟨hs3_pc, hs3_sp, hs3_x0, hs3_l0, hs3_l1, hs3_l2, hs3_l3, hs3_perm, hs3_lazy, hs3_rx, hs3_saved_out, hs3_mem_eq⟩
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
                         s7.mem.read64 (s.sp - 32#64) = s.readReg64 (argReg 1) ∧
                         (∀ q, (∀ j < 8, q ≠ s.sp - 16#64 + BitVec.ofNat 64 j) → s7.mem.read8 q = fc1.mem.read8 q)) := by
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
                          refine ⟨?_, hs6_sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
                          · intro q hq
                            simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact read8_write64_outside _ _ _ _ hq
                    rcases hstep7 with hnr7 | ⟨hs7_pc, hs7_sp, hs7_l0, hs7_l2, hs7_perm, hs7_lazy, hs7_rx, hs7_read_out, hs7_mem_eq⟩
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
                          have hs9_pc : s9.pc = c0Base + 36#64 := by rw [hs9_eq]; change s8.pc + 4#64 = c0Base + 36#64; rw [hs8_pc, BitVec.add_assoc]; rfl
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
                                  refine ⟨by change s9.mem = s7.mem; exact hs9_mem, ?_, by change s9.sp = s.sp - 48#64; exact hs9_sp, ?_, ?_, ?_⟩
                                  · change s9.pc + 4#64 = c0Base + 40#64; rw [hs9_pc, BitVec.add_assoc]; rfl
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
                                obtain ⟨hc2_perm, hc2_lazy, hc2_rx, hc2_pc, hc2_sp, hc2_mem_eq, hc2_len, hc2_tgt, hc2_low, hc2_rd, hc2_wr⟩ :=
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
                                  have hfc2_mem_out : ∀ q,
                                      (∀ j < 8, q ≠ s.readReg64 (argReg 1) + BitVec.ofNat 64 j) →
                                      (∀ k < 64, q ≠ s.sp - 64#64 + BitVec.ofNat 64 k) →
                                      fc2.mem.read8 q = s.mem.read8 q := fun q hqx1 hqstk => by
                                    have hc2_out : fc2.mem.read8 q = s11.mem.read8 q := by
                                      apply hc2_mem_eq; intro j hj
                                      change q ≠ s11.readReg64 (.gpr 2#5) + BitVec.ofNat 64 j
                                      rw [hs11_x2]; exact hqx1 j hj
                                    have hs7_out : s7.mem.read8 q = fc1.mem.read8 q := by
                                      apply hs7_mem_eq; intro j hj heq
                                      apply hqstk (48 + j) (by omega)
                                      rw [heq, bv_sub64_add_off s.sp 16 48 j rfl]
                                    have hc1_out : fc1.mem.read8 q = s5.mem.read8 q := by
                                      apply hc1_mem_eq
                                      · intro j hj heq; rw [show s5.readReg64 (argReg 1) = s.sp - 24#64 from by simpa [argReg] using hs5_x1] at heq; apply hqstk (40 + j) (by omega)
                                        rw [heq, bv_sub64_add_off s.sp 24 40 j rfl]
                                      · intro j hj heq; rw [hs5_sp, bv_sub48_sub16] at heq; apply hqstk j (by omega)
                                        rw [heq, bv_sub64_add_off s.sp 64 0 j rfl, Nat.zero_add]
                                      · intro j hj heq; rw [hs5_sp, bv_c0_sub48_sub8] at heq; apply hqstk (8 + j) (by omega)
                                        rw [heq, bv_sub64_add_off s.sp 56 8 j rfl]
                                    have hs3_out : s3.mem.read8 q = s1.mem.read8 q := by
                                      apply hs3_mem_eq; intro j hj heq
                                      apply hqstk (32 + j) (by omega)
                                      rw [heq, bv_sub64_add_off s.sp 32 32 j rfl]
                                    have hs1_out : s1.mem.read8 q = s.mem.read8 q := by
                                      apply hs1_mem_eq
                                      · intro j hj heq; apply hqstk (16 + j) (by omega); rw [heq, bv_sub64_add_off s.sp 48 16 j rfl]
                                      · intro j hj heq; apply hqstk (24 + j) (by omega); rw [heq, bv_sub64_add_off s.sp 40 24 j rfl]
                                    rw [hc2_out, hs11_mem, hs7_out, hc1_out, hs5_mem, hs3_out, hs1_out]
                                  have hfc2_read30 : fc2.mem.read64 (s.sp - 40#64) = s.readReg64 (argReg 30) := by
                                    have hsame : ∀ j < 8, fc2.mem.read8 (s.sp - 40#64 + BitVec.ofNat 64 j) =
                                        s1.mem.read8 (s.sp - 40#64 + BitVec.ofNat 64 j) := fun j hj => by
                                      have h1 : fc2.mem.read8 (s.sp - 40#64 + BitVec.ofNat 64 j) =
                                          s11.mem.read8 (s.sp - 40#64 + BitVec.ofNat 64 j) := by
                                        apply hc2_mem_eq; intro k hk heq
                                        rw [show s11.readReg64 (argReg 2) = s.readReg64 (argReg 1) from by simpa [argReg] using hs11_x2] at heq; exact hx1_no_lr k hk j hj heq.symm
                                      have h2 : s7.mem.read8 (s.sp - 40#64 + BitVec.ofNat 64 j) =
                                          fc1.mem.read8 (s.sp - 40#64 + BitVec.ofNat 64 j) := by
                                        apply hs7_mem_eq; intro k hk heq; bv_omega
                                      have h3 : fc1.mem.read8 (s.sp - 40#64 + BitVec.ofNat 64 j) =
                                          s5.mem.read8 (s.sp - 40#64 + BitVec.ofNat 64 j) := by
                                        apply hc1_mem_eq
                                        · intro k hk heq; rw [show s5.readReg64 (argReg 1) = s.sp - 24#64 from by simpa [argReg] using hs5_x1] at heq; bv_omega
                                        · intro k hk heq; rw [hs5_sp, bv_sub48_sub16] at heq; bv_omega
                                        · intro k hk heq; rw [hs5_sp, bv_c0_sub48_sub8] at heq; bv_omega
                                      have h4 : s3.mem.read8 (s.sp - 40#64 + BitVec.ofNat 64 j) =
                                          s1.mem.read8 (s.sp - 40#64 + BitVec.ofNat 64 j) := by
                                        apply hs3_mem_eq; intro k hk heq; bv_omega
                                      rw [h1, hs11_mem, h2, h3, hs5_mem, h4]
                                    rw [← hs1_read30]
                                    unfold Arm64.Memory.read64; dsimp only
                                    have h0 := hsame 0 (by omega)
                                    rw [show s.sp - 40#64 + 0#64 = s.sp - 40#64 + BitVec.ofNat 64 0 from rfl,
                                      h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
                                      hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
                                  have hstep12 : s12.status ≠ .Running ∨
                                      (s12.mem = fc2.mem ∧ s12.pc = c0Base + 48#64 ∧ s12.sp = s.sp ∧
                                       s12.readReg64 (.gpr 30#5) = s.readReg64 (argReg 30)) := by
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
                                        refine ⟨rfl, ?_, ?_, ?_⟩
                                        · change fc2.pc + 4#64 = c0Base + 48#64
                                          rw [hfc2_pc, BitVec.add_assoc]; rfl
                                        · simp [State.advancePC, State.writeReg64, State.writeReg]
                                        · change (((fc2.writeReg64 .sp s.sp).writeReg .W64 (.gpr 29#5) _).writeReg .W64 (.gpr 30#5) _).advancePC.readReg64 (argReg 30) = _
                                          rw [ldp_read_reg30', bv_sub48_add_8,
                                            show ∀ (m : Arm64.Memory) a, m.readSized .X64 false a = m.read64 a from fun _ _ => rfl,
                                            hfc2_read30]
                                  rcases hstep12 with hnr12 | ⟨hs12_mem, hs12_pc, hs12_sp, hs12_x30⟩
                                  · rcases hw12 with ⟨hrun12, _, _, _⟩ | ⟨hrun12, _, _, _⟩ <;> exact absurd hrun12 hnr12
                                  · -- Step 12: ret
                                    have hf12 : prog0.fetchMem s12.mem (c0Base + 48#64) = some ci12 := by
                                      rw [hs12_mem]
                                      have hf := hfAt fc2.mem ⟨12, by decide⟩ hfc2_l0
                                      dsimp only [c0Arr, Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr] at hf
                                      simpa [hdec12] using hf
                                    rcases hw12 with ⟨_, hfetch12, _, _⟩ | ⟨_, hfetch12, hinner12, _⟩
                                    · rw [hs12_pc, hf12] at hfetch12; cases hfetch12
                                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                      · intro q; change (prog0.evalInst ci12 s12).mem.perm q = s.mem.perm q
                                        rw [show (prog0.evalInst ci12 s12).mem = s12.mem from rfl, hs12_mem]
                                        exact hfc2_perm q
                                      · intro q hq; change (prog0.evalInst ci12 s12).mem.isLazyFree q = false
                                        rw [show (prog0.evalInst ci12 s12).mem = s12.mem from rfl, hs12_mem]
                                        exact hfc2_lazy q hq
                                      · intro q hrx; change (prog0.evalInst ci12 s12).mem.read8 q = s.mem.read8 q
                                        rw [show (prog0.evalInst ci12 s12).mem = s12.mem from rfl, hs12_mem]
                                        exact hfc2_rx q hrx
                                      · dsimp only [ci12, Arm64.Program.evalInst, execInstWithSvc]
                                        exact hs12_x30
                                      · exact hs12_sp
                                      · intro q hqx1 hqstk
                                        change (prog0.evalInst ci12 s12).mem.read8 q = s.mem.read8 q
                                        rw [show (prog0.evalInst ci12 s12).mem = s12.mem from rfl, hs12_mem]
                                        exact hfc2_mem_out q hqx1 hqstk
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


/-! ### `lantern_get_finality_delay` Trace Extraction (`fd_trace_info`) -/

private theorem fd_trace_tail (p : Preset) {fdBase c0Base : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hfdLoad : (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)).CodeLoaded s.mem)
    (hpc : s.pc = fdBase + (if p = .mainnet then 40#64 else 32#64))
    (hw : DWalk (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)) mkEvent 0 s f evs) :
    (∀ q, f.mem.perm q = s.mem.perm q) ∧
    (∀ q, s.mem.isLazyFree q = false → f.mem.isLazyFree q = false) ∧
    (∀ q, s.mem.perm q = some Perm.rx → f.mem.read8 q = s.mem.read8 q) ∧
    evs.length = 5 ∧
    (∀ ev ∈ evs, ev.target = none) ∧
    (∀ ev ∈ evs, ev.low = s.sp ∨ ev.low = s.sp + 48#64) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := s.sp, bytes := 8 },
       { write := false, address := s.sp + 8#64, bytes := 8 }] ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s.readReg64 (argReg 1), bytes := 8 }] := by
  let progFd := Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)
  let tailIdx : Nat := if p = .mainnet then 10 else 8
  have hfetchTail : ∀ (m' : Arm64.Memory) (k : Nat) (hk : k < 5),
      progFd.CodeLoaded m' →
      progFd.fetchMem m' (fdBase + (if p = .mainnet then 40#64 else 32#64) + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode (fdWords p)[tailIdx + k]! := fun m' k hk hm' => by
    cases hp : p with
    | mainnet =>
      have hidx : 10 + k < (fdLinkedArr .mainnet fdBase c0Base).size := by
        rw [fd_linkedArr_size]; simp; omega
      have hm'' : (Arm64.Program.ofWords fdBase (fdLinkedArr .mainnet fdBase c0Base).toList).CodeLoaded m' := by
        simpa [progFd, fdLinkedWords, Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords, hp] using hm'
      have h := fetch_word_at fdBase (fdLinkedArr .mainnet fdBase c0Base) m' hm'' ⟨10 + k, hidx⟩
      have hadd : fdBase + BitVec.ofNat 64 (4 * (10 + k)) =
          fdBase + 40#64 + BitVec.ofNat 64 (4 * k) := by bv_omega
      rw [hadd] at h
      simpa [progFd, fdLinkedWords, Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords, hp, tailIdx,
        ← getElem!_pos (fdLinkedArr .mainnet fdBase c0Base) (10 + k) hidx,
        fd_linkedArr_mainnet_get fdBase c0Base k hk] using h
    | minimal =>
      have hidx : 8 + k < (fdLinkedArr .minimal fdBase c0Base).size := by
        rw [fd_linkedArr_size]; simp; omega
      have hm'' : (Arm64.Program.ofWords fdBase (fdLinkedArr .minimal fdBase c0Base).toList).CodeLoaded m' := by
        simpa [progFd, fdLinkedWords, Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords, hp] using hm'
      have h := fetch_word_at fdBase (fdLinkedArr .minimal fdBase c0Base) m' hm'' ⟨8 + k, hidx⟩
      have hadd : fdBase + BitVec.ofNat 64 (4 * (8 + k)) =
          fdBase + 32#64 + BitVec.ofNat 64 (4 * k) := by bv_omega
      rw [hadd] at h
      simpa [progFd, fdLinkedWords, Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords, hp, tailIdx,
        ← getElem!_pos (fdLinkedArr .minimal fdBase c0Base) (8 + k) hidx,
        fd_linkedArr_minimal_get fdBase c0Base k hk] using h
  have hdec0 : Arm64.decode (fdWords p)[tailIdx + 0]! = some fd_iTail0 := by
    cases p <;> first | exact fd_dec_w0_10 | exact fd_dec_w1_8
  have hdec1 : Arm64.decode (fdWords p)[tailIdx + 1]! = some fd_iTail1 := by
    cases p <;> first | exact fd_dec_w0_11 | exact fd_dec_w1_9
  have hdec2 : Arm64.decode (fdWords p)[tailIdx + 2]! = some fd_iTail2 := by
    cases p <;> first | exact fd_dec_w0_12 | exact fd_dec_w1_10
  have hdec3 : Arm64.decode (fdWords p)[tailIdx + 3]! = some fd_iTail3 := by
    cases p <;> first | exact fd_dec_w0_13 | exact fd_dec_w1_11
  have hdec4 : Arm64.decode (fdWords p)[tailIdx + 4]! = some fd_iTail4 := by
    cases p <;> first | exact fd_dec_w0_14 | exact fd_dec_w1_12
  have hf0 : progFd.fetchMem s.mem s.pc = some fd_iTail0 := by
    have hdec0_z : Arm64.decode (fdWords p)[tailIdx]! = some fd_iTail0 := by simpa using hdec0
    rw [hpc]; simpa [hdec0_z] using hfetchTail s.mem 0 (by omega) hfdLoad
  rcases hw with ⟨_, hfetch0, hisret0, _⟩ | ⟨_, hfetch0, _, hw1⟩
  · rw [hf0] at hfetch0; cases hfetch0; simp [isReturn, fd_iTail0] at hisret0
  · rw [hf0] at hfetch0; cases hfetch0
    let s1 := progFd.evalInst fd_iTail0 s
    have hs1_eq : s1 = (s.writeReg64 (.gpr 2#5) (s.readReg64 (.gpr 2#5) - s.readReg64 (.gpr 3#5))).advancePC := by
      dsimp only [s1, fd_iTail0, Arm64.Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub]
      simp only [Bool.false_eq_true, ↓reduceIte, shiftVal, shift64]
      rw [show s.readReg .W64 (.gpr 3#5) <<< (0 % 64) = s.readReg64 (.gpr 3#5) from by
        simp [State.readReg, BitVec.shiftLeft_zero]]
      change (s.writeReg64 (.gpr 2#5) (AddWithCarry64 (s.readReg64 (.gpr 2#5)) (~~~(s.readReg64 (.gpr 3#5))) true).1).advancePC = _
      rw [addWithCarry64_not_true]
    have hs1_mem : s1.mem = s.mem := by rw [hs1_eq]; rfl
    have hs1_pc : s1.pc = fdBase + (if p = .mainnet then 40#64 else 32#64) + 4#64 := by
      rw [hs1_eq]; simp [State.advancePC, State.writeReg64, hpc]
    have hs1_sp : s1.sp = s.sp := by rw [hs1_eq]; rfl
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = s.readReg64 (argReg 1) := by
      rw [hs1_eq, readReg64_advancePC]
      exact writeReg64_readReg64_diff s 2#5 1#5 _ (by decide)
    have hf1 : progFd.fetchMem s1.mem s1.pc = some fd_iTail1 := by
      rw [hs1_pc, hs1_mem]; simpa [hdec1] using hfetchTail s.mem 1 (by omega) hfdLoad
    rcases hw1 with ⟨_, hfetch1, hisret1, _⟩ | ⟨_, hfetch1, _, hw2⟩
    · rw [hf1] at hfetch1; cases hfetch1; simp [isReturn, fd_iTail1] at hisret1
    · rw [hf1] at hfetch1; cases hfetch1
      let s2 := progFd.evalInst fd_iTail1 s1
      have hstep2 : s2.status ≠ .Running ∨
          (s2.pc = fdBase + (if p = .mainnet then 40#64 else 32#64) + 8#64 ∧ s2.sp = s.sp ∧
           progFd.CodeLoaded s2.mem ∧
           (∀ q, s2.mem.perm q = s.mem.perm q) ∧
           (∀ q, s.mem.isLazyFree q = false → s2.mem.isLazyFree q = false) ∧
           (∀ q, s.mem.perm q = some Perm.rx → s2.mem.read8 q = s.mem.read8 q)) := by
        dsimp only [s2, fd_iTail1, Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
        by_cases h1 : (!checkAddrSPAligned s1 (.Offset (.gpr 1#5) 0#64)) = true
        · left; simp [h1, State.setStatus]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          have hea : evalAddrMode s1 (.Offset (.gpr 1#5) 0#64) = (s1.readReg64 (.gpr 1#5), none) := by
            simp [evalAddrMode, BitVec.add_zero]
          rw [hea]; dsimp only
          by_cases h2 : (!s1.mem.canWrite (s1.readReg64 (.gpr 1#5)) 8) = true
          · left; simp [h2, State.setStatus]
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            have hcw : s1.mem.canWrite (s1.readReg64 (.gpr 1#5)) 8 = true := by
              by_cases ht : s1.mem.canWrite (s1.readReg64 (.gpr 1#5)) 8 = true; exact ht; exfalso; apply h2; simp [ht]
            right
            refine ⟨?_, hs1_sp, ?_, ?_, ?_, ?_⟩
            · simp [State.advancePC, State.setMem, hs1_pc]; bv_omega
            · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs1_mem]
              exact codeLoaded_write64_of_canWrite progFd s.mem _ _ hfdLoad (hs1_mem ▸ hcw)
            · intro q; simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs1_mem]
              exact perm_write64 _ _ _ _
            · intro q hq; simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs1_mem]
              exact isLazyFree_write64_false _ _ _ _ hq
            · intro q hrx; simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs1_mem]
              exact read8_write64_of_rx s.mem _ _ q (hs1_mem ▸ hcw) hrx
      rcases hstep2 with hnr2 | ⟨hs2_pc, hs2_sp, hs2_load, hs2_perm, hs2_lazy, hs2_rx⟩
      · rcases hw2 with ⟨hrun2, _, _, _⟩ | ⟨hrun2, _, _, _⟩ <;> exact absurd hrun2 hnr2
      · have hf2 : progFd.fetchMem s2.mem s2.pc = some fd_iTail2 := by
          rw [hs2_pc]; simpa [hdec2] using hfetchTail s2.mem 2 (by omega) hs2_load
        rcases hw2 with ⟨_, hfetch2, hisret2, _⟩ | ⟨_, hfetch2, _, hw3⟩
        · rw [hf2] at hfetch2; cases hfetch2; simp [isReturn, fd_iTail2] at hisret2
        · rw [hf2] at hfetch2; cases hfetch2
          let s3 := progFd.evalInst fd_iTail2 s2
          have hs3_mem : s3.mem = s2.mem := rfl
          have hs3_pc : s3.pc = fdBase + (if p = .mainnet then 40#64 else 32#64) + 12#64 := by
            dsimp only [s3, fd_iTail2, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
            simp [State.advancePC, State.writeReg, State.writeReg64, hs2_pc]; bv_omega
          have hs3_sp : s3.sp = s.sp := hs2_sp
          have hf3 : progFd.fetchMem s3.mem s3.pc = some fd_iTail3 := by
            rw [hs3_pc, hs3_mem]; simpa [hdec3] using hfetchTail s2.mem 3 (by omega) hs2_load
          rcases hw3 with ⟨_, hfetch3, hisret3, _⟩ | ⟨_, hfetch3, _, hw4⟩
          · rw [hf3] at hfetch3; cases hfetch3; simp [isReturn, fd_iTail3] at hisret3
          · rw [hf3] at hfetch3; cases hfetch3
            let s4 := progFd.evalInst fd_iTail3 s3
            have hstep4 : s4.status ≠ .Running ∨
                (s4.mem = s2.mem ∧ s4.pc = fdBase + (if p = .mainnet then 40#64 else 32#64) + 16#64 ∧
                 s4.sp = s.sp + 48#64) := by
              dsimp only [s4, fd_iTail3, Arm64.Program.evalInst, execInstWithSvc, execLdp]
              by_cases h1 : (!checkAddrSPAligned s3 (.PostIndex .sp 48#64)) = true
              · left; simp [h1, State.setStatus]
              · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                have hea : evalAddrMode s3 (.PostIndex .sp 48#64) = (s.sp, some (.sp, s.sp + 48#64)) := by
                  simp [evalAddrMode, State.readReg64, hs3_sp]
                rw [hea]; dsimp only
                by_cases h2 : (!(s3.mem.canRead s.sp 8 && s3.mem.canRead (s.sp + 8#64) 8)) = true
                · left; simp [h2, State.setStatus]
                · right; simp only [h2, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨rfl, ?_, ?_⟩
                  · change s3.pc + 4#64 = _
                    rw [hs3_pc, BitVec.add_assoc]; rfl
                  · simp [State.advancePC, State.writeReg64, State.writeReg]
            rcases hstep4 with hnr4 | ⟨hs4_mem, hs4_pc, hs4_sp⟩
            · rcases hw4 with ⟨hrun4, _, _, _⟩ | ⟨hrun4, _, _, _⟩ <;> exact absurd hrun4 hnr4
            · have hf4 : progFd.fetchMem s4.mem s4.pc = some fd_iTail4 := by
                rw [hs4_pc, hs4_mem]; simpa [hdec4] using hfetchTail s2.mem 4 (by omega) hs2_load
              rcases hw4 with ⟨_, hfetch4, _, _⟩ | ⟨_, hfetch4, hinner4, _⟩
              · rw [hf4] at hfetch4; cases hfetch4
                refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
                · intro q; change (progFd.evalInst fd_iTail4 s4).mem.perm q = s.mem.perm q
                  rw [show (progFd.evalInst fd_iTail4 s4).mem = s4.mem from rfl, hs4_mem]
                  exact hs2_perm q
                · intro q hq; change (progFd.evalInst fd_iTail4 s4).mem.isLazyFree q = false
                  rw [show (progFd.evalInst fd_iTail4 s4).mem = s4.mem from rfl, hs4_mem]
                  exact hs2_lazy q hq
                · intro q hrx; change (progFd.evalInst fd_iTail4 s4).mem.read8 q = s.mem.read8 q
                  rw [show (progFd.evalInst fd_iTail4 s4).mem = s4.mem from rfl, hs4_mem]
                  exact hs2_rx q hrx
                · intro ev hev
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
                  rcases hev with rfl | rfl | rfl | rfl | rfl <;> rfl
                · intro ev hev
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
                  rcases hev with rfl | rfl | rfl | rfl | rfl
                  · left; rfl
                  · left; exact hs1_sp
                  · left; exact hs2_sp
                  · left; exact hs3_sp
                  · right; exact hs4_sp
                · have hr0 : (mkEvent fd_iTail0 s).accesses.filter (fun da => da.write == false) = [] := rfl
                  have hr1 : (mkEvent fd_iTail1 s1).accesses.filter (fun da => da.write == false) = [] := rfl
                  have hr2 : (mkEvent fd_iTail2 s2).accesses.filter (fun da => da.write == false) = [] := rfl
                  have hr3_0 : (mkEvent fd_iTail3 s3).accesses.filter (fun da => da.write == false) =
                      [{ write := false, address := s3.sp, bytes := 8 },
                       { write := false, address := s3.sp + 8#64, bytes := 8 }] := rfl
                  have hr3 : (mkEvent fd_iTail3 s3).accesses.filter (fun da => da.write == false) =
                      [{ write := false, address := s.sp, bytes := 8 },
                       { write := false, address := s.sp + 8#64, bytes := 8 }] := by
                    rw [hr3_0, hs3_sp]
                  have hr4 : (mkEvent fd_iTail4 s4).accesses.filter (fun da => da.write == false) = [] := rfl
                  simp only [List.flatMap_cons, List.flatMap_nil, List.filter_append, List.append_nil]
                  rw [hr0, hr1, hr2, hr3, hr4]; rfl
                · have hw0 : (mkEvent fd_iTail0 s).accesses.filter (fun da => da.write == true) = [] := rfl
                  have hw1' : (mkEvent fd_iTail1 s1).accesses.filter (fun da => da.write == true) =
                      [{ write := true, address := s.readReg64 (argReg 1), bytes := 8 }] := by
                    simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
                      fd_iTail1, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, BitVec.add_zero,
                      List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte]
                    rw [hs1_x1]
                  have hw2' : (mkEvent fd_iTail2 s2).accesses.filter (fun da => da.write == true) = [] := rfl
                  have hw3' : (mkEvent fd_iTail3 s3).accesses.filter (fun da => da.write == true) = [] := by
                    simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
                      fd_iTail3, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
                      List.filter_cons, List.filter_nil, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                  have hw4' : (mkEvent fd_iTail4 s4).accesses.filter (fun da => da.write == true) = [] := rfl
                  simp only [List.flatMap_cons, List.flatMap_nil, List.filter_append, List.append_nil]
                  rw [hw0, hw1', hw2', hw3', hw4']; rfl
              · rw [hf4] at hfetch4; cases hfetch4; exact absurd ⟨rfl, rfl⟩ hinner4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem fd_trace_pre_01 (p : Preset) {fdBase c0Base c1Base c2Base c3Base : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hfdLoad : (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)).CodeLoaded s.mem)
    (hc0Load : (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded s.mem)
    (hc1Load : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s.mem)
    (hc2Load : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s.mem)
    (hc3Load : (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded s.mem)
    (hpc : s.pc = fdBase)
    (hw : DWalk (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)) mkEvent 0 s f evs) :
    ∃ (s2 : Arm64.State) (evs01 evs2 : List Event),
      DWalk (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)) mkEvent 0 s2 f evs2 ∧
      evs = evs01 ++ evs2 ∧
      (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)).CodeLoaded s2.mem ∧
      (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded s2.mem ∧
      (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s2.mem ∧
      (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s2.mem ∧
      (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded s2.mem ∧
      (∀ q, s2.mem.perm q = s.mem.perm q) ∧
      (∀ q, s.mem.isLazyFree q = false → s2.mem.isLazyFree q = false) ∧
      (∀ q, s.mem.perm q = some Perm.rx → s2.mem.read8 q = s.mem.read8 q) ∧
      s2.pc = fdBase + 8#64 ∧
      s2.sp = s.sp - 48#64 ∧
      s2.readReg64 (.gpr 0#5) = s.readReg64 (argReg 0) ∧
      s2.readReg64 (.gpr 1#5) = s.readReg64 (argReg 1) ∧
      evs01.length = 2 ∧
      evs01.map Event.target = [none, none] ∧
      (∀ ev ∈ evs01, ev.low = s.sp ∨ ev.low = s.sp - 48#64) ∧
      (evs01.flatMap Event.accesses).filter (fun da => da.write == false) = [] ∧
      (evs01.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := s.sp - 48#64, bytes := 8 },
         { write := true, address := s.sp - 40#64, bytes := 8 }] := by
  let progFd := Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)
  let prog0 := Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)
  let prog1 := Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList
  let prog2 := Arm64.Program.ofWords c2Base c2Words.toList
  let prog3 := Arm64.Program.ofWords c3Base (c3Words p).toList
  let fdArr := fdLinkedArr p fdBase c0Base
  have hdec0 : decode (fdWords p)[0]! = some fd_i0 := by cases p <;> first | exact fd_dec_w0_0 | exact fd_dec_w1_0
  have hdec1 : decode (fdWords p)[1]! = some fd_i1 := by cases p <;> first | exact fd_dec_w0_1 | exact fd_dec_w1_1
  have hfAt : ∀ (m' : Arm64.Memory) (k : Nat) (hk : k < fdArr.size),
      progFd.CodeLoaded m' →
      progFd.fetchMem m' (fdBase + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode fdArr[k]! := fun m' k hk hm' => by
    have hm'' : (Arm64.Program.ofWords fdBase fdArr.toList).CodeLoaded m' := by
      simpa [progFd, fdArr, fdLinkedWords, Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords] using hm'
    have h := fetch_word_at fdBase fdArr m' hm'' ⟨k, hk⟩
    simpa [progFd, fdArr, fdLinkedWords, Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords,
      getElem!_pos fdArr k hk] using h
  have hsz_ge10 : 10 ≤ fdArr.size := by cases p <;> simp [fdArr, fd_linkedArr_size]
  have hget_lt5 : ∀ (k : Nat) (hk : k < 5), k ≠ 4 → fdArr[k]! = (fdWords p)[k]! := fun k hk hne => by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      cases p <;> rfl
  -- Step 0: stp x29, x30, [sp, #-48]!
  have hf0 : progFd.fetchMem s.mem fdBase = some fd_i0 := by
    have h := hfAt s.mem 0 (by omega) hfdLoad
    rw [hget_lt5 0 (by omega) (by omega), hdec0] at h; simpa using h
  rcases hw with ⟨_, hfetch0, hisret0, _⟩ | ⟨_, hfetch0, _, hw1⟩
  · rw [hpc, hf0] at hfetch0; cases hfetch0; simp [isReturn, fd_i0] at hisret0
  · rw [hpc, hf0] at hfetch0; cases hfetch0
    let s1 := progFd.evalInst fd_i0 s
    have hstep1 : s1.status ≠ .Running ∨
        (s1.pc = fdBase + 4#64 ∧ s1.sp = s.sp - 48#64 ∧
         s1.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) ∧
         s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) ∧
         progFd.CodeLoaded s1.mem ∧ prog0.CodeLoaded s1.mem ∧ prog1.CodeLoaded s1.mem ∧
         prog2.CodeLoaded s1.mem ∧ prog3.CodeLoaded s1.mem ∧
         (∀ q, s1.mem.perm q = s.mem.perm q) ∧
         (∀ q, s.mem.isLazyFree q = false → s1.mem.isLazyFree q = false) ∧
         (∀ q, s.mem.perm q = some Perm.rx → s1.mem.read8 q = s.mem.read8 q) ∧
         (∀ q, (∀ j < 8, q ≠ s.sp - 48#64 + BitVec.ofNat 64 j) →
               (∀ j < 8, q ≠ s.sp - 40#64 + BitVec.ofNat 64 j) →
               s1.mem.read8 q = s.mem.read8 q)) := by
      dsimp only [s1, fd_i0, Arm64.Program.evalInst, execInstWithSvc, execStp]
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
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized, hpc]
          · simp [State.advancePC, State.writeReg64, State.setMem]
          · simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64, RegFile.read]
          · simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64, RegFile.read]
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite progFd _ _ _ (codeLoaded_write64_of_canWrite progFd s.mem _ _ hfdLoad hcwA) hm1_cwB
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog0 _ _ _ (codeLoaded_write64_of_canWrite prog0 s.mem _ _ hc0Load hcwA) hm1_cwB
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog1 _ _ _ (codeLoaded_write64_of_canWrite prog1 s.mem _ _ hc1Load hcwA) hm1_cwB
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog2 _ _ _ (codeLoaded_write64_of_canWrite prog2 s.mem _ _ hc2Load hcwA) hm1_cwB
          · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog3 _ _ _ (codeLoaded_write64_of_canWrite prog3 s.mem _ _ hc3Load hcwA) hm1_cwB
          · intro q; simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact (perm_write64 _ _ q _).trans (perm_write64 _ _ q _)
          · intro q hq; simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)
          · intro q hrx; simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            rw [read8_write64_of_rx _ _ _ q hm1_cwB ((perm_write64 _ _ q _).trans hrx)]
            exact read8_write64_of_rx s.mem _ _ q hcwA hrx
          · intro q hA hB; simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
            rw [bv_sub48_add_8, read8_write64_outside _ _ _ _ hB, read8_write64_outside _ _ _ _ hA]
    rcases hstep1 with hnr1 | ⟨hs1_pc, hs1_sp, hs1_x0, hs1_x1, hs1_lfd, hs1_l0, hs1_l1, hs1_l2, hs1_l3, hs1_perm, hs1_lazy, hs1_rx, hs1_mem_eq⟩
    · rcases hw1 with ⟨hrun1, _, _, _⟩ | ⟨hrun1, _, _, _⟩ <;> exact absurd hrun1 hnr1
    · -- Step 1: mov x29, sp
      have hf1 : progFd.fetchMem s1.mem (fdBase + 4#64) = some fd_i1 := by
        have h := hfAt s1.mem 1 (by omega) hs1_lfd
        rw [hget_lt5 1 (by omega) (by omega), hdec1] at h; simpa using h
      rcases hw1 with ⟨_, hfetch1, hisret1, _⟩ | ⟨_, hfetch1, _, hw2⟩
      · rw [hs1_pc, hf1] at hfetch1; cases hfetch1; simp [isReturn, fd_i1] at hisret1
      · rw [hs1_pc, hf1] at hfetch1; cases hfetch1
        let s2 := progFd.evalInst fd_i1 s1
        have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
          dsimp only [s2, fd_i1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
        have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
        have hs2_pc : s2.pc = fdBase + 8#64 := by rw [hs2_eq]; simp [State.advancePC, State.writeReg64, hs1_pc]; bv_omega
        have hs2_sp : s2.sp = s.sp - 48#64 := by rw [hs2_eq]; exact hs1_sp
        have hs2_x0 : s2.readReg64 (.gpr 0#5) = s.readReg64 (argReg 0) := by
          rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]; exact hs1_x0
        have hs2_x1 : s2.readReg64 (.gpr 1#5) = s.readReg64 (argReg 1) := by
          rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide)]; exact hs1_x1
        let evs01 : List Event := [mkEvent fd_i0 s, mkEvent fd_i1 s1]
        refine ⟨s2, evs01, _, hw2, rfl,
          hs2_mem ▸ hs1_lfd, hs2_mem ▸ hs1_l0, hs2_mem ▸ hs1_l1, hs2_mem ▸ hs1_l2, hs2_mem ▸ hs1_l3,
          hs2_mem ▸ hs1_perm, hs2_mem ▸ hs1_lazy, hs2_mem ▸ hs1_rx,
          hs2_pc, hs2_sp, hs2_x0, hs2_x1, rfl, ?_, ?_, ?_, ?_⟩
        · dsimp only [evs01, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent, fd_i0, fd_i1]
          rfl
        · intro ev hev
          simp only [evs01, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl
          · left; rfl
          · right; exact hs1_sp
        · dsimp only [evs01]
          simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
            fd_i0, fd_i1, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
            List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
            show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append]
        · dsimp only [evs01]
          simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
            fd_i0, fd_i1, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
            List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
            beq_self_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append]
          rw [show s.readReg64 .sp + -48#64 = s.sp - 48#64 from bv_add_neg48_eq s.sp, bv_sub48_add_8]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem fd_trace_pre_04 (p : Preset) {fdBase c0Base c1Base c2Base c3Base : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hfdLoad : (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)).CodeLoaded s.mem)
    (hc0Load : (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded s.mem)
    (hc1Load : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s.mem)
    (hc2Load : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s.mem)
    (hc3Load : (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded s.mem)
    (hReach0 : CallReach (fdBase + 16#64) c0Base)
    (hpc : s.pc = fdBase)
    (hw : DWalk (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)) mkEvent 0 s f evs) :
    ∃ (s5 : Arm64.State) (evs04 evs5 : List Event),
      DWalk (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)) mkEvent 1 s5 f evs5 ∧
      evs = evs04 ++ evs5 ∧
      (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded s5.mem ∧
      (∀ q, s5.mem.perm q = s.mem.perm q) ∧
      (∀ q, s.mem.isLazyFree q = false → s5.mem.isLazyFree q = false) ∧
      (∀ q, s.mem.perm q = some Perm.rx → s5.mem.read8 q = s.mem.read8 q) ∧
      s5.mem.read64 (s.sp - 32#64) = s.readReg64 (argReg 0) ∧
      s5.mem.read64 (s.sp - 24#64) = s.readReg64 (argReg 1) ∧
      s5.pc = c0Base ∧
      s5.sp = s.sp - 48#64 ∧
      s5.readReg64 (argReg 0) = s.readReg64 (argReg 0) ∧
      s5.readReg64 (argReg 1) = s.sp - 16#64 ∧
      s5.readReg64 (argReg 30) = fdBase + 20#64 ∧
      (∀ j < 8, ∀ k < 8,
        s5.readReg64 (argReg 1) + BitVec.ofNat 64 j ≠ s5.sp - 40#64 + BitVec.ofNat 64 k) ∧
      evs04.length = 5 ∧
      evs04.map Event.target = [none, none, none, none, some c0Base] ∧
      (∀ ev ∈ evs04, ev.low = s.sp ∨ ev.low = s.sp - 48#64) ∧
      (evs04.flatMap Event.accesses).filter (fun da => da.write == false) = [] ∧
      (evs04.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := s.sp - 48#64, bytes := 8 },
         { write := true, address := s.sp - 40#64, bytes := 8 },
         { write := true, address := s.sp - 32#64, bytes := 8 },
         { write := true, address := s.sp - 24#64, bytes := 8 }] := by
  let progFd := Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)
  let prog0 := Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)
  let prog1 := Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList
  let prog2 := Arm64.Program.ofWords c2Base c2Words.toList
  let prog3 := Arm64.Program.ofWords c3Base (c3Words p).toList
  let fdArr := fdLinkedArr p fdBase c0Base
  let fd_i4 : Arm64.Instr := .bl (((callImm (fdBase + 16#64) c0Base).signExtend 64) <<< 2)
  have hdec2 : decode (fdWords p)[2]! = some fd_i2 := by cases p <;> first | exact fd_dec_w0_2 | exact fd_dec_w1_2
  have hdec3 : decode (fdWords p)[3]! = some fd_i3 := by cases p <;> first | exact fd_dec_w0_3 | exact fd_dec_w1_3
  have hfAt : ∀ (m' : Arm64.Memory) (k : Nat) (hk : k < fdArr.size),
      progFd.CodeLoaded m' →
      progFd.fetchMem m' (fdBase + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode fdArr[k]! := fun m' k hk hm' => by
    have hm'' : (Arm64.Program.ofWords fdBase fdArr.toList).CodeLoaded m' := by
      simpa [progFd, fdArr, fdLinkedWords, Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords] using hm'
    have h := fetch_word_at fdBase fdArr m' hm'' ⟨k, hk⟩
    simpa [progFd, fdArr, fdLinkedWords, Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords,
      getElem!_pos fdArr k hk] using h
  have hsz_ge10 : 10 ≤ fdArr.size := by cases p <;> simp [fdArr, fd_linkedArr_size]
  have hget_lt5 : ∀ (k : Nat) (hk : k < 5), k ≠ 4 → fdArr[k]! = (fdWords p)[k]! := fun k hk hne => by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      cases p <;> rfl
  have hdec4 : Arm64.decode fdArr[4]! = some fd_i4 := by
    have h4 : fdArr[4]! = blWord (callImm (fdBase + 16#64) c0Base) := by cases p <;> rfl
    rw [h4]; exact decode_blWord (callImm (fdBase + 16#64) c0Base)
  obtain ⟨s2, evs01, evs2, hw2, hevs01_split,
    hs2_lfd, hs2_l0, hs2_l1, hs2_l2, hs2_l3,
    hs2_perm, hs2_lazy, hs2_rx, hs2_pc, hs2_sp, hs2_x0, hs2_x1,
    h01_len, h01_tgt, h01_low, h01_rd, h01_wr⟩ :=
    fd_trace_pre_01 p hfdLoad hc0Load hc1Load hc2Load hc3Load hpc hw
  -- Step 2: stp x0, x1, [sp, #16]
  have hf2 : progFd.fetchMem s2.mem (fdBase + 8#64) = some fd_i2 := by
    have h := hfAt s2.mem 2 (by omega) hs2_lfd
    rw [hget_lt5 2 (by omega) (by omega), hdec2] at h; simpa using h
  rcases hw2 with ⟨_, hfetch2, hisret2, _⟩ | ⟨_, hfetch2, _, hw3⟩
  · rw [hs2_pc, hf2] at hfetch2; cases hfetch2; simp [isReturn, fd_i2] at hisret2
  · rw [hs2_pc, hf2] at hfetch2; cases hfetch2
    let s3 := progFd.evalInst fd_i2 s2
    have hstep3 : s3.status ≠ .Running ∨
        (s3.pc = fdBase + 12#64 ∧ s3.sp = s.sp - 48#64 ∧
         s3.readReg64 (.gpr 0#5) = s.readReg64 (argReg 0) ∧
         progFd.CodeLoaded s3.mem ∧ prog0.CodeLoaded s3.mem ∧ prog1.CodeLoaded s3.mem ∧
         prog2.CodeLoaded s3.mem ∧ prog3.CodeLoaded s3.mem ∧
         (∀ q, s3.mem.perm q = s.mem.perm q) ∧
         (∀ q, s.mem.isLazyFree q = false → s3.mem.isLazyFree q = false) ∧
         (∀ q, s.mem.perm q = some Perm.rx → s3.mem.read8 q = s.mem.read8 q) ∧
         s3.mem.read64 (s.sp - 32#64) = s.readReg64 (argReg 0) ∧
         s3.mem.read64 (s.sp - 24#64) = s.readReg64 (argReg 1) ∧
         (∀ q, (∀ j < 8, q ≠ s.sp - 32#64 + BitVec.ofNat 64 j) →
               (∀ j < 8, q ≠ s.sp - 24#64 + BitVec.ofNat 64 j) →
               s3.mem.read8 q = s2.mem.read8 q)) := by
      dsimp only [s3, fd_i2, Arm64.Program.evalInst, execInstWithSvc, execStp, MemWidth.bytes]
      by_cases h1 : (!checkAddrSPAligned s2 (.Offset .sp 16#64)) = true
      · left; simp [h1, State.setStatus]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have hea : evalAddrMode s2 (.Offset .sp 16#64) = (s.sp - 32#64, none) := by
          simp [evalAddrMode, State.readReg64, hs2_sp, bv_sub48_add_16]
        rw [hea]; dsimp only
        by_cases h2 : (!(s2.mem.canWrite (s.sp - 32#64) 8 && s2.mem.canWrite (s.sp - 32#64 + 8#64) 8)) = true
        · left; simp [h2, State.setStatus]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          have hcwA : s2.mem.canWrite (s.sp - 32#64) 8 = true := by
            by_cases ht : s2.mem.canWrite (s.sp - 32#64) 8 = true; exact ht; exfalso; apply h2; simp [ht]
          have hcwB : s2.mem.canWrite (s.sp - 32#64 + 8#64) 8 = true := by
            by_cases ht : s2.mem.canWrite (s.sp - 32#64 + 8#64) 8 = true; exact ht; exfalso; apply h2; simp [ht]
          have hm3_cwB : (s2.mem.write64 (s.sp - 32#64) (s2.readReg64 (.gpr 0#5))).canWrite (s.sp - 32#64 + 8#64) 8 = true := by
            rw [canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]; exact hcwB
          right
          refine ⟨?_, hs2_sp, hs2_x0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [State.advancePC, State.setMem, hs2_pc]; bv_omega
          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite progFd _ _ _ (codeLoaded_write64_of_canWrite progFd s2.mem _ _ hs2_lfd hcwA) hm3_cwB
          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog0 _ _ _ (codeLoaded_write64_of_canWrite prog0 s2.mem _ _ hs2_l0 hcwA) hm3_cwB
          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog1 _ _ _ (codeLoaded_write64_of_canWrite prog1 s2.mem _ _ hs2_l1 hcwA) hm3_cwB
          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog2 _ _ _ (codeLoaded_write64_of_canWrite prog2 s2.mem _ _ hs2_l2 hcwA) hm3_cwB
          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]
            exact codeLoaded_write64_of_canWrite prog3 _ _ _ (codeLoaded_write64_of_canWrite prog3 s2.mem _ _ hs2_l3 hcwA) hm3_cwB
          · intro q; simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]
            exact (perm_write64 _ _ q _).trans ((perm_write64 _ _ q _).trans (hs2_perm q))
          · intro q hq; simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]
            exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs2_lazy q hq))
          · intro q hrx; simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]
            rw [read8_write64_of_rx _ _ _ q (hm3_cwB) ((perm_write64 _ _ q _).trans ((hs2_perm q).trans hrx))]
            rw [read8_write64_of_rx _ _ _ q (hcwA) ((hs2_perm q).trans hrx)]
            exact hs2_rx q hrx
          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]
            rw [show s.sp - 32#64 + 8#64 = s.sp - 24#64 from by bv_omega]
            have hsame : ∀ j < 8,
                ((s2.mem.write64 (s.sp - 32#64) (s2.readReg64 (.gpr 0#5))).write64 (s.sp - 24#64)
                  (s2.readReg64 (.gpr 1#5))).read8 (s.sp - 32#64 + BitVec.ofNat 64 j) =
                (s2.mem.write64 (s.sp - 32#64) (s2.readReg64 (.gpr 0#5))).read8 (s.sp - 32#64 + BitVec.ofNat 64 j) := fun j hj =>
              read8_write64_outside _ _ _ _ (fun k hk heq => by bv_omega)
            have hlhs : ((s2.mem.write64 (s.sp - 32#64) (s2.readReg64 (.gpr 0#5))).write64 (s.sp - 24#64)
                (s2.readReg64 (.gpr 1#5))).read64 (s.sp - 32#64) =
                (s2.mem.write64 (s.sp - 32#64) (s2.readReg64 (.gpr 0#5))).read64 (s.sp - 32#64) := by
              unfold Arm64.Memory.read64; dsimp only
              have h0 := hsame 0 (by omega)
              rw [show s.sp - 32#64 + 0#64 = s.sp - 32#64 + BitVec.ofNat 64 0 from rfl,
                h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
                hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
            rw [hlhs, read64_write64]; simpa [argReg] using hs2_x0
          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]
            rw [show s.sp - 32#64 + 8#64 = s.sp - 24#64 from by bv_omega, read64_write64]
            exact hs2_x1
          · intro q hA hB; simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]
            rw [show s.sp - 32#64 + 8#64 = s.sp - 24#64 from by bv_omega]
            rw [read8_write64_outside _ _ _ _ hB, read8_write64_outside _ _ _ _ hA]
    rcases hstep3 with hnr3 | ⟨hs3_pc, hs3_sp, hs3_x0, hs3_lfd, hs3_l0, hs3_l1, hs3_l2, hs3_l3,
      hs3_perm, hs3_lazy, hs3_rx, hs3_saved_x0, hs3_saved_x1, hs3_mem_eq⟩
    · rcases hw3 with ⟨hrun3, _, _, _⟩ | ⟨hrun3, _, _, _⟩ <;> exact absurd hrun3 hnr3
    · -- Step 3: add x1, sp, #32
      have hf3 : progFd.fetchMem s3.mem (fdBase + 12#64) = some fd_i3 := by
        have h := hfAt s3.mem 3 (by omega) hs3_lfd
        rw [hget_lt5 3 (by omega) (by omega), hdec3] at h; simpa using h
      rcases hw3 with ⟨_, hfetch3, hisret3, _⟩ | ⟨_, hfetch3, _, hw4⟩
      · rw [hs3_pc, hf3] at hfetch3; cases hfetch3; simp [isReturn, fd_i3] at hisret3
      · rw [hs3_pc, hf3] at hfetch3; cases hfetch3
        let s4 := progFd.evalInst fd_i3 s3
        have hs4_eq : s4 = (s3.writeReg64 (.gpr 1#5) (s3.sp + 32#64)).advancePC := by
          dsimp only [s4, fd_i3, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
        have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; rfl
        have hs4_pc : s4.pc = fdBase + 16#64 := by rw [hs4_eq]; simp [State.advancePC, State.writeReg64, hs3_pc]; bv_omega
        have hs4_sp : s4.sp = s.sp - 48#64 := by rw [hs4_eq]; exact hs3_sp
        have hs4_x0 : s4.readReg64 (.gpr 0#5) = s.readReg64 (argReg 0) := by
          rw [hs4_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide)]; exact hs3_x0
        have hs4_x1 : s4.readReg64 (.gpr 1#5) = s.sp - 16#64 := by
          rw [hs4_eq, readReg64_advancePC, writeReg64_readReg64_same _ 1#5 (by decide), hs3_sp, bv_sub48_add_32]
        -- Step 4: bl c0Base
        have hf4 : progFd.fetchMem s4.mem (fdBase + 16#64) = some fd_i4 := by
          rw [hs4_mem]; simpa [hdec4] using hfAt s3.mem 4 (by omega) hs3_lfd
        rcases hw4 with ⟨_, hfetch4, hisret4, _⟩ | ⟨_, hfetch4, _, hw5⟩
        · rw [hs4_pc, hf4] at hfetch4; cases hfetch4; simp [isReturn, fd_i4] at hisret4
        · rw [hs4_pc, hf4] at hfetch4; cases hfetch4
          let s5 := progFd.evalInst fd_i4 s4
          have hs5_eq : s5 = (s4.writeReg64 (.gpr 30#5) (s4.pc + 4#64)).setPC
              (s4.pc + (((callImm (fdBase + 16#64) c0Base).signExtend 64) <<< 2)) := rfl
          have hs5_mem : s5.mem = s3.mem := by rw [hs5_eq]; exact hs4_mem
          have hs5_pc : s5.pc = c0Base := by
            rw [hs5_eq]; simp only [State.setPC, hs4_pc]; exact callReach_add hReach0
          have hs5_sp : s5.sp = s.sp - 48#64 := by rw [hs5_eq]; exact hs4_sp
          have hs5_x0 : s5.readReg64 (argReg 0) = s.readReg64 (argReg 0) := by
            change s5.readReg64 (.gpr 0#5) = _; rw [hs5_eq, readReg64_setPC]
            exact (writeReg64_readReg64_diff s4 30#5 0#5 _ (by decide)).trans hs4_x0
          have hs5_x1 : s5.readReg64 (argReg 1) = s.sp - 16#64 := by
            change s5.readReg64 (.gpr 1#5) = _; rw [hs5_eq, readReg64_setPC]
            exact (writeReg64_readReg64_diff s4 30#5 1#5 _ (by decide)).trans hs4_x1
          have hs5_lr : s5.readReg64 (argReg 30) = fdBase + 20#64 := by
            change s5.readReg64 (.gpr 30#5) = fdBase + 20#64
            rw [hs5_eq, readReg64_setPC, writeReg64_readReg64_same _ 30#5 (by decide), hs4_pc]; bv_omega
          have hs5_x1_no_lr : ∀ j < 8, ∀ k < 8,
              s5.readReg64 (argReg 1) + BitVec.ofNat 64 j ≠ s5.sp - 40#64 + BitVec.ofNat 64 k := by
            intro j hj k hk heq
            rw [hs5_x1, hs5_sp, bv_c0_sub48_sub40] at heq; bv_omega
          dsimp only [depthAfter] at hw5
          let evs04 : List Event :=
            evs01 ++ [mkEvent fd_i2 s2, mkEvent fd_i3 s3, mkEvent fd_i4 s4]
          have ht4 : (mkEvent fd_i4 s4).target = some c0Base := by
            dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent, fd_i4]
            rw [hs4_pc]; exact congrArg some (callReach_add hReach0)
          refine ⟨s5, evs04, _, hw5, by rw [hevs01_split]; dsimp only [evs04, s3, s4, progFd]; simp [List.cons_append, List.append_assoc],
            hs5_mem ▸ hs3_lfd, hs5_mem ▸ hs3_l0, hs5_mem ▸ hs3_l1, hs5_mem ▸ hs3_l2, hs5_mem ▸ hs3_l3,
            hs5_mem ▸ hs3_perm, hs5_mem ▸ hs3_lazy, hs5_mem ▸ hs3_rx,
            hs5_mem ▸ hs3_saved_x0, hs5_mem ▸ hs3_saved_x1,
            hs5_pc, hs5_sp, hs5_x0, hs5_x1, hs5_lr, hs5_x1_no_lr, by dsimp only [evs04]; simp [h01_len], ?_, ?_, ?_, ?_⟩
          · dsimp only [evs04]
            simp only [List.map_append, List.map_cons, List.map_nil, h01_tgt, ht4]
            simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
              fd_i2, fd_i3]
            rfl
          · intro ev hev
            simp only [evs04, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with h01 | (rfl | rfl | rfl)
            · exact h01_low ev h01
            · right; exact hs2_sp
            · right; exact hs3_sp
            · right; exact hs4_sp
          · dsimp only [evs04]
            simp only [List.flatMap_append, List.filter_append, h01_rd]
            simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
              fd_i2, fd_i3, fd_i4, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
              List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
              show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append]
          · dsimp only [evs04]
            simp only [List.flatMap_append, List.filter_append, h01_wr]
            simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
              fd_i2, fd_i3, fd_i4, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
              List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
              beq_self_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append]
            rw [show s2.readReg64 .sp = s.sp - 48#64 from hs2_sp,
              bv_sub48_add_16, show s.sp - 32#64 + 8#64 = s.sp - 24#64 from by bv_omega]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1600000 in
private theorem fd_trace_pre (p : Preset) {fdBase c0Base c1Base c2Base c3Base : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hfdLoad : (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)).CodeLoaded s.mem)
    (hc0Load : (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded s.mem)
    (hc1Load : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s.mem)
    (hc2Load : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s.mem)
    (hc3Load : (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded s.mem)
    (hReach0 : CallReach (fdBase + 16#64) c0Base)
    (hReach1 : CallReach (c0Base + 16#64) c1Base)
    (hReach2 : CallReach (c0Base + 40#64) c2Base)
    (hReach3 : c1CallReach (c1Base + 12#64) c3Base)
    (hpc : s.pc = fdBase)
    (hw : DWalk (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)) mkEvent 0 s f evs) :
    ∃ (s7 : Arm64.State) (evsPre evs7 : List Event),
      DWalk (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)) mkEvent 0 s7 f evs7 ∧
      evs = evsPre ++ evs7 ∧
      (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)).CodeLoaded s7.mem ∧
      (∀ q, s7.mem.perm q = s.mem.perm q) ∧
      (∀ q, s.mem.isLazyFree q = false → s7.mem.isLazyFree q = false) ∧
      (∀ q, s.mem.perm q = some Perm.rx → s7.mem.read8 q = s.mem.read8 q) ∧
      s7.pc = fdBase + 28#64 ∧
      s7.sp = s.sp - 48#64 ∧
      s7.readReg64 (.gpr 0#5) = s.readReg64 (argReg 0) ∧
      s7.readReg64 (argReg 1) = s.readReg64 (argReg 1) ∧
      evsPre.length = 38 ∧
      evsPre.map Event.target =
        [none, none, none, none, some c0Base,
         none, none, none, none, some c1Base,
         none, none, none, some c3Base, none, none, none, none, none, none, none,
         none, none, none, none, none, some c2Base,
         none, none, none, none, none, none, none,
         none, none, none, none] ∧
      (∀ ev ∈ evsPre, ev.low = s.sp ∨ ev.low = s.sp - 48#64 ∨ ev.low = s.sp - 96#64 ∨ ev.low = s.sp - 112#64) ∧
      (evsPre.flatMap Event.accesses).filter (fun da => da.write == false) =
                            [{ write := false, address := s.readReg64 (argReg 0) + 48#64, bytes := 8 },
                             { write := false, address := s.sp - 112#64, bytes := 8 },
                             { write := false, address := s.sp - 104#64, bytes := 8 },
                             { write := false, address := s.sp - 80#64, bytes := 8 },
                             { write := false, address := s.sp - 72#64, bytes := 8 },
                             { write := false, address := s.sp - 64#64, bytes := 8 },
                             { write := false, address := s.sp - 96#64, bytes := 8 },
                             { write := false, address := s.sp - 88#64, bytes := 8 },
                             { write := false, address := s.sp - 32#64, bytes := 8 },
                             { write := false, address := s.sp - 24#64, bytes := 8 },
                             { write := false, address := s.sp - 16#64, bytes := 8 }] ∧
      (evsPre.flatMap Event.accesses).filter (fun da => da.write == true) =
                            [{ write := true, address := s.sp - 48#64, bytes := 8 },
                             { write := true, address := s.sp - 40#64, bytes := 8 },
                             { write := true, address := s.sp - 32#64, bytes := 8 },
                             { write := true, address := s.sp - 24#64, bytes := 8 },
                             { write := true, address := s.sp - 96#64, bytes := 8 },
                             { write := true, address := s.sp - 88#64, bytes := 8 },
                             { write := true, address := s.sp - 80#64, bytes := 8 },
                             { write := true, address := s.sp - 112#64, bytes := 8 },
                             { write := true, address := s.sp - 104#64, bytes := 8 },
                             { write := true, address := s.sp - 72#64, bytes := 8 },
                             { write := true, address := s.sp - 64#64, bytes := 8 },
                             { write := true, address := s.sp - 16#64, bytes := 8 }] := by
  let progFd := Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)
  let prog0 := Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)
  let fdArr := fdLinkedArr p fdBase c0Base
  have hdec5 : decode (fdWords p)[5]! = some fd_i5 := by cases p <;> first | exact fd_dec_w0_5 | exact fd_dec_w1_5
  have hdec6 : decode (fdWords p)[6]! = some fd_i6 := by cases p <;> first | exact fd_dec_w0_6 | exact fd_dec_w1_6
  have hfAt : ∀ (m' : Arm64.Memory) (k : Nat) (hk : k < fdArr.size),
      progFd.CodeLoaded m' →
      progFd.fetchMem m' (fdBase + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode fdArr[k]! := fun m' k hk hm' => by
    have hm'' : (Arm64.Program.ofWords fdBase fdArr.toList).CodeLoaded m' := by
      simpa [progFd, fdArr, fdLinkedWords, Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords] using hm'
    have h := fetch_word_at fdBase fdArr m' hm'' ⟨k, hk⟩
    simpa [progFd, fdArr, fdLinkedWords, Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords,
      getElem!_pos fdArr k hk] using h
  have hsz_ge10 : 10 ≤ fdArr.size := by cases p <;> simp [fdArr, fd_linkedArr_size]
  have hget5 : fdArr[5]! = (fdWords p)[5]! := by cases p <;> rfl
  have hget6 : fdArr[6]! = (fdWords p)[6]! := by cases p <;> rfl
  obtain ⟨s5, evs04, evs5, hw5, hevs04_split,
    hs5_lfd, hs5_l0, hs5_l1, hs5_l2, hs5_l3,
    hs5_perm, hs5_lazy, hs5_rx, hs5_saved_x0, hs5_saved_x1,
    hs5_pc, hs5_sp, hs5_x0, hs5_x1, hs5_lr, hs5_x1_no_lr,
    h04_len, h04_tgt, h04_low, h04_rd, h04_wr⟩ :=
    fd_trace_pre_04 p hfdLoad hc0Load hc1Load hc2Load hc3Load hReach0 hpc hw
  obtain ⟨fc0, evsC0, evsRest0, hwC0_0, hwRest0, hevs0⟩ := dwalk_split_call hw5
  have hwC0_p : DWalk prog0 mkEvent 0 s5 fc0 evsC0 := dwalk_change_prog hwC0_0
  obtain ⟨hc0_perm, hc0_lazy, hc0_rx, hc0_pc, hc0_sp, hc0_mem_eq, hc0_len, hc0_tgt, hc0_low, hc0_rd, hc0_wr⟩ :=
    callee0_trace_info p hs5_l0 hs5_l1 hs5_l2 hs5_l3
      hReach1 hReach2 hReach3 hs5_pc hs5_x1_no_lr hwC0_p
  have hfc0_pc : fc0.pc = fdBase + 20#64 := hc0_pc.trans hs5_lr
  have hfc0_sp : fc0.sp = s.sp - 48#64 := hc0_sp.trans hs5_sp
  have hfc0_perm : ∀ q, fc0.mem.perm q = s.mem.perm q := fun q => (hc0_perm q).trans (hs5_perm q)
  have hfc0_lazy : ∀ q, s.mem.isLazyFree q = false → fc0.mem.isLazyFree q = false := fun q hq =>
    hc0_lazy q (hs5_lazy q hq)
  have hfc0_rx : ∀ q, s.mem.perm q = some Perm.rx → fc0.mem.read8 q = s.mem.read8 q := fun q hrx =>
    (hc0_rx q ((hs5_perm q).trans hrx)).trans (hs5_rx q hrx)
  have hfc0_lfd : progFd.CodeLoaded fc0.mem := codeLoaded_of_rx_eq hfdLoad hfc0_rx hfc0_perm hfc0_lazy
  have hfc0_slot_eq : ∀ (off : Nat) (hoff : off = 32 ∨ off = 24),
      fc0.mem.read64 (s.sp - BitVec.ofNat 64 off) = s5.mem.read64 (s.sp - BitVec.ofNat 64 off) := fun off hoff => by
    have hsame : ∀ j < 8, fc0.mem.read8 (s.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        s5.mem.read8 (s.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := fun j hj => by
      apply hc0_mem_eq
      · intro k hk heq; rw [hs5_x1] at heq; rcases hoff with rfl | rfl <;> bv_omega
      · intro k hk heq; rw [hs5_sp, bv_sub48_sub64] at heq; rcases hoff with rfl | rfl <;> bv_omega
    unfold Arm64.Memory.read64; dsimp only
    have h0 := hsame 0 (by omega)
    rw [show s.sp - BitVec.ofNat 64 off + 0#64 = s.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 0 from rfl,
      h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
      hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
  have hfc0_read_x0 : fc0.mem.read64 (s.sp - 32#64) = s.readReg64 (argReg 0) :=
    (hfc0_slot_eq 32 (Or.inl rfl)).trans hs5_saved_x0
  have hfc0_read_x1 : fc0.mem.read64 (s.sp - 24#64) = s.readReg64 (argReg 1) :=
    (hfc0_slot_eq 24 (Or.inr rfl)).trans hs5_saved_x1
  -- Step 5: ldp x0, x1, [sp, #16]
  have hf5 : progFd.fetchMem fc0.mem (fdBase + 20#64) = some fd_i5 := by
    have h := hfAt fc0.mem 5 (by omega) hfc0_lfd
    rw [hget5, hdec5] at h; simpa using h
  rcases hwRest0 with ⟨_, hfetch5, hisret5, _⟩ | ⟨_, hfetch5, _, hw6⟩
  · rw [hfc0_pc, hf5] at hfetch5; cases hfetch5; simp [isReturn, fd_i5] at hisret5
  · rw [hfc0_pc, hf5] at hfetch5; cases hfetch5
    let s6 := progFd.evalInst fd_i5 fc0
    have hstep6 : s6.status ≠ .Running ∨
        (s6.mem = fc0.mem ∧ s6.pc = fdBase + 24#64 ∧ s6.sp = s.sp - 48#64 ∧
         s6.readReg64 (.gpr 0#5) = s.readReg64 (argReg 0) ∧
         s6.readReg64 (.gpr 1#5) = s.readReg64 (argReg 1)) := by
      dsimp only [s6, fd_i5, Arm64.Program.evalInst, execInstWithSvc, execLdp]
      by_cases h1 : (!checkAddrSPAligned fc0 (.Offset .sp 16#64)) = true
      · left; simp [h1, State.setStatus]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have hea : evalAddrMode fc0 (.Offset .sp 16#64) = (s.sp - 32#64, none) := by
          simp [evalAddrMode, State.readReg64, hfc0_sp, bv_sub48_add_16]
        rw [hea]; dsimp only
        by_cases h2 : (!(fc0.mem.canRead (s.sp - 32#64) 8 && fc0.mem.canRead (s.sp - 32#64 + 8#64) 8)) = true
        · left; simp [h2, State.setStatus]
        · right; simp only [h2, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, ?_, hfc0_sp, ?_, ?_⟩
          · change fc0.pc + 4#64 = fdBase + 24#64; rw [hfc0_pc, BitVec.add_assoc]; rfl
          · rw [readReg64_advancePC]
            change ((fc0.writeReg64 (.gpr 0#5) (fc0.mem.read64 (s.sp - 32#64))).writeReg64 (.gpr 1#5) _).readReg64 (.gpr 0#5) = _
            rw [writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide), writeReg64_readReg64_same _ 0#5 (by decide), hfc0_read_x0]
          · rw [readReg64_advancePC]
            change ((fc0.writeReg64 (.gpr 0#5) _).writeReg64 (.gpr 1#5) (fc0.mem.read64 (s.sp - 32#64 + 8#64))).readReg64 (.gpr 1#5) = _
            rw [writeReg64_readReg64_same _ 1#5 (by decide), show s.sp - 32#64 + 8#64 = s.sp - 24#64 from by bv_omega, hfc0_read_x1]
    rcases hstep6 with hnr6 | ⟨hs6_mem, hs6_pc, hs6_sp, hs6_x0, hs6_x1⟩
    · rcases hw6 with ⟨hrun6, _, _, _⟩ | ⟨hrun6, _, _, _⟩ <;> exact absurd hrun6 hnr6
    · -- Step 6: ldr x2, [sp, #32]
      have hf6 : progFd.fetchMem s6.mem (fdBase + 24#64) = some fd_i6 := by
        rw [hs6_mem]
        have h := hfAt fc0.mem 6 (by omega) hfc0_lfd
        rw [hget6, hdec6] at h; simpa using h
      rcases hw6 with ⟨_, hfetch6, hisret6, _⟩ | ⟨_, hfetch6, _, hw7⟩
      · rw [hs6_pc, hf6] at hfetch6; cases hfetch6; simp [isReturn, fd_i6] at hisret6
      · rw [hs6_pc, hf6] at hfetch6; cases hfetch6
        let s7 := progFd.evalInst fd_i6 s6
        have hstep7 : s7.status ≠ .Running ∨
            (s7.mem = fc0.mem ∧ s7.pc = fdBase + 28#64 ∧ s7.sp = s.sp - 48#64 ∧
             s7.readReg64 (.gpr 0#5) = s.readReg64 (argReg 0) ∧
             s7.readReg64 (.gpr 1#5) = s.readReg64 (argReg 1)) := by
          dsimp only [s7, fd_i6, Arm64.Program.evalInst, execInstWithSvc, execLdr]
          by_cases h1 : (!checkAddrSPAligned s6 (.Offset .sp 32#64)) = true
          · left; simp [h1, State.setStatus]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            have hea : evalAddrMode s6 (.Offset .sp 32#64) = (s.sp - 16#64, none) := by
              simp [evalAddrMode, State.readReg64, hs6_sp, bv_sub48_add_32]
            rw [hea]; dsimp only
            by_cases h2 : (!s6.mem.canRead (s.sp - 16#64) 8) = true
            · left; simp [h2, State.setStatus]
            · right; simp only [h2, Bool.false_eq_true, ↓reduceIte]
              refine ⟨hs6_mem, ?_, hs6_sp, ?_, ?_⟩
              · change s6.pc + 4#64 = fdBase + 28#64; rw [hs6_pc, BitVec.add_assoc]; rfl
              · exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s6 2#5 0#5 _ (by decide)).trans hs6_x0)
              · exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s6 2#5 1#5 _ (by decide)).trans hs6_x1)
        rcases hstep7 with hnr7 | ⟨hs7_mem, hs7_pc, hs7_sp, hs7_x0, hs7_x1⟩
        · rcases hw7 with ⟨hrun7, _, _, _⟩ | ⟨hrun7, _, _, _⟩ <;> exact absurd hrun7 hnr7
        · have hpre_acc_r :
              ((evs04.flatMap Event.accesses).filter fun da => da.write == false) ++
               ((evsC0.flatMap Event.accesses).filter fun da => da.write == false) ++
               (([mkEvent fd_i5 fc0, mkEvent fd_i6 s6].flatMap Event.accesses).filter fun da => da.write == false) =
              [{ write := false, address := s.readReg64 (argReg 0) + 48#64, bytes := 8 },
               { write := false, address := s.sp - 112#64, bytes := 8 },
               { write := false, address := s.sp - 104#64, bytes := 8 },
               { write := false, address := s.sp - 80#64, bytes := 8 },
               { write := false, address := s.sp - 72#64, bytes := 8 },
               { write := false, address := s.sp - 64#64, bytes := 8 },
               { write := false, address := s.sp - 96#64, bytes := 8 },
               { write := false, address := s.sp - 88#64, bytes := 8 },
               { write := false, address := s.sp - 32#64, bytes := 8 },
               { write := false, address := s.sp - 24#64, bytes := 8 },
               { write := false, address := s.sp - 16#64, bytes := 8 }] := by
            rw [h04_rd, hc0_rd, hs5_x0, hs5_sp, bv_sub48_sub64, bv_c0_sub48_sub56, bv_c0_sub48_sub32,
              bv_c0_sub48_sub24, bv_sub48_sub16, bv_sub48_sub48, bv_c0_sub48_sub40]
            simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
              fd_i5, fd_i6,
              dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
              List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.append_nil]
            rw [show fc0.readReg64 .sp = s.sp - 48#64 from hfc0_sp,
              show s6.readReg64 .sp = s.sp - 48#64 from hs6_sp,
              bv_sub48_add_16, bv_sub48_add_32, show s.sp - 32#64 + 8#64 = s.sp - 24#64 from by bv_omega]
          have hpre_acc_w :
              ((evs04.flatMap Event.accesses).filter fun da => da.write == true) ++
               ((evsC0.flatMap Event.accesses).filter fun da => da.write == true) ++
               (([mkEvent fd_i5 fc0, mkEvent fd_i6 s6].flatMap Event.accesses).filter fun da => da.write == true) =
              [{ write := true, address := s.sp - 48#64, bytes := 8 },
               { write := true, address := s.sp - 40#64, bytes := 8 },
               { write := true, address := s.sp - 32#64, bytes := 8 },
               { write := true, address := s.sp - 24#64, bytes := 8 },
               { write := true, address := s.sp - 96#64, bytes := 8 },
               { write := true, address := s.sp - 88#64, bytes := 8 },
               { write := true, address := s.sp - 80#64, bytes := 8 },
               { write := true, address := s.sp - 112#64, bytes := 8 },
               { write := true, address := s.sp - 104#64, bytes := 8 },
               { write := true, address := s.sp - 72#64, bytes := 8 },
               { write := true, address := s.sp - 64#64, bytes := 8 },
               { write := true, address := s.sp - 16#64, bytes := 8 }] := by
            rw [h04_wr, hc0_wr, hs5_x1, hs5_sp, bv_sub48_sub48, bv_c0_sub48_sub40, bv_c0_sub48_sub32,
              bv_sub48_sub64, bv_c0_sub48_sub56, bv_c0_sub48_sub24, bv_sub48_sub16]
            simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
              fd_i5, fd_i6,
              dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
              List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
              show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.append_nil]
          have hpre_low : ∀ ev ∈ evs04 ++ (evsC0 ++ [mkEvent fd_i5 fc0, mkEvent fd_i6 s6]),
              ev.low = s.sp ∨ ev.low = s.sp - 48#64 ∨ ev.low = s.sp - 96#64 ∨ ev.low = s.sp - 112#64 := fun ev hev => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with h04 | (hc0 | (rfl | rfl))
            · rcases h04_low ev h04 with h | h
              · left; exact h
              · right; left; exact h
            · rcases hc0_low ev hc0 with h | h | h
              · right; left; exact h.trans hs5_sp
              · right; right; left; rw [h, hs5_sp, bv_sub48_sub48]
              · right; right; right; rw [h, hs5_sp, bv_sub48_sub64]
            · right; left; exact hfc0_sp
            · right; left; exact hs6_sp
          let evsPre : List Event := evs04 ++ (evsC0 ++ [mkEvent fd_i5 fc0, mkEvent fd_i6 s6])
          refine ⟨s7, evsPre, _, hw7, ?_, hs7_mem ▸ hfc0_lfd,
            (fun q => (hs7_mem ▸ hfc0_perm q)),
            (fun q hq => hs7_mem ▸ hfc0_lazy q hq),
            (fun q hrx => hs7_mem ▸ hfc0_rx q hrx),
            hs7_pc, hs7_sp, hs7_x0, hs7_x1, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hevs04_split, hevs0]; dsimp only [evsPre, s6, progFd]
            simp [List.cons_append, List.append_assoc]
          · dsimp only [evsPre]
            simp only [List.length_append, List.length_cons, List.length_nil, h04_len, hc0_len]
          · dsimp only [evsPre]
            simp only [List.map_append, List.map_cons, List.map_nil, h04_tgt, hc0_tgt]
            simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
              fd_i5, fd_i6]
            rfl
          · intro ev hev; exact hpre_low ev hev
          · dsimp only [evsPre]
            simp only [List.flatMap_append, List.filter_append]
            rw [← List.append_assoc]; exact hpre_acc_r
          · dsimp only [evsPre]
            simp only [List.flatMap_append, List.filter_append]
            rw [← List.append_assoc]; exact hpre_acc_w

set_option maxHeartbeats 1600000 in
private theorem fd_trace_info (p : Preset) {fdBase c0Base c1Base c2Base c3Base : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hfdLoad : (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)).CodeLoaded s.mem)
    (hc0Load : (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded s.mem)
    (hc1Load : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s.mem)
    (hc2Load : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s.mem)
    (hc3Load : (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded s.mem)
    (hReach0 : CallReach (fdBase + 16#64) c0Base)
    (hReach1 : CallReach (c0Base + 16#64) c1Base)
    (hReach2 : CallReach (c0Base + 40#64) c2Base)
    (hReach3 : c1CallReach (c1Base + 12#64) c3Base)
    (hpc : s.pc = fdBase)
    (hw : DWalk (Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)) mkEvent 0 s f evs) :
    (∀ q, f.mem.perm q = s.mem.perm q) ∧
    (∀ q, s.mem.isLazyFree q = false → f.mem.isLazyFree q = false) ∧
    (∀ q, s.mem.perm q = some Perm.rx → f.mem.read8 q = s.mem.read8 q) ∧
    evs.length = (if p = .mainnet then 46 else 44) ∧
    evs.map Event.target =
      [none, none, none, none, some c0Base,
       none, none, none, none, some c1Base,
       none, none, none, some c3Base, none, none, none, none, none, none, none,
       none, none, none, none, none, some c2Base,
       none, none, none, none, none, none, none,
       none, none, none, none] ++
      (if p = .mainnet then [none, none, none, none, none, none, none, none]
       else [none, none, none, none, none, none]) ∧
    (∀ ev ∈ evs, ev.low = s.sp ∨ ev.low = s.sp - 48#64 ∨ ev.low = s.sp - 96#64 ∨ ev.low = s.sp - 112#64) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := s.readReg64 (argReg 0) + 48#64, bytes := 8 },
       { write := false, address := s.sp - 112#64, bytes := 8 },
       { write := false, address := s.sp - 104#64, bytes := 8 },
       { write := false, address := s.sp - 80#64, bytes := 8 },
       { write := false, address := s.sp - 72#64, bytes := 8 },
       { write := false, address := s.sp - 64#64, bytes := 8 },
       { write := false, address := s.sp - 96#64, bytes := 8 },
       { write := false, address := s.sp - 88#64, bytes := 8 },
       { write := false, address := s.sp - 32#64, bytes := 8 },
       { write := false, address := s.sp - 24#64, bytes := 8 },
       { write := false, address := s.sp - 16#64, bytes := 8 },
       { write := false, address := s.readReg64 (argReg 0) + BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset p), bytes := 8 },
       { write := false, address := s.sp - 48#64, bytes := 8 },
       { write := false, address := s.sp - 40#64, bytes := 8 }] ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s.sp - 48#64, bytes := 8 },
       { write := true, address := s.sp - 40#64, bytes := 8 },
       { write := true, address := s.sp - 32#64, bytes := 8 },
       { write := true, address := s.sp - 24#64, bytes := 8 },
       { write := true, address := s.sp - 96#64, bytes := 8 },
       { write := true, address := s.sp - 88#64, bytes := 8 },
       { write := true, address := s.sp - 80#64, bytes := 8 },
       { write := true, address := s.sp - 112#64, bytes := 8 },
       { write := true, address := s.sp - 104#64, bytes := 8 },
       { write := true, address := s.sp - 72#64, bytes := 8 },
       { write := true, address := s.sp - 64#64, bytes := 8 },
       { write := true, address := s.sp - 16#64, bytes := 8 },
       { write := true, address := s.readReg64 (argReg 1), bytes := 8 }] := by

  let progFd := Arm64.Program.ofWords fdBase (fdLinkedWords p fdBase c0Base)
  let fdArr := fdLinkedArr p fdBase c0Base
  have hfAt : ∀ (m' : Arm64.Memory) (k : Nat) (hk : k < fdArr.size),
      progFd.CodeLoaded m' →
      progFd.fetchMem m' (fdBase + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode fdArr[k]! := fun m' k hk hm' => by
    have hm'' : (Arm64.Program.ofWords fdBase fdArr.toList).CodeLoaded m' := by
      simpa [progFd, fdArr, fdLinkedWords, Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords] using hm'
    have h := fetch_word_at fdBase fdArr m' hm'' ⟨k, hk⟩
    simpa [progFd, fdArr, fdLinkedWords, Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords,
      getElem!_pos fdArr k hk] using h
  obtain ⟨s7, evsPre, evs7, hw7, hevs_pre, hfc0_lfd, hfc0_perm, hfc0_lazy, hfc0_rx,
      hs7_pc, hs7_sp, hs7_x0, hs7_x1, hpre_len, hpre_tgt, hpre_low, hpre_acc_r, hpre_acc_w⟩ :=
    fd_trace_pre p hfdLoad hc0Load hc1Load hc2Load hc3Load hReach0 hReach1 hReach2 hReach3 hpc hw
  have hs7_mem : s7.mem = s7.mem := rfl
  cases p with
  | mainnet =>
    have hf7 : progFd.fetchMem s7.mem (fdBase + 28#64) = some fd_iMain7 := by
      rw [hs7_mem]
      have h := hfAt s7.mem 7 (by dsimp only [fdArr]; rw [fd_linkedArr_size]; simp) hfc0_lfd
      have h7 : fdArr[7]! = (fdWords .mainnet)[7]! := by rfl
      rw [h7, fd_dec_w0_7] at h; simpa using h
    rcases hw7 with ⟨_, hfetch7, hisret7, _⟩ | ⟨_, hfetch7, _, hw8⟩
    · rw [hs7_pc, hf7] at hfetch7; cases hfetch7; simp [isReturn, fd_iMain7] at hisret7
    · rw [hs7_pc, hf7] at hfetch7; cases hfetch7
      let s8 := progFd.evalInst fd_iMain7 s7
      have hs8_eq : s8 = (s7.writeReg64 (.gpr 16#5) 0x1c0#64).advancePC := by
        dsimp only [s8, fd_iMain7, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
        rw [movz_movk_finalized_offset.1]; rfl
      have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq]; exact hs7_mem
      have hs8_pc : s8.pc = fdBase + 32#64 := by rw [hs8_eq]; simp [State.advancePC, State.writeReg64, hs7_pc]; bv_omega
      have hs8_sp : s8.sp = s.sp - 48#64 := by rw [hs8_eq]; exact hs7_sp
      have hs8_x0 : s8.readReg64 (.gpr 0#5) = s.readReg64 (argReg 0) := by
        rw [hs8_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 16#5 0#5 _ (by decide)]; exact hs7_x0
      have hs8_x1 : s8.readReg64 (argReg 1) = s.readReg64 (argReg 1) := by
        rw [hs8_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s7 16#5 1#5 _ (by decide)).trans hs7_x1
      have hs8_x16 : s8.readReg64 (.gpr 16#5) = 0x1c0#64 := by
        rw [hs8_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 16#5 (by decide) _
      have hf8 : progFd.fetchMem s8.mem (fdBase + 32#64) = some fd_iMain8 := by
        rw [hs8_mem]
        have h := hfAt s7.mem 8 (by dsimp only [fdArr]; rw [fd_linkedArr_size]; simp) hfc0_lfd
        have h8 : fdArr[8]! = (fdWords .mainnet)[8]! := by rfl
        rw [h8, fd_dec_w0_8] at h; simpa using h
      rcases hw8 with ⟨_, hfetch8, hisret8, _⟩ | ⟨_, hfetch8, _, hw9⟩
      · rw [hs8_pc, hf8] at hfetch8; cases hfetch8; simp [isReturn, fd_iMain8] at hisret8
      · rw [hs8_pc, hf8] at hfetch8; cases hfetch8
        let s9 := progFd.evalInst fd_iMain8 s8
        have hs9_eq : s9 = (s8.writeReg64 (.gpr 16#5) 0x2901c0#64).advancePC := by
          dsimp only [s9, fd_iMain8, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
          change (s8.writeReg64 (.gpr 16#5) (((s8.readReg64 (.gpr 16#5) &&& ~~~(0xffff#64 <<< 16)) |||
            ((0x0029#16 : BitVec 16).zeroExtend 64 <<< 16)))).advancePC = _
          rw [hs8_x16, movz_movk_finalized_offset.2]
        have hs9_mem : s9.mem = s7.mem := by rw [hs9_eq]; exact hs8_mem
        have hs9_pc : s9.pc = fdBase + 36#64 := by rw [hs9_eq]; simp [State.advancePC, State.writeReg64, hs8_pc]; bv_omega
        have hs9_sp : s9.sp = s.sp - 48#64 := by rw [hs9_eq]; exact hs8_sp
        have hs9_x0 : s9.readReg64 (.gpr 0#5) = s.readReg64 (argReg 0) := by
          rw [hs9_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 16#5 0#5 _ (by decide)]; exact hs8_x0
        have hs9_x1 : s9.readReg64 (argReg 1) = s.readReg64 (argReg 1) := by
          rw [hs9_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s8 16#5 1#5 _ (by decide)).trans hs8_x1
        have hs9_x16 : s9.readReg64 (.gpr 16#5) = 0x2901c0#64 := by
          rw [hs9_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 16#5 (by decide) _
        have hf9 : progFd.fetchMem s9.mem (fdBase + 36#64) = some fd_iMain9 := by
          rw [hs9_mem]
          have h := hfAt s7.mem 9 (by dsimp only [fdArr]; rw [fd_linkedArr_size]; simp) hfc0_lfd
          have h9 : fdArr[9]! = (fdWords .mainnet)[9]! := by rfl
          rw [h9, fd_dec_w0_9] at h; simpa using h
        rcases hw9 with ⟨_, hfetch9, hisret9, _⟩ | ⟨_, hfetch9, _, hw10⟩
        · rw [hs9_pc, hf9] at hfetch9; cases hfetch9; simp [isReturn, fd_iMain9] at hisret9
        · rw [hs9_pc, hf9] at hfetch9; cases hfetch9
          let s10 := progFd.evalInst fd_iMain9 s9
          have hea9 : evalAddrMode s9 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
              (s.readReg64 (argReg 0) + BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset .mainnet), none) := by
            simp only [evalAddrMode, extendVal_uxtx0, hs9_x16, hs9_x0]
            rfl
          have hstep10 : s10.status ≠ .Running ∨
              (s10.mem = s7.mem ∧ s10.pc = fdBase + 40#64 ∧ s10.sp = s.sp - 48#64 ∧
               s10.readReg64 (argReg 1) = s.readReg64 (argReg 1)) := by
            dsimp only [s10, fd_iMain9, Arm64.Program.evalInst, execInstWithSvc, execLdr]
            rw [hea9]; dsimp only
            rw [ite_eq_right (fun h => by simp [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned] at h)]
            by_cases h2 : (!s9.mem.canRead (s.readReg64 (argReg 0) + BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset .mainnet)) 8) = true
            · left; simp [h2, State.setStatus]
            · right; simp only [h2, Bool.false_eq_true, ↓reduceIte]
              refine ⟨hs9_mem, ?_, hs9_sp, ?_⟩
              · change s9.pc + 4#64 = fdBase + 40#64; rw [hs9_pc, BitVec.add_assoc]; rfl
              · exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s9 3#5 1#5 _ (by decide)).trans hs9_x1)
          rcases hstep10 with hnr10 | ⟨hs10_mem, hs10_pc, hs10_sp, hs10_x1⟩
          · rcases hw10 with ⟨hrun10, _, _, _⟩ | ⟨hrun10, _, _, _⟩ <;> exact absurd hrun10 hnr10
          · obtain ⟨evsTail, hwT, hevs_eq⟩ : ∃ evsTail,
                DWalk (Arm64.Program.ofWords fdBase (fdLinkedWords .mainnet fdBase c0Base)) mkEvent 0 s10 f evsTail ∧
                evs = evsPre ++ ([mkEvent fd_iMain7 s7, mkEvent fd_iMain8 s8, mkEvent fd_iMain9 s9] ++ evsTail) :=
              ⟨_, by simpa [depthAfter, isCall, isReturn, fd_iMain7, fd_iMain8, fd_iMain9, s10, s9, s8, progFd] using hw10,
                by rw [hevs_pre]; dsimp only [s8, s9, progFd]; simp [List.cons_append]⟩
            obtain ⟨ht_perm, ht_lazy, ht_rx, ht_len, ht_tgt, ht_low, ht_rd, ht_wr⟩ :=
              fd_trace_tail .mainnet (hs10_mem ▸ hfc0_lfd) (by simpa using hs10_pc) hwT
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro q; exact (ht_perm q).trans (hs10_mem ▸ hfc0_perm q)
            · intro q hq; exact ht_lazy q (hs10_mem ▸ hfc0_lazy q hq)
            · intro q hrx; exact (ht_rx q (hs10_mem ▸ (hfc0_perm q).trans hrx)).trans (hs10_mem ▸ hfc0_rx q hrx)
            · rw [hevs_eq]; simp only [List.length_append, List.length_cons, List.length_nil]
              rw [hpre_len, ht_len]; simp
            · rw [hevs_eq]; simp only [List.map_append, List.map_cons, List.map_nil, hpre_tgt]
              have hmt : evsTail.map Event.target = [none, none, none, none, none] := by
                rw [show [none, none, none, none, none] = List.replicate 5 (none : Option (BitVec 64)) from rfl,
                  List.eq_replicate_iff]
                refine ⟨by simp [ht_len], fun t ht => ?_⟩
                obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp ht; exact ht_tgt ev hev
              rw [hmt]; simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
                fd_iMain7, fd_iMain8, fd_iMain9]; rfl
            · intro ev hev; rw [hevs_eq] at hev
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
              rcases hev with hPre | ((rfl | rfl | rfl) | hT)
              · exact hpre_low ev hPre
              · right; left; exact hs7_sp
              · right; left; exact hs8_sp
              · right; left; exact hs9_sp
              · rcases ht_low ev hT with hl | hl
                · right; left; exact hl.trans hs10_sp
                · left; rw [hl, hs10_sp, bv_sub48_add_48]
            · rw [hevs_eq]; simp only [List.flatMap_append, List.filter_append]
              rw [hpre_acc_r, ht_rd, hs10_sp, bv_sub48_add_8]
              simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
                fd_iMain7, fd_iMain8, fd_iMain9, dataAccesses, Arm64.MemWidth.bytes,
                List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
                beq_self_eq_true, ↓reduceIte,
                List.cons_append, List.nil_append, List.append_nil]
              rw [hea9]
            · rw [hevs_eq]; simp only [List.flatMap_append, List.filter_append]
              rw [hpre_acc_w, ht_wr, hs10_x1]
              simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
                fd_iMain7, fd_iMain8, fd_iMain9, dataAccesses, Arm64.MemWidth.bytes,
                List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
                show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                List.cons_append, List.nil_append, List.append_nil]
  | minimal =>
    have hf7 : progFd.fetchMem s7.mem (fdBase + 28#64) = some fd_iMin7 := by
      rw [hs7_mem]
      have h := hfAt s7.mem 7 (by dsimp only [fdArr]; rw [fd_linkedArr_size]; simp) hfc0_lfd
      have h7 : fdArr[7]! = (fdWords .minimal)[7]! := by rfl
      rw [h7, fd_dec_w1_7] at h; simpa using h
    rcases hw7 with ⟨_, hfetch7, hisret7, _⟩ | ⟨_, hfetch7, _, hw8⟩
    · rw [hs7_pc, hf7] at hfetch7; cases hfetch7; simp [isReturn, fd_iMin7] at hisret7
    · rw [hs7_pc, hf7] at hfetch7; cases hfetch7
      let s8 := progFd.evalInst fd_iMin7 s7
      have hea7 : evalAddrMode s7 (.Offset (.gpr 0#5) 0x1bc0#64) =
          (s.readReg64 (argReg 0) + BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset .minimal), none) := by
        simp only [evalAddrMode, hs7_x0]
        rfl
      have hstep8 : s8.status ≠ .Running ∨
          (s8.mem = s7.mem ∧ s8.pc = fdBase + 32#64 ∧ s8.sp = s.sp - 48#64 ∧
           s8.readReg64 (argReg 1) = s.readReg64 (argReg 1)) := by
        dsimp only [s8, fd_iMin7, Arm64.Program.evalInst, execInstWithSvc, execLdr]
        rw [hea7]; dsimp only
        rw [ite_eq_right (fun h => by simp [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned] at h)]
        by_cases h2 : (!s7.mem.canRead (s.readReg64 (argReg 0) + BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset .minimal)) 8) = true
        · left; simp [h2, State.setStatus]
        · right; simp only [h2, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hs7_mem, ?_, hs7_sp, ?_⟩
          · change s7.pc + 4#64 = fdBase + 32#64; rw [hs7_pc, BitVec.add_assoc]; rfl
          · exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s7 3#5 1#5 _ (by decide)).trans hs7_x1)
      rcases hstep8 with hnr8 | ⟨hs8_mem, hs8_pc, hs8_sp, hs8_x1⟩
      · rcases hw8 with ⟨hrun8, _, _, _⟩ | ⟨hrun8, _, _, _⟩ <;> exact absurd hrun8 hnr8
      · obtain ⟨evsTail, hwT, hevs_eq⟩ : ∃ evsTail,
            DWalk (Arm64.Program.ofWords fdBase (fdLinkedWords .minimal fdBase c0Base)) mkEvent 0 s8 f evsTail ∧
            evs = evsPre ++ (mkEvent fd_iMin7 s7 :: evsTail) :=
          ⟨_, by simpa [depthAfter, isCall, isReturn, fd_iMin7, s8, progFd] using hw8,
            by rw [hevs_pre]⟩
        obtain ⟨ht_perm, ht_lazy, ht_rx, ht_len, ht_tgt, ht_low, ht_rd, ht_wr⟩ :=
          fd_trace_tail .minimal (hs8_mem ▸ hfc0_lfd) (by simpa using hs8_pc) hwT
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q; exact (ht_perm q).trans (hs8_mem ▸ hfc0_perm q)
        · intro q hq; exact ht_lazy q (hs8_mem ▸ hfc0_lazy q hq)
        · intro q hrx; exact (ht_rx q (hs8_mem ▸ (hfc0_perm q).trans hrx)).trans (hs8_mem ▸ hfc0_rx q hrx)
        · rw [hevs_eq]; simp only [List.length_append, List.length_cons]
          rw [hpre_len, ht_len]; simp
        · rw [hevs_eq]; simp only [List.map_append, List.map_cons, hpre_tgt]
          have hmt : evsTail.map Event.target = [none, none, none, none, none] := by
            rw [show [none, none, none, none, none] = List.replicate 5 (none : Option (BitVec 64)) from rfl,
              List.eq_replicate_iff]
            refine ⟨by simp [ht_len], fun t ht => ?_⟩
            obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp ht; exact ht_tgt ev hev
          rw [hmt]; simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent, fd_iMin7]; rfl
        · intro ev hev; rw [hevs_eq] at hev
          simp only [List.mem_append, List.mem_cons] at hev
          rcases hev with hPre | (rfl | hT)
          · exact hpre_low ev hPre
          · right; left; exact hs7_sp
          · rcases ht_low ev hT with hl | hl
            · right; left; exact hl.trans hs8_sp
            · left; rw [hl, hs8_sp, bv_sub48_add_48]
        · rw [hevs_eq]; simp only [List.flatMap_append, List.flatMap_cons, List.filter_append]
          rw [hpre_acc_r, ht_rd, hs8_sp, bv_sub48_add_8]
          simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
            fd_iMin7, dataAccesses, Arm64.MemWidth.bytes,
            List.filter_cons, List.filter_nil,
            beq_self_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append, hea7]
        · rw [hevs_eq]; simp only [List.flatMap_append, List.flatMap_cons, List.filter_append]
          rw [hpre_acc_w, ht_wr, hs8_x1]
          simp only [mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
            fd_iMin7, dataAccesses, Arm64.MemWidth.bytes,
            List.filter_cons, List.filter_nil,
            show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append]

/-! ### Caller Execution (`caller_prefix`, `caller_tail`, `eval_fn`) -/

private theorem filterMap_map_target (evs : List Event) (f : BitVec 64 → String) :
    evs.filterMap (fun ev => ev.target.map f) = (evs.filterMap Event.target).map f := by
  induction evs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : x.target with
    | none => simp [hx, ih]
    | some v => simp [hx, ih]

set_option maxHeartbeats 800000 in
private theorem caller_prefix (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (adm : machine.admissible e m a) :
    ∃ (fdBase c0Base c1Base c2Base c3Base : BitVec 64)
      (s1 s2 s3 s4 s5 : Arm64.State),
      e.textBytes = bytes0.size ∧
      e.entryOffset = 0 ∧
      e.mkEvent = mkEvent ∧
      e.prog = Arm64.Program.ofWords e.base (linkedWords e.base fdBase) ∧
      CallReach (e.base + 16#64) fdBase ∧
      CallReach (fdBase + 16#64) c0Base ∧
      CallReach (c0Base + 16#64) c1Base ∧
      CallReach (c0Base + 40#64) c2Base ∧
      c1CallReach (c1Base + 12#64) c3Base ∧
      e.calleeName fdBase = "lantern_get_finality_delay" ∧
      e.calleeName c0Base = "lantern_get_previous_epoch" ∧
      e.calleeName c1Base = "lantern_get_current_epoch" ∧
      e.calleeName c2Base = "lantern_saturating_sub" ∧
      e.calleeName c3Base = "lantern_compute_epoch_at_slot" ∧
      (∀ addr, Within fdBase.toNat (fdBytes a.preset).size addr → ¬Contract.stack e addr) ∧
      (∀ addr, Within c0Base.toNat 52 addr → ¬Contract.stack e addr) ∧
      (∀ addr, Within c1Base.toNat 24 addr → ¬Contract.stack e addr) ∧
      (∀ addr, Within c2Base.toNat 28 addr → ¬Contract.stack e addr) ∧
      (∀ addr, Within c3Base.toNat 20 addr → ¬Contract.stack e addr) ∧
      e.state.status = .Running ∧
      s1 = e.prog.evalInst i0 e.state ∧
      s2 = e.prog.evalInst i1 s1 ∧
      s3 = e.prog.evalInst i2 s2 ∧
      s4 = e.prog.evalInst i3 s3 ∧
      s5 = e.prog.evalInst (Arm64.Instr.bl (((callImm (e.base + 16#64) fdBase).signExtend 64) <<< 2)) s4 ∧
      e.prog.fetchMem e.state.mem e.state.pc = some i0 ∧
      e.prog.fetchMem s1.mem s1.pc = some i1 ∧
      e.prog.fetchMem s2.mem s2.pc = some i2 ∧
      e.prog.fetchMem s3.mem s3.pc = some i3 ∧
      e.prog.fetchMem s4.mem s4.pc = some (Arm64.Instr.bl (((callImm (e.base + 16#64) fdBase).signExtend 64) <<< 2)) ∧
      s1.status = .Running ∧ s2.status = .Running ∧ s3.status = .Running ∧ s4.status = .Running ∧ s5.status = .Running ∧
      s1.sp = e.state.sp - 32#64 ∧ s2.sp = e.state.sp - 32#64 ∧
      s3.sp = e.state.sp - 32#64 ∧ s4.sp = e.state.sp - 32#64 ∧ s5.sp = e.state.sp - 32#64 ∧
      s4.pc = e.base + 16#64 ∧
      s5.pc = fdBase ∧
      s5.readReg64 (argReg 0) = BitVec.ofNat 64 a.state ∧
      s5.readReg64 (argReg 1) = e.state.sp - 8#64 ∧
      s5.readReg64 (argReg 29) = e.state.sp - 32#64 ∧
      s5.readReg64 (argReg 30) = e.base + 20#64 ∧
      (∀ k, 18 ≤ k → k ≤ 28 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      (∀ p, s5.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → s5.mem.isLazyFree p = false) ∧
      (∀ q, e.state.mem.perm q = some Perm.rx → s5.mem.read8 q = e.state.mem.read8 q) ∧
      (Arm64.Program.ofWords e.base (linkedWords e.base fdBase)).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords fdBase (fdLinkedWords a.preset fdBase c0Base)).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c3Base (c3Words a.preset).toList).CodeLoaded s5.mem ∧
      (∀ q, ¬Contract.stack e q → s5.mem.read8 q = e.state.mem.read8 q) ∧
      s5.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 29) ∧
      s5.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 30) ∧
      s5.mem.read64 (e.state.sp - 16#64) = BitVec.ofNat 64 a.out := by
  rcases adm with ⟨⟨_, hadm⟩, hpreset⟩
  rcases hpreset with ⟨hText, hOff, hMkEv, fdBase, c0Base, c1Base, c2Base, c3Base,
    hProg, hReachFd, hReach0, hReach1, hReach2, hReach3,
    hNameFd, hName0, hName1, hName2, hName3,
    hfdLoad, hc0Load, hc1Load, hc2Load, hc3Load,
    hfdNoStk, hc0NoStk, hc1NoStk, hc2NoStk, hc3NoStk⟩
  let s0 := e.state
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by simpa [s0, hOff] using hadm.pc
  have hsp16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 144 := by
    have := hadm.stackBytes; simp [spec] at this; exact this
  have hsp144 : 144 ≤ s0.sp.toNat := by
    have := hadm.stackRoom; simp [spec] at this; exact this
  have hstackIn : ∀ (off : Nat) (hge : 8 ≤ off) (hle : off ≤ 144) (j : Nat) (hj : j < 8),
      Contract.stack e (s0.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := fun off hge hle j hj => by
    unfold Contract.stack; rw [hsb]
    exact bv_sub_off_add_lt144 s0.sp off j ⟨hge, hle⟩ (by omega) hsp144
  have hin_stk : ∀ (q : BitVec 64), Contract.stack e q →
      s0.mem.canRead q 1 = true ∧ s0.mem.canWrite q 1 = true := hadm.stackPerm
  have hload0 : (Arm64.Program.ofWords e.base (linkedWords e.base fdBase)).CodeLoaded s0.mem := by
    rw [← hProg]; exact hadm.loaded
  have hfetchAt : ∀ (k : Nat) (hk : k < (linkedArr e.base fdBase).size) (m' : Arm64.Memory),
      (Arm64.Program.ofWords e.base (linkedWords e.base fdBase)).CodeLoaded m' →
      e.prog.fetchMem m' (e.base + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode (linkedArr e.base fdBase)[k]! := fun k hk m' hm' => by
    rw [hProg]
    have hm'' : (Arm64.Program.ofWords e.base (linkedArr e.base fdBase).toList).CodeLoaded m' := by
      simpa [linkedWords, Lantern.Proofs.ARM64.lantern_is_in_inactivity_leak.linkedWords] using hm'
    have h := fetch_word_at e.base (linkedArr e.base fdBase) m' hm'' ⟨k, hk⟩
    simpa [linkedWords, Lantern.Proofs.ARM64.lantern_is_in_inactivity_leak.linkedWords, getElem!_pos (linkedArr e.base fdBase) k hk] using h
  have hget_lt4 : ∀ (k : Nat), k < 4 → (linkedArr e.base fdBase)[k]! = words0[k]! := fun k hk => by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hdec4 : Arm64.decode (linkedArr e.base fdBase)[4]! =
      some (Arm64.Instr.bl (((callImm (e.base + 16#64) fdBase).signExtend 64) <<< 2)) := by
    have h4 : (linkedArr e.base fdBase)[4]! = blWord (callImm (e.base + 16#64) fdBase) := rfl
    rw [h4]; exact decode_blWord (callImm (e.base + 16#64) fdBase)
  have hx0_0 : s0.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.state := by
    simpa [s0, argReg, argsList, IsInInactivityLeak.argsList] using hadm.argRegs 0 (by simp [argsList, IsInInactivityLeak.argsList])
  have hx1_0 : s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out := by
    simpa [s0, argReg, argsList, IsInInactivityLeak.argsList] using hadm.argRegs 1 (by simp [argsList, IsInInactivityLeak.argsList])
  -- Step 0: stp x29, x30, [sp, #-32]!
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0]; have h := hfetchAt 0 (by rw [caller_linkedArr_size]; decide) s0.mem hload0
    rw [hget_lt4 0 (by omega)] at h; simpa [dec_0] using h
  have hspAligned0 : checkAddrSPAligned s0 (.PreIndex .sp (-32#64)) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; exact hsp16
  have hcw0A : s0.mem.canWrite (s0.sp - 32#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 32#64) fun j hj => (hin_stk _ (hstackIn 32 (by omega) (by omega) j hj)).2
  have hcw0B : s0.mem.canWrite (s0.sp - 24#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 24#64) fun j hj => (hin_stk _ (hstackIn 24 (by omega) (by omega) j hj)).2
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hm0_cw0B : (s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (.gpr 29#5))).canWrite (s0.sp - 24#64) 8 = true := by
    rw [canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]; exact hcw0B
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (.gpr 29#5))).write64
      (s0.sp - 24#64) (s0.readReg64 (.gpr 30#5)))).writeReg64 .sp (s0.sp - 32#64)).advancePC) := by
    rw [hs1_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i0, execStp, MemWidth.bytes]
    have hea : evalAddrMode s0 (.PreIndex .sp (-32#64)) = (s0.sp - 32#64, some (.sp, s0.sp - 32#64)) := by
      simp only [evalAddrMode, State.readReg64, Prod.mk.injEq, Option.some.injEq]
      exact ⟨by bv_omega, trivial, by bv_omega⟩
    rw [hea]; dsimp only
    rw [ite_eq_right (fun h => by simp only [hspAligned0, Bool.not_true, Bool.false_eq_true] at h)]
    have hcw0_both : (s0.mem.canWrite (s0.sp - 32#64) 8 && s0.mem.canWrite (s0.sp - 32#64 + 8#64) 8) = true := by
      rw [bv_sub32_add_8, hcw0A, hcw0B]; rfl
    rw [ite_eq_right (fun h => by simp [hcw0_both] at h), bv_sub32_add_8]; rfl
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun0
  have hs1_pc : s1.pc = e.base + 4#64 := by rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem, hpc0]
  have hs1_sp : s1.sp = s0.sp - 32#64 := by rw [hs1_eq]; rfl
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
  have hs1_load : (Arm64.Program.ofWords e.base (linkedWords e.base fdBase)).CodeLoaded s1.mem :=
    codeLoaded_of_rx_eq hload0 hs1_rx hs1_perm hs1_lazy
  have hs1_fd : (Arm64.Program.ofWords fdBase (fdLinkedWords a.preset fdBase c0Base)).CodeLoaded s1.mem :=
    codeLoaded_of_rx_eq hfdLoad hs1_rx hs1_perm hs1_lazy
  have hs1_c0 : (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded s1.mem :=
    codeLoaded_of_rx_eq hc0Load hs1_rx hs1_perm hs1_lazy
  have hs1_c1 : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s1.mem :=
    codeLoaded_of_rx_eq hc1Load hs1_rx hs1_perm hs1_lazy
  have hs1_c2 : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s1.mem :=
    codeLoaded_of_rx_eq hc2Load hs1_rx hs1_perm hs1_lazy
  have hs1_c3 : (Arm64.Program.ofWords c3Base (c3Words a.preset).toList).CodeLoaded s1.mem :=
    codeLoaded_of_rx_eq hc3Load hs1_rx hs1_perm hs1_lazy
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.state := by rw [hs1_eq]; exact hx0_0
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out := by rw [hs1_eq]; exact hx1_0
  have hs1_regs : ∀ k, 18 ≤ k → k ≤ 30 → s1.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k _ _ => by
    rw [hs1_eq]; rfl
  have hs1_out : ∀ q, ¬Contract.stack e q → s1.mem.read8 q = s0.mem.read8 q := fun q hns => by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    rw [read8_write64_outside _ _ _ _ (fun j hj heq => hns (by subst heq; exact hstackIn 24 (by omega) (by omega) j hj))]
    exact read8_write64_outside _ _ _ _ (fun j hj heq => hns (by subst heq; exact hstackIn 32 (by omega) (by omega) j hj))
  have hs1_read29 : s1.mem.read64 (s0.sp - 32#64) = s0.readReg64 (argReg 29) := by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    have hsame : ∀ j < 8, ((s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (.gpr 29#5))).write64 (s0.sp - 24#64)
        (s0.readReg64 (.gpr 30#5))).read8 (s0.sp - 32#64 + BitVec.ofNat 64 j) =
        (s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (.gpr 29#5))).read8 (s0.sp - 32#64 + BitVec.ofNat 64 j) := fun j hj =>
      read8_write64_outside _ _ _ _ (fun k hk heq => by bv_omega)
    have hlhs : ((s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (.gpr 29#5))).write64 (s0.sp - 24#64)
        (s0.readReg64 (.gpr 30#5))).read64 (s0.sp - 32#64) =
        (s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (.gpr 29#5))).read64 (s0.sp - 32#64) := by
      unfold Arm64.Memory.read64; dsimp only
      have h0 := hsame 0 (by omega)
      rw [show s0.sp - 32#64 + 0#64 = s0.sp - 32#64 + BitVec.ofNat 64 0 from rfl,
        h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
        hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
    rw [hlhs, read64_write64]; rfl
  have hs1_read30 : s1.mem.read64 (s0.sp - 24#64) = s0.readReg64 (argReg 30) := by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    rw [read64_write64]; rfl
  -- Step 1: mov x29, sp
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc]; have h := hfetchAt 1 (by rw [caller_linkedArr_size]; decide) s1.mem hs1_load
    rw [hget_lt4 1 (by omega)] at h; simpa [dec_1] using h
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
    rw [hs2_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by rw [hs2_eq]; simp [State.advancePC, State.writeReg64, hs1_pc]; bv_omega
  have hs2_sp : s2.sp = s0.sp - 32#64 := by rw [hs2_eq]; exact hs1_sp
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.state := by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]; exact hs1_x0
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out := by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide)]; exact hs1_x1
  have hs2_x29 : s2.readReg64 (argReg 29) = s0.sp - 32#64 := by
    change s2.readReg64 (.gpr 29#5) = _
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_same _ 29#5 (by decide), hs1_sp]
  have hs2_regs : ∀ k, 18 ≤ k → k ≤ 30 → k ≠ 29 → s2.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk1 hk2 hne => by
    rw [hs2_eq, readReg64_advancePC, show argReg k = .gpr (BitVec.ofNat 5 k) from rfl]
    have hne' : BitVec.ofNat 5 k ≠ 29#5 := by intro heq; apply hne; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    rw [writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne', ← show argReg k = .gpr (BitVec.ofNat 5 k) from rfl]
    exact hs1_regs k hk1 hk2
  -- Step 2: str x1, [sp, #16]
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_pc, hs2_mem]; have h := hfetchAt 2 (by rw [caller_linkedArr_size]; decide) s1.mem hs1_load
    rw [hget_lt4 2 (by omega)] at h; simpa [dec_2] using h
  have hspAligned2 : checkAddrSPAligned s2 (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs2_sp]; exact sp_sub32_aligned16 s0.sp hsp16 (by omega)
  have hcw2 : s2.mem.canWrite (s0.sp - 16#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    exact canWrite8_of_canWrite1 s0.mem _ fun j hj => (hin_stk _ (hstackIn 16 (by omega) (by omega) j hj)).2
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = ((s2.setMem (s2.mem.write64 (s0.sp - 16#64) (BitVec.ofNat 64 a.out))).advancePC) := by
    rw [hs3_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i2, execStr, MemWidth.bytes]
    have hea : evalAddrMode s2 (.Offset .sp 16#64) = (s0.sp - 16#64, none) := by
      simp [evalAddrMode, State.readReg64, hs2_sp, bv_sub32_add_16]
    rw [hea]; dsimp only
    rw [ite_eq_right (fun h => by simp [hspAligned2] at h),
      ite_eq_right (fun h => by simp [hcw2] at h), hs2_x1]; rfl
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + 12#64 := by rw [hs3_eq]; simp [State.advancePC, State.setMem, hs2_pc]; bv_omega
  have hs3_sp : s3.sp = s0.sp - 32#64 := by rw [hs3_eq]; exact hs2_sp
  have hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p := fun p => by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem, hs2_mem]
    exact (perm_write64 _ _ p _).trans (hs1_perm p)
  have hs3_lazy : ∀ p, s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false := fun p hp => by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem, hs2_mem]
    exact isLazyFree_write64_false _ _ _ _ (hs1_lazy p hp)
  have hs3_rx : ∀ q, s0.mem.perm q = some Perm.rx → s3.mem.read8 q = s0.mem.read8 q := fun q hrx => by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem, hs2_mem]
    rw [read8_write64_of_rx _ _ _ q (hs2_mem ▸ hcw2) ((hs1_perm q).trans hrx)]; exact hs1_rx q hrx
  have hs3_load : (Arm64.Program.ofWords e.base (linkedWords e.base fdBase)).CodeLoaded s3.mem :=
    codeLoaded_of_rx_eq hload0 hs3_rx hs3_perm hs3_lazy
  have hs3_fd : (Arm64.Program.ofWords fdBase (fdLinkedWords a.preset fdBase c0Base)).CodeLoaded s3.mem :=
    codeLoaded_of_rx_eq hfdLoad hs3_rx hs3_perm hs3_lazy
  have hs3_c0 : (Arm64.Program.ofWords c0Base (c0LinkedWords c0Base c1Base c2Base)).CodeLoaded s3.mem :=
    codeLoaded_of_rx_eq hc0Load hs3_rx hs3_perm hs3_lazy
  have hs3_c1 : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s3.mem :=
    codeLoaded_of_rx_eq hc1Load hs3_rx hs3_perm hs3_lazy
  have hs3_c2 : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s3.mem :=
    codeLoaded_of_rx_eq hc2Load hs3_rx hs3_perm hs3_lazy
  have hs3_c3 : (Arm64.Program.ofWords c3Base (c3Words a.preset).toList).CodeLoaded s3.mem :=
    codeLoaded_of_rx_eq hc3Load hs3_rx hs3_perm hs3_lazy
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.state := by rw [hs3_eq]; exact hs2_x0
  have hs3_x29 : s3.readReg64 (argReg 29) = s0.sp - 32#64 := by rw [hs3_eq]; exact hs2_x29
  have hs3_regs : ∀ k, 18 ≤ k → k ≤ 30 → k ≠ 29 → s3.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk1 hk2 hne => by
    rw [hs3_eq]; exact hs2_regs k hk1 hk2 hne
  have hs3_out : ∀ q, ¬Contract.stack e q → s3.mem.read8 q = s0.mem.read8 q := fun q hns => by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem, hs2_mem]
    rw [read8_write64_outside _ _ _ _ (fun j hj heq => hns (by subst heq; exact hstackIn 16 (by omega) (by omega) j hj))]
    exact hs1_out q hns
  have hs3_slot_eq : ∀ (off : Nat), off = 32 ∨ off = 24 →
      s3.mem.read64 (s0.sp - BitVec.ofNat 64 off) = s1.mem.read64 (s0.sp - BitVec.ofNat 64 off) := fun off hoff => by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem, hs2_mem]
    have hsame : ∀ j < 8, (s1.mem.write64 (s0.sp - 16#64) (BitVec.ofNat 64 a.out)).read8
        (s0.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        s1.mem.read8 (s0.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := fun j hj =>
      read8_write64_outside _ _ _ _ (fun k hk heq => by rcases hoff with rfl | rfl <;> bv_omega)
    unfold Arm64.Memory.read64; dsimp only
    have h0 := hsame 0 (by omega)
    rw [show s0.sp - BitVec.ofNat 64 off + 0#64 = s0.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 0 from rfl,
      h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
      hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
  have hs3_read29 : s3.mem.read64 (s0.sp - 32#64) = s0.readReg64 (argReg 29) :=
    (hs3_slot_eq 32 (Or.inl rfl)).trans hs1_read29
  have hs3_read30 : s3.mem.read64 (s0.sp - 24#64) = s0.readReg64 (argReg 30) :=
    (hs3_slot_eq 24 (Or.inr rfl)).trans hs1_read30
  have hs3_read_out : s3.mem.read64 (s0.sp - 16#64) = BitVec.ofNat 64 a.out := by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem, hs2_mem]
    exact read64_write64 _ _ _
  -- Step 3: add x1, sp, #24
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc]; have h := hfetchAt 3 (by rw [caller_linkedArr_size]; decide) s3.mem hs3_load
    rw [hget_lt4 3 (by omega)] at h; simpa [dec_3] using h
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hs4_eq : s4 = (s3.writeReg64 (.gpr 1#5) (s3.sp + 24#64)).advancePC := by
    rw [hs4_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + 16#64 := by rw [hs4_eq]; simp [State.advancePC, State.writeReg64, hs3_pc]; bv_omega
  have hs4_sp : s4.sp = s0.sp - 32#64 := by rw [hs4_eq]; exact hs3_sp
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; rfl
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.state := by
    rw [hs4_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide)]; exact hs3_x0
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = s0.sp - 8#64 := by
    rw [hs4_eq, readReg64_advancePC, writeReg64_readReg64_same _ 1#5 (by decide), hs3_sp, bv_sub32_add_24]
  have hs4_x29 : s4.readReg64 (argReg 29) = s0.sp - 32#64 := by
    rw [hs4_eq, readReg64_advancePC, show argReg 29 = .gpr 29#5 from rfl,
      writeReg64_readReg64_diff _ 1#5 29#5 _ (by decide)]; exact hs3_x29
  have hs4_regs : ∀ k, 18 ≤ k → k ≤ 30 → k ≠ 29 → s4.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk1 hk2 hne => by
    rw [hs4_eq, readReg64_advancePC, show argReg k = .gpr (BitVec.ofNat 5 k) from rfl]
    have hne' : BitVec.ofNat 5 k ≠ 1#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    rw [writeReg64_readReg64_diff _ 1#5 (BitVec.ofNat 5 k) _ hne', ← show argReg k = .gpr (BitVec.ofNat 5 k) from rfl]
    exact hs3_regs k hk1 hk2 hne
  -- Step 4: bl fdBase
  let i4 := Arm64.Instr.bl (((callImm (e.base + 16#64) fdBase).signExtend 64) <<< 2)
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hs4_pc, hs4_mem]; simpa [hdec4, i4] using hfetchAt 4 (by rw [caller_linkedArr_size]; decide) s3.mem hs3_load
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 30#5) (s4.pc + 4#64)).setPC
      (s4.pc + (((callImm (e.base + 16#64) fdBase).signExtend 64) <<< 2)) := by
    rw [hs5_def]; rfl
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_mem : s5.mem = s3.mem := by rw [hs5_eq]; exact hs4_mem
  have hs5_sp : s5.sp = s0.sp - 32#64 := by rw [hs5_eq]; exact hs4_sp
  have hs5_pc : s5.pc = fdBase := by rw [hs5_eq]; simp only [State.setPC, hs4_pc]; exact callReach_add hReachFd
  have hs5_x0 : s5.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
    change s5.readReg64 (.gpr 0#5) = _; rw [hs5_eq, readReg64_setPC]
    exact (writeReg64_readReg64_diff s4 30#5 0#5 _ (by decide)).trans hs4_x0
  have hs5_x1 : s5.readReg64 (argReg 1) = s0.sp - 8#64 := by
    change s5.readReg64 (.gpr 1#5) = _; rw [hs5_eq, readReg64_setPC]
    exact (writeReg64_readReg64_diff s4 30#5 1#5 _ (by decide)).trans hs4_x1
  have hs5_x29 : s5.readReg64 (argReg 29) = s0.sp - 32#64 := by
    change s5.readReg64 (.gpr 29#5) = _; rw [hs5_eq, readReg64_setPC]
    exact (writeReg64_readReg64_diff s4 30#5 29#5 _ (by decide)).trans hs4_x29
  have hs5_x30 : s5.readReg64 (argReg 30) = e.base + 20#64 := by
    change s5.readReg64 (.gpr 30#5) = _; rw [hs5_eq, readReg64_setPC]
    rw [writeReg64_readReg64_same _ 30#5 (by decide), hs4_pc]; bv_omega
  have hs5_regs : ∀ k, 18 ≤ k → k ≤ 28 → s5.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hs5_eq, readReg64_setPC, show argReg k = .gpr (BitVec.ofNat 5 k) from rfl]
    have hne : BitVec.ofNat 5 k ≠ 30#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne, ← show argReg k = .gpr (BitVec.ofNat 5 k) from rfl]
    exact hs4_regs k hk1 (by omega) (by omega)
  exact ⟨fdBase, c0Base, c1Base, c2Base, c3Base, s1, s2, s3, s4, s5,
    hText, hOff, hMkEv, hProg, hReachFd, hReach0, hReach1, hReach2, hReach3,
    hNameFd, hName0, hName1, hName2, hName3,
    hfdNoStk, hc0NoStk, hc1NoStk, hc2NoStk, hc3NoStk,
    hrun0, hs1_def, hs2_def, hs3_def, hs4_def, hs5_def,
    hf0, hf1, hf2, hf3, hf4,
    hs1_run, hs2_run, hs3_run, hs4_run, hs5_run,
    hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp,
    hs4_pc, hs5_pc, hs5_x0, hs5_x1, hs5_x29, hs5_x30, hs5_regs,
    hs5_mem ▸ hs3_perm, hs5_mem ▸ hs3_lazy, hs5_mem ▸ hs3_rx,
    hs5_mem ▸ hs3_load, hs5_mem ▸ hs3_fd, hs5_mem ▸ hs3_c0, hs5_mem ▸ hs3_c1, hs5_mem ▸ hs3_c2, hs5_mem ▸ hs3_c3,
    hs5_mem ▸ hs3_out, hs5_mem ▸ hs3_read29, hs5_mem ▸ hs3_read30, hs5_mem ▸ hs3_read_out⟩

set_option maxHeartbeats 800000 in
private theorem caller_tail (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (fdBase : BitVec 64)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hent : spec.entry m a)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base fdBase))
    (fcFd : Arm64.State)
    (hfc_run : fcFd.status = .Running)
    (hfc_pc : fcFd.pc = e.base + 20#64)
    (hfc_sp : fcFd.sp = e.state.sp - 32#64)
    (hfc_perm : ∀ q, fcFd.mem.perm q = e.state.mem.perm q)
    (hfc_lazy : ∀ q, e.state.mem.isLazyFree q = false → fcFd.mem.isLazyFree q = false)
    (hfc_load : (Arm64.Program.ofWords e.base (linkedWords e.base fdBase)).CodeLoaded fcFd.mem)
    (hfc_read29 : fcFd.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 29))
    (hfc_read30 : fcFd.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 30))
    (hfc_read_out : fcFd.mem.read64 (e.state.sp - 16#64) = BitVec.ofNat 64 a.out)
    (hfc_read_tmp : fcFd.mem.read64 (e.state.sp - 8#64) =
      BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state))
    (hfc_cs : ∀ k, (18 ≤ k ∧ k ≤ 29) → fcFd.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 32#64 else e.state.readReg64 (argReg k)) :
    ∃ s5 s6 s7 s8 s9 s10 s11 sFinal : Arm64.State,
      s5 = e.prog.evalInst i5 fcFd ∧
      s6 = e.prog.evalInst i6 s5 ∧
      s7 = e.prog.evalInst i7 s6 ∧
      s8 = e.prog.evalInst i8 s7 ∧
      s9 = e.prog.evalInst i9 s8 ∧
      s10 = e.prog.evalInst i10 s9 ∧
      s11 = e.prog.evalInst i11 s10 ∧
      sFinal = e.prog.evalInst i12 s11 ∧
      e.prog.fetchMem fcFd.mem fcFd.pc = some i5 ∧
      e.prog.fetchMem s5.mem s5.pc = some i6 ∧
      e.prog.fetchMem s6.mem s6.pc = some i7 ∧
      e.prog.fetchMem s7.mem s7.pc = some i8 ∧
      e.prog.fetchMem s8.mem s8.pc = some i9 ∧
      e.prog.fetchMem s9.mem s9.pc = some i10 ∧
      e.prog.fetchMem s10.mem s10.pc = some i11 ∧
      e.prog.fetchMem s11.mem s11.pc = some i12 ∧
      s5.status = .Running ∧ s6.status = .Running ∧ s7.status = .Running ∧
      s8.status = .Running ∧ s9.status = .Running ∧ s10.status = .Running ∧
      s11.status = .Running ∧ sFinal.status = .Running ∧
      s5.sp = e.state.sp - 32#64 ∧ s6.sp = e.state.sp - 32#64 ∧ s7.sp = e.state.sp - 32#64 ∧
      s8.sp = e.state.sp - 32#64 ∧ s9.sp = e.state.sp - 32#64 ∧ s10.sp = e.state.sp - 32#64 ∧
      s11.sp = e.state.sp ∧ sFinal.sp = e.state.sp ∧
      sFinal.pc = e.state.readReg64 (argReg 30) ∧
      sFinal.readReg64 (argReg 0) = 0#64 ∧
      (∀ k, (18 ≤ k ∧ k ≤ 29) → sFinal.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      sFinal.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      (∀ q, ¬Within a.out 8 q → sFinal.mem.read8 q = fcFd.mem.read8 q) ∧
      sFinal.mem.read64 (addr a.out) =
        BitVec.ofNat 64 (if 4 < GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state
          then 1 else 0) := by
  have hsp16 : e.state.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 144 := by
    have := hadm.stackBytes; simp [spec] at this; exact this
  have hsp144 : 144 ≤ e.state.sp.toNat := by
    have := hadm.stackRoom; simp [spec] at this; exact this
  have hstackIn : ∀ (off : Nat) (hge : 8 ≤ off) (hle : off ≤ 144) (j : Nat) (hj : j < 8),
      Contract.stack e (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := fun off hge hle j hj => by
    unfold Contract.stack; rw [hsb]
    exact bv_sub_off_add_lt144 e.state.sp off j ⟨hge, hle⟩ (by omega) hsp144
  have hfetchAt : ∀ (k : Nat) (hk : k < (linkedArr e.base fdBase).size) (m' : Arm64.Memory),
      (Arm64.Program.ofWords e.base (linkedWords e.base fdBase)).CodeLoaded m' →
      e.prog.fetchMem m' (e.base + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode (linkedArr e.base fdBase)[k]! := fun k hk m' hm' => by
    rw [hProg]
    have hm'' : (Arm64.Program.ofWords e.base (linkedArr e.base fdBase).toList).CodeLoaded m' := by
      simpa [linkedWords, Lantern.Proofs.ARM64.lantern_is_in_inactivity_leak.linkedWords] using hm'
    have h := fetch_word_at e.base (linkedArr e.base fdBase) m' hm'' ⟨k, hk⟩
    simpa [linkedWords, Lantern.Proofs.ARM64.lantern_is_in_inactivity_leak.linkedWords, getElem!_pos (linkedArr e.base fdBase) k hk] using h
  -- Step 5: ldr x2, [sp, #24]
  have hf5 : e.prog.fetchMem fcFd.mem fcFd.pc = some i5 := by
    rw [hfc_pc]; have h := hfetchAt 5 (by rw [caller_linkedArr_size]; decide) fcFd.mem hfc_load
    have h5 : (linkedArr e.base fdBase)[5]! = words0[5]! := rfl
    rw [h5, dec_5] at h; simpa using h
  have hspAligned5 : checkAddrSPAligned fcFd (.Offset .sp 24#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hfc_sp]; exact sp_sub32_aligned16 e.state.sp hsp16 (by omega)
  have hcr5 : fcFd.mem.canRead (e.state.sp - 8#64) 8 = true := by
    apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 e.state.mem _ fun j hj => (hadm.stackPerm _ (hstackIn 8 (by omega) (by omega) j hj)).1
  let s5 := e.prog.evalInst i5 fcFd
  have hs5_eq : s5 = (fcFd.writeReg64 (.gpr 2#5)
      (BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state))).advancePC := by
    dsimp only [s5, Arm64.Program.evalInst, execInstWithSvc, i5, execLdr, MemWidth.bytes]
    have hea : evalAddrMode fcFd (.Offset .sp 24#64) = (e.state.sp - 8#64, none) := by
      simp [evalAddrMode, State.readReg64, hfc_sp, bv_sub32_add_24]
    rw [hea]; dsimp only
    rw [ite_eq_right (fun h => by simp [hspAligned5] at h), ite_eq_right (fun h => by simp [hcr5] at h)]
    change (fcFd.writeReg64 (.gpr 2#5) (fcFd.mem.read64 (e.state.sp - 8#64))).advancePC = _
    rw [hfc_read_tmp]
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hfc_run
  have hs5_pc : s5.pc = e.base + 24#64 := by rw [hs5_eq]; simp [State.advancePC, State.writeReg64, hfc_pc]; bv_omega
  have hs5_sp : s5.sp = e.state.sp - 32#64 := by rw [hs5_eq]; exact hfc_sp
  have hs5_mem : s5.mem = fcFd.mem := by rw [hs5_eq]; rfl
  have hs5_x2 : s5.readReg64 (.gpr 2#5) =
      BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state) := by
    rw [hs5_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 2#5 (by decide) _
  have hs5_cs : ∀ k, 18 ≤ k → k ≤ 29 → s5.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 32#64 else e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hs5_eq, readReg64_advancePC]
    have hne : BitVec.ofNat 5 k ≠ 2#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff fcFd 2#5 _ _ hne).trans (hfc_cs k ⟨hk1, hk2⟩)
  -- Step 6: cmp x2, #4
  have hf6 : e.prog.fetchMem s5.mem s5.pc = some i6 := by
    rw [hs5_pc, hs5_mem]; have h := hfetchAt 6 (by rw [caller_linkedArr_size]; decide) fcFd.mem hfc_load
    have h6 : (linkedArr e.base fdBase)[6]! = words0[6]! := rfl
    rw [h6, dec_6] at h; simpa using h
  let s6 := e.prog.evalInst i6 s5
  have hs6_eq : s6 = ((s5.writeReg64 .xzr (AddWithCarry64 (s5.readReg64 (.gpr 2#5)) (~~~4#64) true).1).setPState
      (AddWithCarry64 (s5.readReg64 (.gpr 2#5)) (~~~4#64) true).2).advancePC := by
    dsimp only [s6, Arm64.Program.evalInst, execInstWithSvc, i6, execAddSubImm, evalAddSub]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change ((s5.writeReg .W64 .xzr (AddWithCarry64 (s5.readReg64 (.gpr 2#5)) (~~~((4#12 : BitVec 12).zeroExtend 64)) true).1).setPState
      (AddWithCarry64 (s5.readReg64 (.gpr 2#5)) (~~~((4#12 : BitVec 12).zeroExtend 64)) true).2).advancePC = _
    rw [show ((4#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 4#64 from rfl]
    rfl
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hs5_run
  have hs6_pc : s6.pc = e.base + 28#64 := by rw [hs6_eq]; simp [State.advancePC, State.setPState, State.writeReg64, hs5_pc]; bv_omega
  have hs6_sp : s6.sp = e.state.sp - 32#64 := by rw [hs6_eq]; exact hs5_sp
  have hs6_mem : s6.mem = fcFd.mem := by rw [hs6_eq]; exact hs5_mem
  have hs6_pstate : s6.pstate = (AddWithCarry64
      (BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state))
      (~~~4#64) true).2 := by
    rw [hs6_eq]; simp [State.advancePC, State.setPState, hs5_x2]
  have hs6_cs : ∀ k, 18 ≤ k → k ≤ 29 → s6.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 32#64 else e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hs6_eq, readReg64_advancePC, readReg64_setPState]
    exact hs5_cs k hk1 hk2
  -- Step 7: cset x2, hi (csinc x2, xzr, xzr, ls)
  have hf7 : e.prog.fetchMem s6.mem s6.pc = some i7 := by
    rw [hs6_pc, hs6_mem]; have h := hfetchAt 7 (by rw [caller_linkedArr_size]; decide) fcFd.mem hfc_load
    have h7 : (linkedArr e.base fdBase)[7]! = words0[7]! := rfl
    rw [h7, dec_7] at h; simpa using h
  let s7 := e.prog.evalInst i7 s6
  have hprev_lt : GetPreviousEpoch.ref a.preset m a.state < 2 ^ 64 := GetPreviousEpoch.ref_lt a.preset m a.state
  have hval_cond : (if ConditionHolds .LS s6.pstate then (0#64 : BitVec 64) else 1#64) =
      BitVec.ofNat 64 (if 4 < GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state
        then 1 else 0) := by
    rw [hs6_pstate, cond_ls_cmp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases hgt : 4 < GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state
    · have hle : ¬(GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state ≤ 4) := by omega
      simp [hgt, hle]
    · have hle : GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state ≤ 4 := by omega
      simp [hgt, hle]
  have hs7_eq : s7 = (s6.writeReg64 (.gpr 2#5)
      (BitVec.ofNat 64 (if 4 < GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state
        then 1 else 0))).advancePC := by
    dsimp only [s7, Arm64.Program.evalInst, execInstWithSvc, i7, execCondSelect]
    have hxzr : s6.readReg .W64 .xzr = 0#64 := rfl
    rw [hxzr]; simp only [show (0#64 : BitVec 64) + 1#64 = 1#64 from rfl, hval_cond]; rfl
  have hs7_run : s7.status = .Running := by rw [hs7_eq]; exact hs6_run
  have hs7_pc : s7.pc = e.base + 32#64 := by rw [hs7_eq]; simp [State.advancePC, State.writeReg64, hs6_pc]; bv_omega
  have hs7_sp : s7.sp = e.state.sp - 32#64 := by rw [hs7_eq]; exact hs6_sp
  have hs7_mem : s7.mem = fcFd.mem := by rw [hs7_eq]; exact hs6_mem
  have hs7_x2 : s7.readReg64 (.gpr 2#5) =
      BitVec.ofNat 64 (if 4 < GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state
        then 1 else 0) := by
    rw [hs7_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 2#5 (by decide) _
  have hs7_cs : ∀ k, 18 ≤ k → k ≤ 29 → s7.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 32#64 else e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hs7_eq, readReg64_advancePC]
    have hne : BitVec.ofNat 5 k ≠ 2#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff s6 2#5 _ _ hne).trans (hs6_cs k hk1 hk2)
  -- Step 8: ldr x1, [sp, #16]
  have hf8 : e.prog.fetchMem s7.mem s7.pc = some i8 := by
    rw [hs7_pc, hs7_mem]; have h := hfetchAt 8 (by rw [caller_linkedArr_size]; decide) fcFd.mem hfc_load
    have h8 : (linkedArr e.base fdBase)[8]! = words0[8]! := rfl
    rw [h8, dec_8] at h; simpa using h
  have hspAligned8 : checkAddrSPAligned s7 (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs7_sp]; exact sp_sub32_aligned16 e.state.sp hsp16 (by omega)
  have hcr8 : s7.mem.canRead (e.state.sp - 16#64) 8 = true := by
    rw [hs7_mem]; apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 e.state.mem _ fun j hj => (hadm.stackPerm _ (hstackIn 16 (by omega) (by omega) j hj)).1
  let s8 := e.prog.evalInst i8 s7
  have hs8_eq : s8 = (s7.writeReg64 (.gpr 1#5) (BitVec.ofNat 64 a.out)).advancePC := by
    dsimp only [s8, Arm64.Program.evalInst, execInstWithSvc, i8, execLdr, MemWidth.bytes]
    have hea : evalAddrMode s7 (.Offset .sp 16#64) = (e.state.sp - 16#64, none) := by
      simp [evalAddrMode, State.readReg64, hs7_sp, bv_sub32_add_16]
    rw [hea]; dsimp only
    rw [ite_eq_right (fun h => by simp [hspAligned8] at h), ite_eq_right (fun h => by simp [hcr8] at h)]
    change (s7.writeReg64 (.gpr 1#5) (s7.mem.read64 (e.state.sp - 16#64))).advancePC = _
    rw [hs7_mem, hfc_read_out]
  have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hs7_run
  have hs8_pc : s8.pc = e.base + 36#64 := by rw [hs8_eq]; simp [State.advancePC, State.writeReg64, hs7_pc]; bv_omega
  have hs8_sp : s8.sp = e.state.sp - 32#64 := by rw [hs8_eq]; exact hs7_sp
  have hs8_mem : s8.mem = fcFd.mem := by rw [hs8_eq]; exact hs7_mem
  have hs8_x1 : s8.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out := by
    rw [hs8_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 1#5 (by decide) _
  have hs8_x2 : s8.readReg64 (.gpr 2#5) =
      BitVec.ofNat 64 (if 4 < GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state
        then 1 else 0) := by
    rw [hs8_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s7 1#5 2#5 _ (by decide)).trans hs7_x2
  have hs8_cs : ∀ k, 18 ≤ k → k ≤ 29 → s8.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 32#64 else e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hs8_eq, readReg64_advancePC]
    have hne : BitVec.ofNat 5 k ≠ 1#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff s7 1#5 _ _ hne).trans (hs7_cs k hk1 hk2)
  -- Step 9: str x2, [x1]
  have hf9 : e.prog.fetchMem s8.mem s8.pc = some i9 := by
    rw [hs8_pc, hs8_mem]; have h := hfetchAt 9 (by rw [caller_linkedArr_size]; decide) fcFd.mem hfc_load
    have h9 : (linkedArr e.base fdBase)[9]! = words0[9]! := rfl
    rw [h9, dec_9] at h; simpa using h
  have hout_fit : Fits a.out 8 := hent.2.2.2.1
  have hcw9 : s8.mem.canWrite (addr a.out) 8 = true := by
    rw [hs8_mem]
    have hw : ∀ j < 8, fcFd.mem.canWrite (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) 1 = true := fun j hj => by
      rw [canWrite_of_perm_eq hfc_perm]
      refine (hadm.writePerm _ ?_).2
      change Within a.out 8 _; rw [addr_add_toNat_eq a.out j (by unfold Fits at hout_fit; omega)]
      unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega
    exact canWrite8_of_canWrite1 fcFd.mem (addr a.out) hw
  let s9 := e.prog.evalInst i9 s8
  have hs9_eq : s9 = (s8.setMem (s8.mem.write64 (addr a.out)
      (BitVec.ofNat 64 (if 4 < GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state
        then 1 else 0)))).advancePC := by
    dsimp only [s9, Arm64.Program.evalInst, execInstWithSvc, i9, execStr, MemWidth.bytes]
    have hea : evalAddrMode s8 (.Offset (.gpr 1#5) 0#64) = (addr a.out, none) := by
      simp [evalAddrMode, hs8_x1, BitVec.add_zero]
    rw [hea]; dsimp only
    rw [ite_eq_right (fun h => by simp [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned] at h),
      ite_eq_right (fun h => by simp [hcw9] at h), hs8_x2]; rfl
  have hs9_run : s9.status = .Running := by rw [hs9_eq]; exact hs8_run
  have hs9_pc : s9.pc = e.base + 40#64 := by rw [hs9_eq]; simp [State.advancePC, State.setMem, hs8_pc]; bv_omega
  have hs9_sp : s9.sp = e.state.sp - 32#64 := by rw [hs9_eq]; exact hs8_sp
  have hs9_perm : ∀ p, s9.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs9_eq]; simp only [State.advancePC, State.setMem, hs8_mem]
    exact (perm_write64 _ _ p _).trans (hfc_perm p)
  have hs9_lazy : ∀ p, e.state.mem.isLazyFree p = false → s9.mem.isLazyFree p = false := fun p hp => by
    rw [hs9_eq]; simp only [State.advancePC, State.setMem, hs8_mem]
    exact isLazyFree_write64_false _ _ _ _ (hfc_lazy p hp)
  -- Clean: derive hs9_load directly via codeLoaded_write64_of_canWrite!
  have hs9_load : (Arm64.Program.ofWords e.base (linkedWords e.base fdBase)).CodeLoaded s9.mem := by
    rw [hs9_eq]; simp only [State.advancePC, State.setMem, hs8_mem]
    exact codeLoaded_write64_of_canWrite _ _ _ _ hfc_load (hs8_mem ▸ hcw9)
  have hs9_cs : ∀ k, 18 ≤ k → k ≤ 29 → s9.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 32#64 else e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hs9_eq]; exact hs8_cs k hk1 hk2
  have hs9_out_eq : ∀ q, ¬Within a.out 8 q → s9.mem.read8 q = fcFd.mem.read8 q := fun q hnw => by
    rw [hs9_eq]; simp only [State.advancePC, State.setMem, hs8_mem]
    apply read8_write64_outside; intro j hj heq; apply hnw; rw [heq]
    rw [show (addr a.out : BitVec 64) = BitVec.ofNat 64 a.out from rfl, addr_add_toNat_eq a.out j (by unfold Fits at hout_fit; omega)]
    unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega
  have hs9_out_val : s9.mem.read64 (addr a.out) =
      BitVec.ofNat 64 (if 4 < GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state
        then 1 else 0) := by
    rw [hs9_eq]; simp only [State.advancePC, State.setMem]; exact read64_write64 _ _ _
  have hs9_read29 : s9.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 29) := by
    have hdisj : ∀ j < 8, ¬Within a.out 8 (e.state.sp - 32#64 + BitVec.ofNat 64 j) := fun j hj hw =>
      (hadm.stackApart _ (hstackIn 32 (by omega) (by omega) j hj)).2.2 hw
    rw [← hfc_read29]; unfold Arm64.Memory.read64; dsimp only
    rw [show e.state.sp - 32#64 + 0#64 = e.state.sp - 32#64 + BitVec.ofNat 64 0 from rfl,
      hs9_out_eq _ (hdisj 0 (by omega)), hs9_out_eq _ (hdisj 1 (by omega)),
      hs9_out_eq _ (hdisj 2 (by omega)), hs9_out_eq _ (hdisj 3 (by omega)),
      hs9_out_eq _ (hdisj 4 (by omega)), hs9_out_eq _ (hdisj 5 (by omega)),
      hs9_out_eq _ (hdisj 6 (by omega)), hs9_out_eq _ (hdisj 7 (by omega))]
  have hs9_read30 : s9.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 30) := by
    have hdisj : ∀ j < 8, ¬Within a.out 8 (e.state.sp - 24#64 + BitVec.ofNat 64 j) := fun j hj hw =>
      (hadm.stackApart _ (hstackIn 24 (by omega) (by omega) j hj)).2.2 hw
    rw [← hfc_read30]; unfold Arm64.Memory.read64; dsimp only
    rw [show e.state.sp - 24#64 + 0#64 = e.state.sp - 24#64 + BitVec.ofNat 64 0 from rfl,
      hs9_out_eq _ (hdisj 0 (by omega)), hs9_out_eq _ (hdisj 1 (by omega)),
      hs9_out_eq _ (hdisj 2 (by omega)), hs9_out_eq _ (hdisj 3 (by omega)),
      hs9_out_eq _ (hdisj 4 (by omega)), hs9_out_eq _ (hdisj 5 (by omega)),
      hs9_out_eq _ (hdisj 6 (by omega)), hs9_out_eq _ (hdisj 7 (by omega))]
  -- Step 10: mov x0, #0
  have hf10 : e.prog.fetchMem s9.mem s9.pc = some i10 := by
    rw [hs9_pc]; have h := hfetchAt 10 (by rw [caller_linkedArr_size]; decide) s9.mem hs9_load
    have h10 : (linkedArr e.base fdBase)[10]! = words0[10]! := rfl
    rw [h10, dec_10] at h; simpa using h
  let s10 := e.prog.evalInst i10 s9
  have hs10_eq : s10 = (s9.writeReg64 (.gpr 0#5) 0#64).advancePC := rfl
  have hs10_run : s10.status = .Running := by rw [hs10_eq]; exact hs9_run
  have hs10_pc : s10.pc = e.base + 44#64 := by rw [hs10_eq]; simp [State.advancePC, State.writeReg64, hs9_pc]; bv_omega
  have hs10_sp : s10.sp = e.state.sp - 32#64 := by rw [hs10_eq]; exact hs9_sp
  have hs10_mem : s10.mem = s9.mem := by rw [hs10_eq]; rfl
  have hs10_x0 : s10.readReg64 (argReg 0) = 0#64 := by
    rw [hs10_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 0#5 (by decide) _
  have hs10_cs : ∀ k, 18 ≤ k → k ≤ 28 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hs10_eq, readReg64_advancePC, show argReg k = .gpr (BitVec.ofNat 5 k) from rfl]
    have hne : BitVec.ofNat 5 k ≠ 0#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    rw [writeReg64_readReg64_diff s9 0#5 (BitVec.ofNat 5 k) _ hne, ← show argReg k = .gpr (BitVec.ofNat 5 k) from rfl]
    have h := hs9_cs k hk1 (by omega)
    simp only [show k ≠ 29 from by omega, ite_false] at h; exact h
  -- Step 11: ldp x29, x30, [sp], #32
  have hf11 : e.prog.fetchMem s10.mem s10.pc = some i11 := by
    rw [hs10_pc, hs10_mem]; have h := hfetchAt 11 (by rw [caller_linkedArr_size]; decide) s9.mem hs9_load
    have h11 : (linkedArr e.base fdBase)[11]! = words0[11]! := rfl
    rw [h11, dec_11] at h; simpa using h
  have hspAligned11 : checkAddrSPAligned s10 (.PostIndex .sp 32#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs10_sp]; exact sp_sub32_aligned16 e.state.sp hsp16 (by omega)
  have hcr11A : s10.mem.canRead (e.state.sp - 32#64) 8 = true := by
    rw [hs10_mem]; apply canRead_of_perm_mono hs9_perm hs9_lazy
    exact canRead8_of_canRead1 e.state.mem _ fun j hj => (hadm.stackPerm _ (hstackIn 32 (by omega) (by omega) j hj)).1
  have hcr11B : s10.mem.canRead (e.state.sp - 24#64) 8 = true := by
    rw [hs10_mem]; apply canRead_of_perm_mono hs9_perm hs9_lazy
    exact canRead8_of_canRead1 e.state.mem _ fun j hj => (hadm.stackPerm _ (hstackIn 24 (by omega) (by omega) j hj)).1
  let s11 := e.prog.evalInst i11 s10
  have hs11_eq : s11 = (((s10.writeReg64 .sp e.state.sp).writeReg64 (.gpr 29#5) (e.state.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (e.state.readReg64 (argReg 30))).advancePC := by
    dsimp only [s11, Arm64.Program.evalInst, execInstWithSvc, i11, execLdp, MemWidth.bytes]
    have hea : evalAddrMode s10 (.PostIndex .sp 32#64) = (e.state.sp - 32#64, some (.sp, e.state.sp)) := by
      simp [evalAddrMode, State.readReg64, hs10_sp, bv_sub32_add_32]
    rw [hea]; dsimp only
    rw [ite_eq_right (fun h => by simp [hspAligned11] at h)]
    have hcr_both : (s10.mem.canRead (e.state.sp - 32#64) 8 && s10.mem.canRead (e.state.sp - 32#64 + 8#64) 8) = true := by
      rw [bv_sub32_add_8, hcr11A, hcr11B]; rfl
    rw [ite_eq_right (fun h => by simp [hcr_both] at h)]
    change (((s10.writeReg64 .sp e.state.sp).writeReg64 (.gpr 29#5) (s10.mem.read64 (e.state.sp - 32#64))).writeReg64 (.gpr 30#5)
      (s10.mem.read64 (e.state.sp - 32#64 + 8#64))).advancePC = _
    rw [bv_sub32_add_8, hs10_mem, hs9_read29, hs9_read30]
  have hs11_run : s11.status = .Running := by rw [hs11_eq]; exact hs10_run
  have hs11_pc : s11.pc = e.base + 48#64 := by rw [hs11_eq]; simp [State.advancePC, State.writeReg64, hs10_pc]; bv_omega
  have hs11_sp : s11.sp = e.state.sp := by rw [hs11_eq]; rfl
  have hs11_mem : s11.mem = s9.mem := by rw [hs11_eq]; exact hs10_mem
  have hs11_x0 : s11.readReg64 (argReg 0) = 0#64 := by
    rw [hs11_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide)).trans
      ((writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)).trans hs10_x0)
  have hs11_x29 : s11.readReg64 (argReg 29) = e.state.readReg64 (argReg 29) := by
    rw [hs11_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide)).trans (writeReg64_readReg64_same _ 29#5 (by decide) _)
  have hs11_x30 : s11.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
    rw [hs11_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
  have hs11_cs18 : ∀ k, 18 ≤ k → k ≤ 28 → s11.readReg64 (argReg k) = e.state.readReg64 (argReg k) := fun k hk1 hk2 => by
    rw [hs11_eq, readReg64_advancePC]
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    rw [show argReg k = .gpr (BitVec.ofNat 5 k) from rfl, writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30,
      writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29]
    exact hs10_cs k hk1 hk2
  -- Step 12: ret
  have hf12 : e.prog.fetchMem s11.mem s11.pc = some i12 := by
    rw [hs11_pc, hs11_mem]; have h := hfetchAt 12 (by rw [caller_linkedArr_size]; decide) s9.mem hs9_load
    have h12 : (linkedArr e.base fdBase)[12]! = words0[12]! := rfl
    rw [h12, dec_12] at h; simpa using h
  let sFinal := e.prog.evalInst i12 s11
  have hsF_eq : sFinal = s11.setPC (e.state.readReg64 (argReg 30)) := by
    dsimp only [sFinal, Arm64.Program.evalInst, execInstWithSvc, i12]
    rw [← show argReg 30 = .gpr 30#5 from rfl, hs11_x30]
  refine ⟨s5, s6, s7, s8, s9, s10, s11, sFinal,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12,
    hs5_run, hs6_run, hs7_run, hs8_run, hs9_run, hs10_run, hs11_run, (by rw [hsF_eq]; exact hs11_run),
    hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp, hs10_sp, hs11_sp, (by rw [hsF_eq]; exact hs11_sp),
    (by rw [hsF_eq]; rfl),
    (by rw [hsF_eq, readReg64_setPC]; exact hs11_x0),
    (fun k hk => by
      rw [hsF_eq, readReg64_setPC]
      by_cases hk29 : k = 29
      · subst hk29; exact hs11_x29
      · exact hs11_cs18 k hk.1 (by omega)),
    (by rw [hsF_eq, readReg64_setPC]; exact hs11_cs18 18 (by omega) (by omega)),
    (fun q hnw => by rw [hsF_eq]; dsimp only [State.setPC]; rw [hs11_mem]; exact hs9_out_eq q hnw),
    (by rw [hsF_eq]; dsimp only [State.setPC]; rw [hs11_mem]; exact hs9_out_val)⟩


private theorem getPreviousEpoch_ref_eq_of_within (p : Preset) (m1 m2 : Lantern.Reference.Memory) (state : Nat)
    (h : ∀ j < 8, m1 (addr (state + 48 + j)) = m2 (addr (state + 48 + j))) :
    GetPreviousEpoch.ref p m1 state = GetPreviousEpoch.ref p m2 state := by
  have hu : u64At m1 (state + 48) = u64At m2 (state + 48) := by
    unfold u64At; exact readLE_eq_of_within m1 m2 (state + 48) 8 (by omega) h
  rw [GetPreviousEpoch.ref_eq_sub, GetCurrentEpoch.ref_eq_computeEpochAtSlot,
    show GetCurrentEpoch.beaconStateSlotOffset = 48 from rfl, hu]
  rw [← show GetCurrentEpoch.beaconStateSlotOffset = 48 from rfl,
    ← GetCurrentEpoch.ref_eq_computeEpochAtSlot, ← GetPreviousEpoch.ref_eq_sub]

private theorem finalizedEpoch_eq_of_within (p : Preset) (m1 m2 : Lantern.Reference.Memory) (state : Nat)
    (h : ∀ j < 8, m1 (addr (state + GetFinalityDelay.finalizedCheckpointEpochOffset p + j)) =
      m2 (addr (state + GetFinalityDelay.finalizedCheckpointEpochOffset p + j))) :
    GetFinalityDelay.finalizedEpoch p m1 state = GetFinalityDelay.finalizedEpoch p m2 state := by
  unfold GetFinalityDelay.finalizedEpoch u64At
  exact readLE_eq_of_within m1 m2 (state + GetFinalityDelay.finalizedCheckpointEpochOffset p) 8 (by omega) h

set_option maxHeartbeats 2400000 in
private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (adm : machine.admissible e m a) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Contract.stack e) m a (project e f evs) ∧
      Returned e f ∧
      (dataBytes e false evs =
        ((DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩ ++
          DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state +
            BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset a.preset), 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p)))) ∧
      (dataBytes e true evs = DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩) ∧
      (calls e evs = ["lantern_get_finality_delay", "lantern_get_previous_epoch",
        "lantern_get_current_epoch", "lantern_compute_epoch_at_slot", "lantern_saturating_sub"]) ∧
      (evs.length = if a.preset = .mainnet then 59 else 57) := by
  have adm0 := adm
  rcases adm with ⟨⟨_, hadm⟩, _⟩
  obtain ⟨fdBase, c0Base, c1Base, c2Base, c3Base, s1, s2, s3, s4, s5,
    hText, hOff, hMkEv, hProg, hReachFd, hReach0, hReach1, hReach2, hReach3,
    hNameFd, hName0, hName1, hName2, hName3, hfdNoStk, hc0NoStk, hc1NoStk, hc2NoStk, hc3NoStk,
    hrun0, hs1_def, hs2_def, hs3_def, hs4_def, hs5_def, hf0, hf1, hf2, hf3, hf4,
    hs1_run, hs2_run, hs3_run, hs4_run, hs5_run,
    hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs4_pc, hs5_pc,
    hs5_x0, hs5_x1, hs5_x29, hs5_x30, hs5_regs,
    hs5_perm, hs5_lazy, hs5_rx, hs5_load, hs5_fd, hs5_c0, hs5_c1, hs5_c2, hs5_c3,
    hs5_out, hs5_read29, hs5_read30, hs5_read_out⟩ := caller_prefix e m a adm0
  have hsp16 : e.state.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 144 := by
    have := hadm.stackBytes; simp [spec] at this; exact this
  have hsp144 : 144 ≤ e.state.sp.toNat := by
    have := hadm.stackRoom; simp [spec] at this; exact this
  have hstackIn : ∀ (off : Nat) (hge : 8 ≤ off) (hle : off ≤ 144) (j : Nat) (hj : j < 8),
      Contract.stack e (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := fun off hge hle j hj => by
    unfold Contract.stack; rw [hsb]
    exact bv_sub_off_add_lt144 e.state.sp off j ⟨hge, hle⟩ (by omega) hsp144
  have hstackWithin : ∀ (off : Nat) (hge : 8 ≤ off) (hle : off ≤ 144) (q : BitVec 64),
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
  let tmpAddr : BitVec 64 := e.state.sp - 8#64
  have htmp_toNat : tmpAddr.toNat = e.state.sp.toNat - 8 := by
    change (e.state.sp - 8#64).toNat = e.state.sp.toNat - 8
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)]
    have := e.state.sp.isLt; omega
  have htmp_ofNat : BitVec.ofNat 64 tmpAddr.toNat = tmpAddr := BitVec.eq_of_toNat_eq (by simp)
  have htmp_fit : Fits tmpAddr.toNat 8 := by
    unfold Fits; rw [htmp_toNat]; have := e.state.sp.isLt; omega
  have htmp_within_stk : ∀ q, Within tmpAddr.toNat 8 q → Contract.stack e q :=
    hstackWithin 8 (by omega) (by omega)
  let aFd : GetFinalityDelay.Args := { preset := a.preset, state := a.state, out := tmpAddr.toNat }
  let mFd : Lantern.Reference.Memory := fun p => s5.mem.read8 p
  let eFd : Contract.Env :=
    { state := s5
      prog := Arm64.Program.ofWords fdBase (fdLinkedWords a.preset fdBase c0Base)
      base := fdBase
      textBytes := (fdBytes a.preset).size
      calleeName := e.calleeName
      mkEvent := mkEvent
      stackBytes := 112
      entryOffset := 0 }
  have hmFd_state : ∀ q, Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) q → mFd q = m q := fun q hq => by
    have hns : ¬Contract.stack e q := fun hst => (hadm.stackApart q hst).2.1 hq
    exact (hs5_out q hns).trans (hadm.memory q)
  have hmFd_prev : GetPreviousEpoch.ref a.preset mFd a.state = GetPreviousEpoch.ref a.preset m a.state := by
    apply getPreviousEpoch_ref_eq_of_within
    intro j hj
    apply hmFd_state
    change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
    have hmin : 56 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hst_fit; omega)]
    omega
  have hmFd_fin : GetFinalityDelay.finalizedEpoch a.preset mFd a.state =
      GetFinalityDelay.finalizedEpoch a.preset m a.state := by
    apply finalizedEpoch_eq_of_within
    intro j hj
    apply hmFd_state
    change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
    have hfin_bound : GetFinalityDelay.finalizedCheckpointEpochOffset a.preset + 8 ≤
        GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hst_fit; omega)]
    omega
  have heFd_stk_in_e : ∀ q, Contract.stack eFd q → Contract.stack e q := by
    intro q hq
    unfold Contract.stack at hq ⊢
    change s5.sp.toNat - 112 ≤ q.toNat ∧ q.toNat < s5.sp.toNat at hq
    have hs5_toNat : s5.sp.toNat = e.state.sp.toNat - 32 := by
      rw [hs5_sp, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64)]
      have := e.state.sp.isLt; omega
    rw [hs5_toNat] at hq
    rw [hsb]; omega
  have heFd_stk_disj_tmp : ∀ q, Contract.stack eFd q → ¬Within tmpAddr.toNat 8 q := by
    intro q hq hwt
    unfold Contract.stack at hq
    change s5.sp.toNat - 112 ≤ q.toNat ∧ q.toNat < s5.sp.toNat at hq
    have hs5_toNat : s5.sp.toNat = e.state.sp.toNat - 32 := by
      rw [hs5_sp, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64)]
      have := e.state.sp.isLt; omega
    unfold Within at hwt
    rw [hs5_toNat] at hq; rw [htmp_toNat] at hwt
    omega
  have hentFd : GetFinalityDelay.spec.entry mFd aFd := by
    refine ⟨hent.1, hent.2.1, ?_, htmp_fit, ?_, ?_⟩
    · dsimp only [aFd]
      have := congrArg BitVec.toNat (sp_sub8_aligned8 e.state.sp hsp16 (by omega))
      rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at this
      exact this
    · dsimp only [aFd]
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
    · dsimp only [aFd]
      rw [hmFd_fin, hmFd_prev]
      exact hent.2.2.2.2.2
  have hfd_placed : fdBase.toNat + (fdBytes a.preset).size ≤ 2 ^ 64 := by
    have hcl := hs5_fd
    rw [Arm64.Program.CodeLoaded] at hcl
    have hlen : (Arm64.Program.ofWords fdBase (fdLinkedWords a.preset fdBase c0Base)).code.length =
        (fdBytes a.preset).size := by
      rw [ofWords_code_length, fdLinkedWords, Lantern.Proofs.ARM64.lantern_get_finality_delay.linkedWords]
      cases a.preset <;> simp [fd_linkedArr_size, fdBytes,
        Lantern.Proofs.ARM64.lantern_get_finality_delay.presetBytes] <;> rfl
    rw [← hlen]; exact hcl.2.1
  have hadmFd : Lantern.ARM64.lantern_get_finality_delay.machine.admissible eFd mFd aFd := by
    have hpresetFd : Lantern.Proofs.ARM64.lantern_get_finality_delay.HasCalleePreset eFd a.preset := by
      refine ⟨rfl, rfl, rfl, c0Base, c1Base, c2Base, c3Base, rfl, hReach0, hReach1, hReach2, hReach3,
        hName0, hName1, hName2, hName3, hs5_c0, hs5_c1, hs5_c2, hs5_c3, ?_, ?_, ?_, ?_⟩
      · intro addr ha hst; exact hc0NoStk addr ha (heFd_stk_in_e addr hst)
      · intro addr ha hst; exact hc1NoStk addr ha (heFd_stk_in_e addr hst)
      · intro addr ha hst; exact hc2NoStk addr ha (heFd_stk_in_e addr hst)
      · intro addr ha hst; exact hc3NoStk addr ha (heFd_stk_in_e addr hst)
    refine ⟨⟨⟨a.preset, hpresetFd⟩, ?_⟩, hpresetFd⟩
    refine
      { loaded := hs5_fd
        placed := hfd_placed
        running := hs5_run
        pc := by dsimp [eFd]; rw [BitVec.add_zero]; exact hs5_pc
        memory := fun _ => rfl
        argCount := by
          simp [Lantern.Proofs.ARM64.lantern_get_finality_delay.argsList,
            Lantern.Reference.GetFinalityDelay.argsList]
        argRegs := fun i hi => by
          simp only [Lantern.Proofs.ARM64.lantern_get_finality_delay.argsList,
            Lantern.Reference.GetFinalityDelay.argsList, List.length_cons, List.length_nil] at hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · exact hs5_x0
          · dsimp only [eFd, Lantern.Proofs.ARM64.lantern_get_finality_delay.argsList,
              Lantern.Reference.GetFinalityDelay.argsList, aFd, List.getElem_cons_succ, List.getElem_cons_zero]
            rw [htmp_ofNat]; exact hs5_x1
        argFit := fun x hx => by
          simp only [Lantern.Proofs.ARM64.lantern_get_finality_delay.argsList,
            Lantern.Reference.GetFinalityDelay.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          dsimp only [aFd] at hx
          rcases hx with rfl | rfl
          · have h := hent.2.1; unfold Fits at h
            cases hpr : a.preset <;> simp [GetCurrentEpoch.beaconStateMinBytes, hpr] at h <;> omega
          · unfold Fits at htmp_fit; omega
        spAligned := by
          rw [hs5_sp]; exact sp_sub32_aligned16 e.state.sp hsp16 (by omega)
        stackBytes := rfl
        stackRoom := by
          have hs5_toNat : s5.sp.toNat = e.state.sp.toNat - 32 := by
            rw [hs5_sp, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64)]
            have := e.state.sp.isLt; omega
          rw [hs5_toNat]; change 112 ≤ _; omega
        stackApart := fun q hq => by
          have hqe := heFd_stk_in_e q hq
          refine ⟨?_, (hadm.stackApart q hqe).2.1, heFd_stk_disj_tmp q hq⟩
          intro him; exact hfdNoStk q him hqe
        dataApart := fun q hwt him => by
          exact hfdNoStk q him (htmp_within_stk q hwt)
        stackPerm := fun q hq => by
          have hqe := heFd_stk_in_e q hq
          have hp := hadm.stackPerm q hqe
          exact ⟨canRead_of_perm_mono hs5_perm hs5_lazy q 1 hp.1,
            by rw [canWrite_of_perm_eq hs5_perm]; exact hp.2⟩
        readPerm := fun q hr => by
          exact canRead_of_perm_mono hs5_perm hs5_lazy q 1 (hadm.readPerm q hr)
        writePerm := fun q hwt => by
          have hp := hadm.stackPerm q (htmp_within_stk q hwt)
          exact ⟨canRead_of_perm_mono hs5_perm hs5_lazy q 1 hp.1,
            by rw [canWrite_of_perm_eq hs5_perm]; exact hp.2⟩ }
  obtain ⟨⟨fcFd_raw, runFd, ⟨evsFd, hwFd, hrunFd_eq⟩⟩, hspecFd⟩ :=
    _root_.Lantern.ARM64.lantern_get_finality_delay.equal eFd mFd aFd hentFd hadmFd
  let fcFd : Arm64.State := fcFd_raw
  obtain ⟨hGuarFd, hRetFd⟩ := hspecFd fcFd runFd ⟨evsFd, hwFd, hrunFd_eq⟩
  have hfcFd_run : fcFd.status = .Running := DWalk.alive hwFd
  have hfcFd_pc : fcFd.pc = e.base + 20#64 := hRetFd.1.trans hs5_x30
  have hfcFd_sp : fcFd.sp = e.state.sp - 32#64 := hRetFd.2.1.trans hs5_sp
  have hfcFd_cs : ∀ k, (18 ≤ k ∧ k ≤ 29) → fcFd.readReg64 (argReg k) =
      if k = 29 then e.state.sp - 32#64 else e.state.readReg64 (argReg k) := fun k ⟨hk1, hk2⟩ => by
    by_cases hk29 : k = 29
    · subst hk29; simpa using (hRetFd.2.2.1 29 (by omega) (by omega)).trans hs5_x29
    · by_cases hk18 : k = 18
      · subst hk18; simpa using hRetFd.2.2.2.trans (hs5_regs 18 (by omega) (by omega))
      · have h := (hRetFd.2.2.1 k (by omega) (by omega)).trans (hs5_regs k (by omega) (by omega))
        simpa [hk29] using h
  obtain ⟨hfcFd_perm', hfcFd_lazy', hfcFd_rx', hfcFd_len, hfcFd_tgt, hfcFd_low, hfcFd_rd, hfcFd_wr⟩ :=
    fd_trace_info a.preset hs5_fd hs5_c0 hs5_c1 hs5_c2 hs5_c3 hReach0 hReach1 hReach2 hReach3 hs5_pc hwFd
  have hfcFd_perm : ∀ q, fcFd.mem.perm q = e.state.mem.perm q := fun q => (hfcFd_perm' q).trans (hs5_perm q)
  have hfcFd_lazy : ∀ q, e.state.mem.isLazyFree q = false → fcFd.mem.isLazyFree q = false := fun q hq =>
    hfcFd_lazy' q (hs5_lazy q hq)
  have hfcFd_rx : ∀ q, e.state.mem.perm q = some Perm.rx → fcFd.mem.read8 q = e.state.mem.read8 q := fun q hrx =>
    (hfcFd_rx' q ((hs5_perm q).trans hrx)).trans (hs5_rx q hrx)
  have hfcFd_load : (Arm64.Program.ofWords e.base (linkedWords e.base fdBase)).CodeLoaded fcFd.mem :=
    codeLoaded_of_rx_eq (hProg ▸ hadm.loaded) hfcFd_rx hfcFd_perm hfcFd_lazy
  have hfcFd_unchanged : ∀ q, ¬Within tmpAddr.toNat 8 q → ¬Contract.stack eFd q → fcFd.mem.read8 q = s5.mem.read8 q := by
    intro q hnt hns
    have hmem : fcFd.mem.read8 q = runFd.after q := by rw [hrunFd_eq]; rfl
    rw [hmem]
    exact hGuarFd.unchanged q hnt (fun hr => absurd hr (by simp [GetFinalityDelay.spec])) hns
  have hfcFd_out_e : ∀ q, ¬Contract.stack e q → fcFd.mem.read8 q = e.state.mem.read8 q := by
    intro q hns
    have hnt : ¬Within tmpAddr.toNat 8 q := fun h => hns (htmp_within_stk q h)
    have hneFd : ¬Contract.stack eFd q := fun h => hns (heFd_stk_in_e q h)
    exact (hfcFd_unchanged q hnt hneFd).trans (hs5_out q hns)
  have hfcFd_slot_eq : ∀ (off : Nat) (hoff : off = 32 ∨ off = 24 ∨ off = 16),
      fcFd.mem.read64 (e.state.sp - BitVec.ofNat 64 off) = s5.mem.read64 (e.state.sp - BitVec.ofNat 64 off) := by
    intro off hoff
    have hsame : ∀ j < 8, fcFd.mem.read8 (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        s5.mem.read8 (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      intro j hj
      apply hfcFd_unchanged
      · intro hw; unfold Within at hw; rw [htmp_toNat] at hw
        have heq := bv_sub_off_add_eq144 e.state.sp off j (by rcases hoff with rfl | rfl | rfl <;> omega)
          (by rcases hoff with rfl | rfl | rfl <;> omega) (by omega) hsp144
        rcases hoff with rfl | rfl | rfl <;> omega
      · intro hst; unfold Contract.stack at hst
        change s5.sp.toNat - 112 ≤ _ ∧ _ < s5.sp.toNat at hst
        have hs5_toNat : s5.sp.toNat = e.state.sp.toNat - 32 := by
          rw [hs5_sp, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64)]
          have := e.state.sp.isLt; omega
        have heq := bv_sub_off_add_eq144 e.state.sp off j (by rcases hoff with rfl | rfl | rfl <;> omega)
          (by rcases hoff with rfl | rfl | rfl <;> omega) (by omega) hsp144
        rw [hs5_toNat] at hst; rcases hoff with rfl | rfl | rfl <;> omega
    unfold Arm64.Memory.read64; dsimp only
    rw [show e.state.sp - BitVec.ofNat 64 off + 0#64 = e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 0 from rfl,
      hsame 0 (by omega), hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
      hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
  have hfcFd_read29 : fcFd.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 29) :=
    (hfcFd_slot_eq 32 (Or.inl rfl)).trans hs5_read29
  have hfcFd_read30 : fcFd.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 30) :=
    (hfcFd_slot_eq 24 (Or.inr (Or.inl rfl))).trans hs5_read30
  have hfcFd_read_out : fcFd.mem.read64 (e.state.sp - 16#64) = BitVec.ofNat 64 a.out :=
    (hfcFd_slot_eq 16 (Or.inr (Or.inr rfl))).trans hs5_read_out
  have hfcFd_read_tmp : fcFd.mem.read64 (e.state.sp - 8#64) =
      BitVec.ofNat 64 (GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state) := by
    have hres := hGuarFd.result
    rw [show (Lantern.Reference.GetFinalityDelay.spec.result :
        Lantern.Reference.Memory → GetFinalityDelay.Args → Nat → Lantern.Reference.Memory → Prop) =
        GetFinalityDelay.result from rfl, GetFinalityDelay.result_iff hentFd.2.2.2.2.2] at hres
    have hread_eq := Mem.read64_toNat_eq_u64At fcFd.mem (fun p => fcFd.mem.read8 p) (fun _ => rfl) tmpAddr.toNat
    have hhold : u64At (fun p => fcFd.mem.read8 p) tmpAddr.toNat =
        GetPreviousEpoch.ref a.preset mFd a.state - GetFinalityDelay.finalizedEpoch a.preset mFd a.state := by
      have hh : HoldsU64 runFd.after tmpAddr.toNat
          (GetPreviousEpoch.ref a.preset mFd a.state - GetFinalityDelay.finalizedEpoch a.preset mFd a.state) := hres.2
      rw [hrunFd_eq] at hh
      exact hh.2
    have hsub_lt : GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state < 2 ^ 64 := by
      have := GetPreviousEpoch.ref_lt a.preset m a.state; omega
    apply BitVec.eq_of_toNat_eq
    rw [show e.state.sp - 8#64 = addr tmpAddr.toNat from htmp_ofNat.symm, hread_eq, hhold,
      hmFd_prev, hmFd_fin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt]
  -- Caller tail (i5..i12)
  obtain ⟨s5t, s6t, s7t, s8t, s9t, s10t, s11t, sFinal,
    hs5t_def, hs6t_def, hs7t_def, hs8t_def, hs9t_def, hs10t_def, hs11t_def, hsF_def,
    hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12,
    hs5t_run, hs6t_run, hs7t_run, hs8t_run, hs9t_run, hs10t_run, hs11t_run, hsF_run,
    hs5t_sp, hs6t_sp, hs7t_sp, hs8t_sp, hs9t_sp, hs10t_sp, hs11t_sp, hsF_sp,
    hsF_pc, hsF_x0, hsF_cs, hsF_x18, hsF_out_eq, hsF_out_val⟩ :=
    caller_tail e m a fdBase hadm hent hProg fcFd hfcFd_run hfcFd_pc hfcFd_sp
      hfcFd_perm hfcFd_lazy hfcFd_load hfcFd_read29 hfcFd_read30 hfcFd_read_out hfcFd_read_tmp hfcFd_cs
  let i4 := Arm64.Instr.bl (((callImm (e.base + 16#64) fdBase).signExtend 64) <<< 2)
  let evsAfter := [e.mkEvent i5 fcFd, e.mkEvent i6 s5t, e.mkEvent i7 s6t, e.mkEvent i8 s7t,
    e.mkEvent i9 s8t, e.mkEvent i10 s9t, e.mkEvent i11 s10t, e.mkEvent i12 s11t]
  have hwAfter : DWalk e.prog e.mkEvent 0 fcFd sFinal evsAfter := by
    refine dwalk_flat_step hfcFd_run hf5 (by decide) (by decide) ?_; rw [← hs5t_def]
    refine dwalk_flat_step hs5t_run hf6 (by decide) (by decide) ?_; rw [← hs6t_def]
    refine dwalk_flat_step hs6t_run hf7 (by decide) (by decide) ?_; rw [← hs7t_def]
    refine dwalk_flat_step hs7t_run hf8 (by decide) (by decide) ?_; rw [← hs8t_def]
    refine dwalk_flat_step hs8t_run hf9 (by decide) (by decide) ?_; rw [← hs9t_def]
    refine dwalk_flat_step hs9t_run hf10 (by decide) (by decide) ?_; rw [← hs10t_def]
    refine dwalk_flat_step hs10t_run hf11 (by decide) (by decide) ?_; rw [← hs11t_def]
    rw [hsF_def]; exact .last hs11t_run hf12 (by decide) (by rw [← hsF_def]; exact hsF_run)
  obtain ⟨evs, hevs_def⟩ : ∃ evs, evs =
      [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4] ++
        (evsFd ++ evsAfter) := ⟨_, rfl⟩
  have hwAll : DWalk e.prog e.mkEvent 0 e.state sFinal evs := by
    rw [hevs_def]
    refine dwalk_flat_step hrun0 hf0 (by decide) (by decide) ?_; rw [← hs1_def]
    refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2_def]
    refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3_def]
    refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4_def]
    refine .step hs4_run hf4 (fun h => by simp [isReturn, i4] at h) ?_
    have hi4_da : depthAfter i4 0 = 1 := rfl
    rw [hi4_da, ← hs5_def]
    have hhwFd : DWalk (Arm64.Program.ofWords fdBase (fdLinkedWords a.preset fdBase c0Base)) e.mkEvent 0 s5 fcFd evsFd := by
      rw [hMkEv]; exact hwFd
    have hwAfter' : DWalk (Arm64.Program.ofWords e.base (linkedWords e.base fdBase)) e.mkEvent 0 fcFd sFinal evsAfter :=
      hProg ▸ hwAfter
    have hcomp := dwalk_compose_call (k := 1) (by omega) hhwFd hwAfter'
    rw [Nat.zero_add] at hcomp; exact hProg ▸ hcomp
  have hlen : evs.length = if a.preset = .mainnet then 59 else 57 := by
    rw [hevs_def]; dsimp only [evsAfter]; simp only [List.length_append, List.length_cons, List.length_nil]
    rw [hfcFd_len]
    cases a.preset <;> rfl
  have hcalls : calls e evs = ["lantern_get_finality_delay", "lantern_get_previous_epoch",
      "lantern_get_current_epoch", "lantern_compute_epoch_at_slot", "lantern_saturating_sub"] := by
    unfold calls; rw [filterMap_map_target]
    rw [hevs_def]; dsimp only [evsAfter]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    have ht0 : (e.mkEvent i0 e.state).target = none := by rw [hMkEv]; rfl
    have ht1 : (e.mkEvent i1 s1).target = none := by rw [hMkEv]; rfl
    have ht2 : (e.mkEvent i2 s2).target = none := by rw [hMkEv]; rfl
    have ht3 : (e.mkEvent i3 s3).target = none := by rw [hMkEv]; rfl
    have ht4 : (e.mkEvent i4 s4).target = some fdBase := by
      rw [hMkEv, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent]
      change (if isCall i4 then some (s4.pc + (((callImm (e.base + 16#64) fdBase).signExtend 64) <<< 2)) else none) = _
      have hic : isCall i4 = true := rfl
      rw [hic]; simp only [↓reduceIte, hs4_pc, callReach_add hReachFd]
    have ht5 : (e.mkEvent i5 fcFd).target = none := by rw [hMkEv]; rfl
    have ht6 : (e.mkEvent i6 s5t).target = none := by rw [hMkEv]; rfl
    have ht7 : (e.mkEvent i7 s6t).target = none := by rw [hMkEv]; rfl
    have ht8 : (e.mkEvent i8 s7t).target = none := by rw [hMkEv]; rfl
    have ht9 : (e.mkEvent i9 s8t).target = none := by rw [hMkEv]; rfl
    have ht10 : (e.mkEvent i10 s9t).target = none := by rw [hMkEv]; rfl
    have ht11 : (e.mkEvent i11 s10t).target = none := by rw [hMkEv]; rfl
    have ht12 : (e.mkEvent i12 s11t).target = none := by rw [hMkEv]; rfl
    have hcalls_fd : evsFd.filterMap Event.target =
        [c0Base, c1Base, c3Base, c2Base] := by
      have hfm : (evsFd.map Event.target).filterMap id = evsFd.filterMap Event.target := by
        rw [List.filterMap_map]; rfl
      rw [← hfm, hfcFd_tgt]; cases a.preset <;> rfl
    rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12]
    simp only [List.append_nil, List.map_cons, List.map_append]
    rw [hcalls_fd]
    change [e.calleeName fdBase, e.calleeName c0Base, e.calleeName c1Base, e.calleeName c3Base, e.calleeName c2Base] = _
    rw [hNameFd, hName0, hName1, hName2, hName3]
  have hstk_flt : ∀ (off : Nat) (hge : 8 ≤ off) (hle : off ≤ 144),
      ((DataAccess.addresses ⟨false, e.state.sp - BitVec.ofNat 64 off, 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] ∧
       (DataAccess.addresses ⟨true, e.state.sp - BitVec.ofNat 64 off, 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p)) = []) := fun off hge hle => by
    constructor <;>
    · rw [List.filter_eq_nil_iff]; intro p hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      simp [hstackIn off hge hle j hj]
  have hout_flt : (DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩).filter
      (fun p => !decide (Contract.stack e p) && !decide (image e p)) =
      DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ := by
    rw [List.filter_eq_self]; intro q hq
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    have hout_fit : Fits a.out 8 := hent.2.2.2.1
    have hwo : Within a.out 8 (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) := by
      rw [addr_add_toNat_eq a.out j (by unfold Fits at hout_fit; omega)]
      unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega
    have hns : ¬Contract.stack e (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) :=
      fun hs => (hadm.stackApart _ hs).2.2 hwo
    have hni : ¬image e (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) :=
      fun hi => hadm.dataApart _ hwo hi
    simp [hns, hni]
  have hfin_addr_eq : BitVec.ofNat 64 a.state + BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset a.preset) =
      BitVec.ofNat 64 (a.state + GetFinalityDelay.finalizedCheckpointEpochOffset a.preset) := by
    have hfin_off_bound : GetFinalityDelay.finalizedCheckpointEpochOffset a.preset + 8 ≤
        GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    exact addr_add_toNat_eq a.state _ (by unfold Fits at hst_fit; omega)
  have hFd_rds_flt :
      (((evsFd.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p)) =
      ((DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩ ++
        DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state +
          BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset a.preset), 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (image e p))) := by
    rw [hfcFd_rd, hs5_sp, hs5_x0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [bv_sub32_sub112, bv_fd_sub104, bv_fd_sub80, bv_fd_sub72, bv_fd_sub64, bv_sub32_sub96, bv_fd_sub88,
      bv_fd_sub32, bv_fd_sub24, bv_fd_sub16, bv_sub32_sub48, bv_fd_sub40,
      (hstk_flt 144 (by omega) (by omega)).1, (hstk_flt 136 (by omega) (by omega)).1,
      (hstk_flt 112 (by omega) (by omega)).1, (hstk_flt 104 (by omega) (by omega)).1,
      (hstk_flt 96 (by omega) (by omega)).1, (hstk_flt 128 (by omega) (by omega)).1,
      (hstk_flt 120 (by omega) (by omega)).1, (hstk_flt 64 (by omega) (by omega)).1,
      (hstk_flt 56 (by omega) (by omega)).1, (hstk_flt 48 (by omega) (by omega)).1,
      (hstk_flt 80 (by omega) (by omega)).1, (hstk_flt 72 (by omega) (by omega)).1]
    simp only [List.nil_append, List.append_nil]
  have hFd_wrs_flt :
      (((evsFd.flatMap Event.accesses).filter (fun da => da.write == true)).flatMap DataAccess.addresses).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] := by
    rw [hfcFd_wr, hs5_sp, hs5_x1]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [bv_sub32_sub48, bv_fd_sub40, bv_fd_sub32, bv_fd_sub24, bv_sub32_sub96, bv_fd_sub88, bv_fd_sub80,
      bv_sub32_sub112, bv_fd_sub104, bv_fd_sub72, bv_fd_sub64, bv_fd_sub16,
      (hstk_flt 80 (by omega) (by omega)).2, (hstk_flt 72 (by omega) (by omega)).2,
      (hstk_flt 64 (by omega) (by omega)).2, (hstk_flt 56 (by omega) (by omega)).2,
      (hstk_flt 128 (by omega) (by omega)).2, (hstk_flt 120 (by omega) (by omega)).2,
      (hstk_flt 112 (by omega) (by omega)).2, (hstk_flt 144 (by omega) (by omega)).2,
      (hstk_flt 136 (by omega) (by omega)).2, (hstk_flt 104 (by omega) (by omega)).2,
      (hstk_flt 96 (by omega) (by omega)).2, (hstk_flt 48 (by omega) (by omega)).2,
      (hstk_flt 8 (by omega) (by omega)).2]
    simp only [List.append_nil]
  have hFd_stk_low : ∀ ev ∈ evsFd, (e.state.sp - ev.low).toNat ≤ 144 := fun ev hev => by
    rcases hfcFd_low ev hev with h | h | h | h
    · rw [h, hs5_sp]; exact bv_sub_diff_sub32 e.state.sp
    · rw [h, hs5_sp, bv_sub32_sub48]; exact bv_sub_diff_sub80 e.state.sp
    · rw [h, hs5_sp, bv_sub32_sub96]; exact bv_sub_diff_sub128 e.state.sp
    · rw [h, hs5_sp, bv_sub32_sub112]; exact bv_sub_diff_sub144 e.state.sp
  have hreads_eq : dataBytes e false evs =
      ((DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩ ++
        DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state +
          BitVec.ofNat 64 (GetFinalityDelay.finalizedCheckpointEpochOffset a.preset), 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (image e p))) := by
    unfold dataBytes; rw [hevs_def]; dsimp only [evsAfter]
    simp only [List.flatMap_append, List.filter_append]
    have hrPre :
        ((([e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4].flatMap Event.accesses).filter
          fun da => da.write == false).flatMap DataAccess.addresses).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] := by
      simp only [hMkEv, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
        i0, i1, i2, i3, i4, dataAccesses, Arm64.MemWidth.bytes,
        List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
        show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, List.append_nil]
    have hrAfter :
        ((([e.mkEvent i5 fcFd, e.mkEvent i6 s5t, e.mkEvent i7 s6t, e.mkEvent i8 s7t,
            e.mkEvent i9 s8t, e.mkEvent i10 s9t, e.mkEvent i11 s10t, e.mkEvent i12 s11t].flatMap Event.accesses).filter
          fun da => da.write == false).flatMap DataAccess.addresses).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] := by
      simp only [hMkEv, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
        i5, i6, i7, i8, i9, i10, i11, i12, dataAccesses, Arm64.MemWidth.bytes,
        List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
        beq_self_eq_true, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, List.append_nil, List.filter_append]
      have hea5 : (evalAddrMode fcFd (.Offset .sp 24#64)).1 = e.state.sp - 8#64 := by
        simp [evalAddrMode, State.readReg64, hfcFd_sp, bv_sub32_add_24]
      have hea8 : (evalAddrMode s7t (.Offset .sp 16#64)).1 = e.state.sp - 16#64 := by
        simp [evalAddrMode, State.readReg64, hs7t_sp, bv_sub32_add_16]
      have hea11 : (evalAddrMode s10t (.PostIndex .sp 32#64)).1 = e.state.sp - 32#64 := by
        simp [evalAddrMode, State.readReg64, hs10t_sp]
      rw [hea5, hea8, hea11, bv_sub32_add_8,
        (hstk_flt 8 (by omega) (by omega)).1, (hstk_flt 16 (by omega) (by omega)).1,
        (hstk_flt 32 (by omega) (by omega)).1, (hstk_flt 24 (by omega) (by omega)).1]
      simp only [List.append_nil]
    rw [hrPre, hFd_rds_flt, hrAfter]; simp
  have hwrites_eq : dataBytes e true evs = DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ := by
    unfold dataBytes; rw [hevs_def]; dsimp only [evsAfter]
    simp only [List.flatMap_append, List.filter_append]
    have hwPre :
        ((([e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4].flatMap Event.accesses).filter
          fun da => da.write == true).flatMap DataAccess.addresses).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] := by
      simp only [hMkEv, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
        i0, i1, i2, i3, i4, dataAccesses, Arm64.MemWidth.bytes,
        List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
        beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil, List.filter_append]
      have hea0 : (evalAddrMode e.state (.PreIndex .sp (-32#64))).1 = e.state.sp - 32#64 := by
        simp only [evalAddrMode, State.readReg64]; bv_omega
      have hea2 : (evalAddrMode s2 (.Offset .sp 16#64)).1 = e.state.sp - 16#64 := by
        simp [evalAddrMode, State.readReg64, hs2_sp, bv_sub32_add_16]
      rw [hea0, hea2, bv_sub32_add_8,
        (hstk_flt 32 (by omega) (by omega)).2, (hstk_flt 24 (by omega) (by omega)).2,
        (hstk_flt 16 (by omega) (by omega)).2]
      simp
    have hwAfter :
        ((([e.mkEvent i5 fcFd, e.mkEvent i6 s5t, e.mkEvent i7 s6t, e.mkEvent i8 s7t,
            e.mkEvent i9 s8t, e.mkEvent i10 s9t, e.mkEvent i11 s10t, e.mkEvent i12 s11t].flatMap Event.accesses).filter
          fun da => da.write == true).flatMap DataAccess.addresses).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p)) =
        DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ := by
      simp only [hMkEv, mkEvent, Lantern.Proofs.ARM64.lantern_get_previous_epoch.mkEvent,
        i5, i6, i7, i8, i9, i10, i11, i12, dataAccesses, Arm64.MemWidth.bytes,
        List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
        beq_self_eq_true, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, List.append_nil]
      have hs8_x1 : s8t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out := by
        rw [hs8t_def]; dsimp only [i8, Arm64.Program.evalInst, execInstWithSvc, execLdr]
        have hea : (evalAddrMode s7t (.Offset .sp 16#64)).1 = e.state.sp - 16#64 := by
          simp [evalAddrMode, State.readReg64, hs7t_sp, bv_sub32_add_16]
        have hs7_mem : s7t.mem = fcFd.mem := by
          have hs5t_mem : s5t.mem = fcFd.mem := by
            rw [hs5t_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i5, execLdr]
            split
            · rfl
            · split <;> rfl
          have hs6t_mem : s6t.mem = s5t.mem := by rw [hs6t_def]; rfl
          rw [hs7t_def]; exact hs6t_mem.trans hs5t_mem
        have hspAl' : checkAddrSPAligned s7t (.Offset .sp 16#64) = true := by
          unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
          apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, hs7t_sp]; exact sp_sub32_aligned16 e.state.sp hsp16 (by omega)
        have hcr : s7t.mem.canRead (e.state.sp - 16#64) 8 = true := by
          rw [hs7_mem]
          exact canRead_of_perm_mono hfcFd_perm hfcFd_lazy _ 8
            (canRead8_of_canRead1 e.state.mem _ fun j hj => (hadm.stackPerm _ (hstackIn 16 (by omega) (by omega) j hj)).1)
        have hmem8 : s7t.mem.read64 (e.state.sp - 16#64) = BitVec.ofNat 64 a.out := by
          rw [hs7_mem]; exact hfcFd_read_out
        have hea' : evalAddrMode s7t (.Offset .sp 16#64) = (e.state.sp - 16#64, none) := by
          simp [evalAddrMode, State.readReg64, hs7t_sp, bv_sub32_add_16]
        have hcr' : (!s7t.mem.canRead (e.state.sp - 16#64) Arm64.MemWidth.X64.bytes) = false := by
          simp [Arm64.MemWidth.bytes, hcr]
        rw [hea']; dsimp only
        rw [ite_eq_right (fun h => by simp [hspAl'] at h), hcr']; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [readReg64_advancePC]
        exact (writeReg64_readReg64_same _ 1#5 (by decide) _).trans hmem8
      rw [show (evalAddrMode s8t (.Offset (.gpr 1#5) 0#64)).1 = BitVec.ofNat 64 a.out from by
        simp [evalAddrMode, hs8_x1, BitVec.add_zero]]
      exact hout_flt
    rw [hwPre, hFd_wrs_flt, hwAfter]; simp
  have hStackUse : stackUse e evs ≤ 144 := by
    apply stackUse_le_of_all
    intro ev hev
    rw [hevs_def] at hev; dsimp only [evsAfter] at hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev0 | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [show (e.mkEvent i0 e.state).low = e.state.sp from by rw [hMkEv]; rfl]; exact bv_sub_self_le144 e.state.sp
    · rw [show (e.mkEvent i1 s1).low = e.state.sp - 32#64 from by rw [hMkEv]; exact hs1_sp]; exact bv_sub_diff_sub32 e.state.sp
    · rw [show (e.mkEvent i2 s2).low = e.state.sp - 32#64 from by rw [hMkEv]; exact hs2_sp]; exact bv_sub_diff_sub32 e.state.sp
    · rw [show (e.mkEvent i3 s3).low = e.state.sp - 32#64 from by rw [hMkEv]; exact hs3_sp]; exact bv_sub_diff_sub32 e.state.sp
    · rw [show (e.mkEvent i4 s4).low = e.state.sp - 32#64 from by rw [hMkEv]; exact hs4_sp]; exact bv_sub_diff_sub32 e.state.sp
    · exact hFd_stk_low ev hev0
    · rw [show (e.mkEvent i5 fcFd).low = e.state.sp - 32#64 from by rw [hMkEv]; exact hfcFd_sp]; exact bv_sub_diff_sub32 e.state.sp
    · rw [show (e.mkEvent i6 s5t).low = e.state.sp - 32#64 from by rw [hMkEv]; exact hs5t_sp]; exact bv_sub_diff_sub32 e.state.sp
    · rw [show (e.mkEvent i7 s6t).low = e.state.sp - 32#64 from by rw [hMkEv]; exact hs6t_sp]; exact bv_sub_diff_sub32 e.state.sp
    · rw [show (e.mkEvent i8 s7t).low = e.state.sp - 32#64 from by rw [hMkEv]; exact hs7t_sp]; exact bv_sub_diff_sub32 e.state.sp
    · rw [show (e.mkEvent i9 s8t).low = e.state.sp - 32#64 from by rw [hMkEv]; exact hs8t_sp]; exact bv_sub_diff_sub32 e.state.sp
    · rw [show (e.mkEvent i10 s9t).low = e.state.sp - 32#64 from by rw [hMkEv]; exact hs9t_sp]; exact bv_sub_diff_sub32 e.state.sp
    · rw [show (e.mkEvent i11 s10t).low = e.state.sp - 32#64 from by rw [hMkEv]; exact hs10t_sp]; exact bv_sub_diff_sub32 e.state.sp
    · rw [show (e.mkEvent i12 s11t).low = e.state.sp from by rw [hMkEv]; exact hs11t_sp]; exact bv_sub_self_le144 e.state.sp
  have hRes : spec.result m a (sFinal.readReg64 (argReg 0)).toNat (fun p => sFinal.mem.read8 p) := by
    rw [show (spec.result : Lantern.Reference.Memory → Args → Nat → Lantern.Reference.Memory → Prop) = result from rfl,
      result_iff hent.2.2.2.2.2]
    refine ⟨by rw [hsF_x0]; rfl, ?_⟩
    have hread_eq := Mem.read64_toNat_eq_u64At sFinal.mem (fun p => sFinal.mem.read8 p) (fun _ => rfl) a.out
    have hlt2 : (if 4 < GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state
        then 1 else 0) < 2 ^ 64 := by
      by_cases hcond : 4 < GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state <;> simp [hcond]
    refine ⟨hlt2, ?_⟩
    change u64At (fun p => sFinal.mem.read8 p) a.out =
      if 4 < GetPreviousEpoch.ref a.preset m a.state - GetFinalityDelay.finalizedEpoch a.preset m a.state
      then 1 else 0
    rw [← hread_eq, hsF_out_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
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
        have hfin_off_bound : GetFinalityDelay.finalizedCheckpointEpochOffset a.preset + 8 ≤
            GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
        rcases hp_in with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact Or.inl (by
            change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
            rw [show BitVec.ofNat 64 a.state + 48#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (a.state + 48 + j) from by
              rw [addr_add_toNat_eq a.state 48 (by unfold Fits at hst_fit; omega),
                  addr_add_toNat_eq (a.state + 48) j (by unfold Fits at hst_fit; omega)]]
            unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hst_fit; omega)]; omega)
        · exact Or.inl (by
            change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
            rw [hfin_addr_eq, addr_add_toNat_eq (a.state + GetFinalityDelay.finalizedCheckpointEpochOffset a.preset) j
              (by unfold Fits at hst_fit; omega)]
            unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hst_fit; omega)]; omega)
      unchanged := fun q hnw _ hns => by
        change sFinal.mem.read8 q = m q
        rw [hsF_out_eq q hnw, hfcFd_out_e q hns, hadm.memory q]
      rollback := fun hne => absurd (by change (sFinal.readReg64 (argReg 0)).toNat = Status.OK; rw [hsF_x0]; rfl) hne
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        change c ∈ calls e evs at hc; rw [hcalls] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> (dsimp only [spec]; decide)
      stack := by change stackUse e evs ≤ 144; exact hStackUse
      steps := by change evs.length ≤ stepBound m a; rw [hlen]; simp [stepBound]
      effects := rfl }
  refine ⟨sFinal, evs, hwAll, hG, ⟨hsF_pc, hsF_sp, (fun k hk1 hk2 => hsF_cs k ⟨by omega, hk2⟩), hsF_x18⟩, hreads_eq, hwrites_eq, hcalls, hlen⟩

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
private def wFdBase : BitVec 64 := 0x2000#64
private def wC0Base : BitVec 64 := 0x3000#64
private def wC1Base : BitVec 64 := 0x4000#64
private def wC2Base : BitVec 64 := 0x5000#64
private def wC3Base : BitVec 64 := 0x6000#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := { preset := .minimal, state := 0x100000, out := 0x200000 }

private def wProg : Arm64.Program :=
  Arm64.Program.ofWords wBase (linkedWords wBase wFdBase)
private def wFdProg : Arm64.Program :=
  Arm64.Program.ofWords wFdBase (fdLinkedWords .minimal wFdBase wC0Base)
private def wC0Prog : Arm64.Program :=
  Arm64.Program.ofWords wC0Base (c0LinkedWords wC0Base wC1Base wC2Base)
private def wC1Prog : Arm64.Program :=
  Arm64.Program.ofWords wC1Base (c1LinkedArr wC1Base wC3Base).toList
private def wC2Prog : Arm64.Program :=
  Arm64.Program.ofWords wC2Base c2Words.toList
private def wC3Prog : Arm64.Program :=
  Arm64.Program.ofWords wC3Base (c3Words .minimal).toList

private def wCalleeName (addr : BitVec 64) : String :=
  if addr == wFdBase then "lantern_get_finality_delay"
  else if addr == wC0Base then "lantern_get_previous_epoch"
  else if addr == wC1Base then "lantern_get_current_epoch"
  else if addr == wC2Base then "lantern_saturating_sub"
  else if addr == wC3Base then "lantern_compute_epoch_at_slot"
  else ""

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) p then some (some Perm.rw, 0#8)
      else if Within wArgs.out 8 p then some (some Perm.rw, 0#8)
      else if Within (wSp.toNat - 144) 144 p then some (some Perm.rw, 0#8)
      else if Within wFdBase.toNat 52 p then (mkCodeMem wFdBase wFdProg).cells p
      else if Within wC0Base.toNat 52 p then (mkCodeMem wC0Base wC0Prog).cells p
      else if Within wC1Base.toNat 24 p then (mkCodeMem wC1Base wC1Prog).cells p
      else if Within wC2Base.toNat 28 p then (mkCodeMem wC2Base wC2Prog).cells p
      else if Within wC3Base.toNat 20 p then (mkCodeMem wC3Base wC3Prog).cells p
      else (mkCodeMem wBase wProg).cells p }

private def wState : Arm64.State :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (BitVec.ofNat 64 wArgs.state)
  let s2 := s1.writeReg64 (argReg 1) (BitVec.ofNat 64 wArgs.out)
  let s3 := s2.writeReg64 (argReg 30) 0x7000#64
  let s4 := s3.writeReg64 .sp wSp
  { s4 with pc := wBase, mem := wMem, status := .Running }

private def wEnv : Contract.Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 52
    calleeName := wCalleeName
    mkEvent := mkEvent
    stackBytes := 144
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
  change (Arm64.Program.ofWords wBase (linkedArr wBase wFdBase).toList).CodeLoaded wMem
  refine wLoaded_helper wBase (linkedArr wBase wFdBase) 52 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wBase + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i; bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wBase + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wBase + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 144) 144 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wFdBase.toNat 52 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wFdBase.toNat = 0x2000 from rfl]; omega
  have hc5 : ¬Within wC0Base.toNat 52 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC0Base.toNat = 0x3000 from rfl]; omega
  have hc6 : ¬Within wC1Base.toNat 24 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x4000 from rfl]; omega
  have hc7 : ¬Within wC2Base.toNat 28 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC2Base.toNat = 0x5000 from rfl]; omega
  have hc8 : ¬Within wC3Base.toNat 20 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC3Base.toNat = 0x6000 from rfl]; omega
  change wMem.cells (wBase + BitVec.ofNat 64 i) = (mkCodeMem wBase wProg).cells (wBase + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]

private theorem wFdProg_loaded : wFdProg.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wFdBase (fdLinkedArr .minimal wFdBase wC0Base).toList).CodeLoaded wMem
  refine wLoaded_helper wFdBase (fdLinkedArr .minimal wFdBase wC0Base) 52 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wFdBase + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
    change (0x2000#64 + BitVec.ofNat 64 i).toNat = 0x2000 + i; bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wFdBase + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wFdBase + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 144) 144 (wFdBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : Within wFdBase.toNat 52 (wFdBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wFdBase.toNat = 0x2000 from rfl]; omega
  change wMem.cells (wFdBase + BitVec.ofNat 64 i) = (mkCodeMem wFdBase wFdProg).cells (wFdBase + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4]

private theorem wC0Prog_loaded : wC0Prog.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wC0Base (Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr wC0Base wC1Base wC2Base).toList).CodeLoaded wMem
  refine wLoaded_helper wC0Base (Lantern.Proofs.ARM64.lantern_get_previous_epoch.linkedArr wC0Base wC1Base wC2Base) 52 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wC0Base + BitVec.ofNat 64 i).toNat = 0x3000 + i := by
    change (0x3000#64 + BitVec.ofNat 64 i).toNat = 0x3000 + i; bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wC0Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC0Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 144) 144 (wC0Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wFdBase.toNat 52 (wC0Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wFdBase.toNat = 0x2000 from rfl]; omega
  have hc5 : Within wC0Base.toNat 52 (wC0Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC0Base.toNat = 0x3000 from rfl]; omega
  change wMem.cells (wC0Base + BitVec.ofNat 64 i) = (mkCodeMem wC0Base wC0Prog).cells (wC0Base + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4, hc5]

private theorem wC1Prog_loaded : wC1Prog.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wC1Base (c1LinkedArr wC1Base wC3Base).toList).CodeLoaded wMem
  refine wLoaded_helper wC1Base (c1LinkedArr wC1Base wC3Base) 24 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wC1Base + BitVec.ofNat 64 i).toNat = 0x4000 + i := by
    change (0x4000#64 + BitVec.ofNat 64 i).toNat = 0x4000 + i; bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 144) 144 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wFdBase.toNat 52 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wFdBase.toNat = 0x2000 from rfl]; omega
  have hc5 : ¬Within wC0Base.toNat 52 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC0Base.toNat = 0x3000 from rfl]; omega
  have hc6 : Within wC1Base.toNat 24 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x4000 from rfl]; omega
  change wMem.cells (wC1Base + BitVec.ofNat 64 i) = (mkCodeMem wC1Base wC1Prog).cells (wC1Base + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4, hc5, hc6]

private theorem wC2Prog_loaded : wC2Prog.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wC2Base c2Words.toList).CodeLoaded wMem
  refine wLoaded_helper wC2Base c2Words 28 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wC2Base + BitVec.ofNat 64 i).toNat = 0x5000 + i := by
    change (0x5000#64 + BitVec.ofNat 64 i).toNat = 0x5000 + i; bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 144) 144 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wFdBase.toNat 52 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wFdBase.toNat = 0x2000 from rfl]; omega
  have hc5 : ¬Within wC0Base.toNat 52 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC0Base.toNat = 0x3000 from rfl]; omega
  have hc6 : ¬Within wC1Base.toNat 24 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x4000 from rfl]; omega
  have hc7 : Within wC2Base.toNat 28 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC2Base.toNat = 0x5000 from rfl]; omega
  change wMem.cells (wC2Base + BitVec.ofNat 64 i) = (mkCodeMem wC2Base wC2Prog).cells (wC2Base + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4, hc5, hc6, hc7]

private theorem wC3Prog_loaded : wC3Prog.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wC3Base (c3Words .minimal).toList).CodeLoaded wMem
  refine wLoaded_helper wC3Base (c3Words .minimal) 20 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wC3Base + BitVec.ofNat 64 i).toNat = 0x6000 + i := by
    change (0x6000#64 + BitVec.ofNat 64 i).toNat = 0x6000 + i; bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 144) 144 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wFdBase.toNat 52 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wFdBase.toNat = 0x2000 from rfl]; omega
  have hc5 : ¬Within wC0Base.toNat 52 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC0Base.toNat = 0x3000 from rfl]; omega
  have hc6 : ¬Within wC1Base.toNat 24 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x4000 from rfl]; omega
  have hc7 : ¬Within wC2Base.toNat 28 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC2Base.toNat = 0x5000 from rfl]; omega
  have hc8 : Within wC3Base.toNat 20 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC3Base.toNat = 0x6000 from rfl]; omega
  change wMem.cells (wC3Base + BitVec.ofNat 64 i) = (mkCodeMem wC3Base wC3Prog).cells (wC3Base + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wFdBase, wC0Base, wC1Base, wC2Base, wC3Base, rfl,
    (by unfold CallReach callImm; decide), (by unfold CallReach callImm; decide),
    (by unfold CallReach callImm; decide), (by unfold CallReach callImm; decide),
    (by unfold c1CallReach CallReach callImm; decide),
    (by decide), (by decide), (by decide), (by decide), (by decide),
    wFdProg_loaded, wC0Prog_loaded, wC1Prog_loaded, wC2Prog_loaded, wC3Prog_loaded,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro addr h1 h2
    unfold Within at h1; unfold Contract.stack at h2
    change 0x2000 ≤ addr.toNat ∧ addr.toNat < 0x2000 + 52 at h1
    change 0x400000 - 144 ≤ addr.toNat ∧ addr.toNat < 0x400000 at h2; omega
  · intro addr h1 h2
    unfold Within at h1; unfold Contract.stack at h2
    change 0x3000 ≤ addr.toNat ∧ addr.toNat < 0x3000 + 52 at h1
    change 0x400000 - 144 ≤ addr.toNat ∧ addr.toNat < 0x400000 at h2; omega
  · intro addr h1 h2
    unfold Within at h1; unfold Contract.stack at h2
    change 0x4000 ≤ addr.toNat ∧ addr.toNat < 0x4000 + 24 at h1
    change 0x400000 - 144 ≤ addr.toNat ∧ addr.toNat < 0x400000 at h2; omega
  · intro addr h1 h2
    unfold Within at h1; unfold Contract.stack at h2
    change 0x5000 ≤ addr.toNat ∧ addr.toNat < 0x5000 + 28 at h1
    change 0x400000 - 144 ≤ addr.toNat ∧ addr.toNat < 0x400000 at h2; omega
  · intro addr h1 h2
    unfold Within at h1; unfold Contract.stack at h2
    change 0x6000 ≤ addr.toNat ∧ addr.toNat < 0x6000 + 20 at h1
    change 0x400000 - 144 ≤ addr.toNat ∧ addr.toNat < 0x400000 at h2; omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let m : Lantern.Reference.Memory := fun p => wMem.read8 p
  have hfin_zero : GetFinalityDelay.finalizedEpoch .minimal m wArgs.state = 0 := by
    have hread : ∀ j < 8, m (addr (wArgs.state + GetFinalityDelay.finalizedCheckpointEpochOffset .minimal + j)) = 0#8 :=
      fun j hj => by
        have hw : Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal)
            (addr (wArgs.state + GetFinalityDelay.finalizedCheckpointEpochOffset .minimal + j)) := by
          unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes GetFinalityDelay.finalizedCheckpointEpochOffset addr
          dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        change wMem.read8 _ = 0#8; simp [Arm64.Memory.read8, wMem, hw]
    unfold GetFinalityDelay.finalizedEpoch u64At GetFinalityDelay.finalizedCheckpointEpochOffset readLE byteAt
    change (readLE m (0x100000 + 0x1bc0) 8) = 0
    have h0 := hread 0 (by omega); have h1 := hread 1 (by omega); have h2 := hread 2 (by omega)
    have h3 := hread 3 (by omega); have h4 := hread 4 (by omega); have h5 := hread 5 (by omega)
    have h6 := hread 6 (by omega); have h7 := hread 7 (by omega)
    unfold GetFinalityDelay.finalizedCheckpointEpochOffset wArgs at h0 h1 h2 h3 h4 h5 h6 h7
    dsimp only at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [readLE, byteAt]
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  refine ⟨wEnv, m, wArgs, ?_, ⟨⟨⟨.minimal, wCalleePreset⟩, ?_⟩, wCalleePreset⟩⟩
  · refine ⟨by decide, by unfold Fits wArgs GetCurrentEpoch.beaconStateMinBytes; decide, by decide,
      by unfold Fits wArgs; decide, ?_, ?_⟩
    · exact Or.inr (by unfold wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; omega)
    · change GetFinalityDelay.finalizedEpoch .minimal m wArgs.state ≤ _
      rw [hfin_zero]; exact Nat.zero_le _
  · refine
      { loaded := wProg_loaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          simp only [argsList, Lantern.Reference.IsInInactivityLeak.argsList, List.length_cons, List.length_nil] at hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide +revert
        argFit := fun x hx => by
          simp only [argsList, Lantern.Reference.IsInInactivityLeak.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hst => by
          unfold Contract.stack at hst; change 0x400000 - 144 ≤ p.toNat ∧ p.toNat < 0x400000 at hst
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
          unfold Contract.stack at hst; change 0x400000 - 144 ≤ p.toNat ∧ p.toNat < 0x400000 at hst
          have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) p := by
            unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; omega
          have hc2 : ¬Within wArgs.out 8 p := by unfold Within wArgs; dsimp only; omega
          have hst' : Within (wSp.toNat - 144) 144 p := by
            unfold Within; change 0x400000 - 144 ≤ p.toNat ∧ p.toNat < 0x400000; exact hst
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

end Lantern.Proofs.ARM64.lantern_is_in_inactivity_leak

namespace Lantern.ARM64.lantern_is_in_inactivity_leak

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsInInactivityLeak.Args :=
  Lantern.Proofs.ARM64.lantern_is_in_inactivity_leak.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsInInactivityLeak.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_is_in_inactivity_leak.stepBound

theorem equal : Lantern.Reference.IsInInactivityLeak.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_in_inactivity_leak.equal

theorem publicTrace : Lantern.Reference.IsInInactivityLeak.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_in_inactivity_leak.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsInInactivityLeak.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_in_inactivity_leak.nonVacuity

end Lantern.ARM64.lantern_is_in_inactivity_leak
