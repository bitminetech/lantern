import LanternReference.IsWithinSlotRange
import LanternReference.IsCurrentOrPreviousEpoch
import LanternModels.ARM64.lantern_is_within_slot_rangeImage
import LanternModels.ARM64.lantern_is_current_or_previous_epochImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_is_within_slot_range.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_is_current_or_previous_epoch` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`),
composing `Lantern.ARM64.lantern_is_within_slot_range.equal` across the two `bl` call sites
at `+0x3c` (word 15) and `+0x64` (word 25).
-/
namespace Lantern.Proofs.ARM64.lantern_is_current_or_previous_epoch

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_current_or_previous_epoch
open Lantern.Reference
open Lantern.Reference.IsCurrentOrPreviousEpoch
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 262144
set_option maxHeartbeats 800000

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 98

private theorem advancePC_readReg64 (s : Arm64.State) (r : Arm64.Reg) : s.advancePC.readReg64 r = s.readReg64 r := rfl

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

private theorem mkEvent_target_none_of_not_isCall (i : Arm64.Instr) (s : Arm64.State)
    (hnc : isCall i = false) : (mkEvent i s).target = none := by
  cases i <;> simp_all [isCall, mkEvent]

def callImm (site target : BitVec 64) : BitVec 26 :=
  ((target - site).sshiftRight 2).extractLsb' 0 26

def blWord (imm : BitVec 26) : BitVec 32 :=
  (0x25#6 : BitVec 6) ++ imm

def CallReach (site target : BitVec 64) : Prop :=
  ((callImm site target).signExtend 64) <<< 2 = target - site

def presetArr (p : Preset) : Array (BitVec 32) :=
  if p = .mainnet then words0 else words1

private theorem presetArr_size (p : Preset) : (presetArr p).size = 35 := by
  cases p <;> decide

def linkedArr (p : Preset) (base c1Base : BitVec 64) : Array (BitVec 32) :=
  let w := presetArr p
  (w.set! 15 (blWord (callImm (base + 60#64) c1Base))).set!
    25 (blWord (callImm (base + 100#64) c1Base))

def linkedWords (p : Preset) (base c1Base : BitVec 64) : List (BitVec 32) :=
  (linkedArr p base c1Base).toList

private theorem linkedArr_size (p : Preset) (base c1Base : BitVec 64) :
    (linkedArr p base c1Base).size = 35 := by
  cases p <;> simp [linkedArr, presetArr] <;> decide

private theorem linkedWords_length (p : Preset) (base c1Base : BitVec 64) :
    (linkedWords p base c1Base).length = 35 := by
  simp [linkedWords, linkedArr_size]

abbrev c1Words : Array (BitVec 32) :=
  _root_.Lantern.Models.ARM64.lantern_is_within_slot_range.words0

private theorem c1Words_size : c1Words.size = 34 := by decide

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ c1Base : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base c1Base) ∧
    CallReach (e.base + 60#64) c1Base ∧
    CallReach (e.base + 100#64) c1Base ∧
    e.calleeName c1Base = "lantern_is_within_slot_range" ∧
    (Arm64.Program.ofWords c1Base c1Words.toList).CodeLoaded e.state.mem ∧
    (∀ addr, Within c1Base.toNat 136 addr → ¬Contract.stack e addr)

def fixEnv (e : Contract.Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ### `bl` Decoding & `DWalk` Composition Helpers -/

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
    Arm64.decode (blWord imm) = some (.bl ((imm.signExtend 64) <<< 2)) := by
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
  unfold Arm64.decode
  simp only [htop, h00, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, Bool.false_eq_true, ↓reduceIte, hget31, hextr]

private theorem fetchMem_ofWords_eq (base1 base2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords base1 w1).fetchMem m pc =
      (Arm64.Program.ofWords base2 w2).fetchMem m pc := by
  unfold Arm64.Program.fetchMem Arm64.Program.ofWords
  simp [Arm64.Program.externAt?, Arm64.Program.hookAtOff?]

private inductive NoCallWalk (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event) :
    Arm64.State → Arm64.State → List Event → Prop
  | last {s s' : Arm64.State} {i : Arm64.Instr} :
      s.status = .Running → prog.fetchMem s.mem s.pc = some i →
      isReturn i = true → isCall i = false →
      s' = prog.evalInst i s → s'.status = .Running →
      NoCallWalk prog mkEv s s' [mkEv i s]
  | step {s s1 s' : Arm64.State} {i : Arm64.Instr} {evs : List Event} :
      s.status = .Running → prog.fetchMem s.mem s.pc = some i →
      isReturn i = false → isCall i = false →
      s1 = prog.evalInst i s → NoCallWalk prog mkEv s1 s' evs →
      NoCallWalk prog mkEv s s' (mkEv i s :: evs)

private theorem ncwalk_to_dwalk {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s f : Arm64.State} {evs : List Event} :
    NoCallWalk prog mkEv s f evs → DWalk prog mkEv 0 s f evs
  | .last hrun hfetch hret _ hs' hrun' => by subst hs'; exact .last hrun hfetch hret hrun'
  | .step hrun hfetch hnr hnc hs1 hrest => by
    refine .step hrun hfetch (fun h => absurd h.1 (by simp [hnr])) ?_
    rw [depthAfter_flat 0 hnr hnc, ← hs1]
    exact ncwalk_to_dwalk hrest

private theorem ncwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hnr : isReturn i = false) (hnc : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : NoCallWalk prog mkEv s1 f evs) :
    NoCallWalk prog mkEv s f (mkEv i s :: evs) :=
  .step hrun hfetch hnr hnc hs1 hrest

private theorem ncwalk_compose_call_rel {base1 base2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mk1 mk2 : Arm64.Instr → Arm64.State → Event}
    (hmk_acc : ∀ i s, (mk2 i s).accesses = (mk1 i s).accesses)
    (hmk_low : ∀ i s, (mk2 i s).low = (mk1 i s).low)
    (hmk_tgt : ∀ i s, isCall i = false → (mk1 i s).target = none → (mk2 i s).target = none)
    {f_final : Arm64.State} {evs_after : List Event} :
    ∀ {s t : Arm64.State} {evs : List Event} {k : Nat},
      1 ≤ k →
      NoCallWalk (Arm64.Program.ofWords base1 w1) mk1 s t evs →
      (∀ ev ∈ evs, ev.target = none) →
      DWalk (Arm64.Program.ofWords base2 w2) mk2 (k - 1) t f_final evs_after →
      ∃ evs',
        DWalk (Arm64.Program.ofWords base2 w2) mk2 k s f_final (evs' ++ evs_after) ∧
        evs'.length = evs.length ∧
        evs'.flatMap Event.accesses = evs.flatMap Event.accesses ∧
        (∀ ev ∈ evs', ev.target = none) ∧
        evs'.map Event.low = evs.map Event.low
  | s, _, _, k, hk, .last (i := inst) hrun hfetch hisret hnc hs' _, htgt, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    refine ⟨[mk2 inst s], ?_, rfl, ?_, ?_, ?_⟩
    · dsimp only [List.singleton_append]
      refine .step hrun hfetch2 (fun h => by omega) ?_
      rw [depthAfter_ret k hisret, heval, ← hs']
      simpa using hafter
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk_acc]
    · intro ev hev; simp only [List.mem_singleton] at hev; subst hev
      exact hmk_tgt _ _ hnc (htgt _ (List.mem_singleton_self _))
    · simp only [List.map_cons, List.map_nil, hmk_low]
  | s, t, _, k, hk, .step (i := inst) hrun hfetch hnr hnc hs1 hrest, htgt, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    have htgt_rest : ∀ ev : Event, ev ∈ _ → ev.target = none := fun ev hev => htgt ev (List.mem_cons_of_mem _ hev)
    obtain ⟨evs', hw', hlen', hacc', htgt', hlow'⟩ :=
      ncwalk_compose_call_rel hmk_acc hmk_low hmk_tgt hk hrest htgt_rest hafter
    refine ⟨mk2 inst s :: evs', ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [List.cons_append]
      refine .step hrun hfetch2 (fun h => by omega) ?_
      have hda : depthAfter inst k = k := depthAfter_flat k hnr hnc
      rw [hda, heval, ← hs1]
      exact hw'
    · simp only [List.length_cons, hlen']
    · simp only [List.flatMap_cons, hmk_acc, hacc']
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | hev'
      · exact hmk_tgt _ _ hnc (htgt _ List.mem_cons_self)
      · exact htgt' ev hev'
    · simp only [List.map_cons, hmk_low, hlow']

private inductive DSeg (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event) :
    Arm64.State → Arm64.State → List Event → Prop
  | nil (s : Arm64.State) : DSeg prog mkEv s s []
  | step {s s' t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
      (running : s.status = .Running)
      (fetched : prog.fetchMem s.mem s.pc = some i)
      (hnr : isReturn i = false) (hnc : isCall i = false)
      (hs' : s' = prog.evalInst i s)
      (rest : DSeg prog mkEv s' t evs) :
      DSeg prog mkEv s t (mkEv i s :: evs)

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d : Nat} {s s1 f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hnr : isReturn i = false) (hnc : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkEv d s1 f evs) :
    DWalk prog mkEv d s f (mkEv i s :: evs) :=
  .step hrun hfetch (fun h => absurd h.1 (by simp [hnr]))
    (by rw [depthAfter_flat d hnr hnc, ← hs1]; exact hrest)

private theorem dseg_append {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s1 s2 s3 : Arm64.State} {evs1 evs2 : List Event}
    (h1 : DSeg prog mkEv s1 s2 evs1) (h2 : DSeg prog mkEv s2 s3 evs2) :
    DSeg prog mkEv s1 s3 (evs1 ++ evs2) :=
  match h1 with
  | .nil _ => h2
  | .step hr hf hnr hnc hs rest => .step hr hf hnr hnc hs (dseg_append rest h2)

private theorem dwalk_dseg_append {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d : Nat} {s1 s2 f : Arm64.State} {evs1 evs2 : List Event}
    (h1 : DSeg prog mkEv s1 s2 evs1) (h2 : DWalk prog mkEv d s2 f evs2) :
    DWalk prog mkEv d s1 f (evs1 ++ evs2) :=
  match h1 with
  | .nil _ => h2
  | .step hr hf hnr hnc hs rest => dwalk_flat_step_eq hr hf hnr hnc hs (dwalk_dseg_append rest h2)

private theorem dseg_to_ncwalk {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s1 s2 f : Arm64.State} {evs1 evs2 : List Event}
    (h1 : DSeg prog mkEv s1 s2 evs1) (h2 : NoCallWalk prog mkEv s2 f evs2) :
    NoCallWalk prog mkEv s1 f (evs1 ++ evs2) :=
  match h1 with
  | .nil _ => h2
  | .step hr hf hnr hnc hs rest => ncwalk_flat_step_eq hr hf hnr hnc hs (dseg_to_ncwalk rest h2)

private theorem dseg_to_dwalk_call {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s1 s2 s3 f : Arm64.State} {i : Arm64.Instr} {evs1 evs2 : List Event}
    (h1 : DSeg prog mkEv s1 s2 evs1)
    (hr : s2.status = .Running)
    (hf : prog.fetchMem s2.mem s2.pc = some i)
    (hc : isCall i = true)
    (hnr : isReturn i = false)
    (hs3 : s3 = prog.evalInst i s2)
    (hrest : DWalk prog mkEv 1 s3 f evs2) :
    DWalk prog mkEv 0 s1 f (evs1 ++ (mkEv i s2 :: evs2)) := by
  apply dwalk_dseg_append h1
  refine .step hr hf (fun h => absurd h.1 (by simp [hnr])) ?_
  rw [depthAfter_call 0 hc, ← hs3]
  exact hrest

/-! ### BitVec, Memory & Stack Helpers -/

private theorem bv_sub_toNat (sp : BitVec 64) (k : Nat) (hk : k ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
  have hk64 : k < 2 ^ 64 := by have := sp.isLt; omega
  have hle : BitVec.ofNat 64 k ≤ sp := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact hk
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]

private theorem bv_sub_off_add_lt (sp : BitVec 64) (k j : Nat)
    (hk : 8 ≤ k ∧ k ≤ 96) (hj : j < 8) (hsp : 96 ≤ sp.toNat) :
    sp.toNat - 96 ≤ (sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j).toNat ∧
    (sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j).toNat < sp.toNat := by
  have hsp' : sp.toNat < 2 ^ 64 := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := bv_sub_toNat sp k (by omega)
  have h2 : (sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j).toNat = sp.toNat - k + j := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv_sub_add_eq (sp : BitVec 64) (k m : Nat) (hk : k ≤ sp.toNat) (hm : m ≤ k) :
    sp - BitVec.ofNat 64 k + BitVec.ofNat 64 m = sp - BitVec.ofNat 64 (k - m) := by
  apply BitVec.eq_of_toNat_eq
  have hsp : sp.toNat < 2 ^ 64 := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := bv_sub_toNat sp k hk
  have h2 : (sp - BitVec.ofNat 64 (k - m)).toNat = sp.toNat - (k - m) := bv_sub_toNat sp (k - m) (by omega)
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), h2]
  omega

private theorem bv_sub_ne_sub (sp : BitVec 64) (k1 k2 j1 j2 : Nat)
    (hk1 : 8 ≤ k1 ∧ k1 ≤ 96) (hk2 : 8 ≤ k2 ∧ k2 ≤ 96)
    (hj1 : j1 < 8) (hj2 : j2 < 8) (hne : k1 + 8 ≤ k2 ∨ k2 + 8 ≤ k1) (hsp : 96 ≤ sp.toNat) :
    sp - BitVec.ofNat 64 k1 + BitVec.ofNat 64 j1 ≠ sp - BitVec.ofNat 64 k2 + BitVec.ofNat 64 j2 := by
  intro h
  have ht := congrArg BitVec.toNat h
  have hs1 := (bv_sub_off_add_lt sp k1 j1 hk1 hj1 hsp)
  have hs2 := (bv_sub_off_add_lt sp k2 j2 hk2 hj2 hsp)
  have h1 : (sp - BitVec.ofNat 64 k1 + BitVec.ofNat 64 j1).toNat = sp.toNat - k1 + j1 := by
    have hsp' := sp.isLt
    rw [BitVec.toNat_add, bv_sub_toNat sp k1 (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (sp - BitVec.ofNat 64 k2 + BitVec.ofNat 64 j2).toNat = sp.toNat - k2 + j2 := by
    have hsp' := sp.isLt
    rw [BitVec.toNat_add, bv_sub_toNat sp k2 (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at ht; omega

private theorem read8_write64_ne_of_forall (m : Arm64.Memory) (a v : BitVec 64) (p : BitVec 64)
    (h : ∀ j < 8, p ≠ a + BitVec.ofNat 64 j) :
    (m.write64 a v).read8 p = m.read8 p := by
  simp only [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (h 7 (by omega)), read8_write8_ne _ _ (h 6 (by omega)),
    read8_write8_ne _ _ (h 5 (by omega)), read8_write8_ne _ _ (h 4 (by omega)),
    read8_write8_ne _ _ (h 3 (by omega)), read8_write8_ne _ _ (h 2 (by omega)),
    read8_write8_ne _ _ (h 1 (by omega)), read8_write8_ne _ _ (h 0 (by omega))]

private theorem read64_write64 (m : Arm64.Memory) (a v : BitVec 64) (ha : Fits a.toNat 8) :
    (m.write64 a v).read64 a = v := by
  have ha_eq : a = addr a.toNat := by unfold addr; simp [BitVec.ofNat_toNat]
  rw [ha_eq]
  have hb : ∀ j < 8, (m.write64 (addr a.toNat) v).read8 (addr a.toNat + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := fun j hj => by
    have hadd : addr a.toNat + BitVec.ofNat 64 j = addr (a.toNat + j) :=
      addr_add_nat a.toNat j (by unfold Fits at ha; omega)
    rw [hadd]; exact read8_write64_byte m a.toNat ha v j hj
  have h0 : (m.write64 (addr a.toNat) v).read8 (addr a.toNat + 0#64) = v.extractLsb' 0 8 := hb 0 (by omega)
  have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega)
  have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  unfold Arm64.Memory.read64; dsimp only
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have hsp : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases hsp with h | h | h | h | h | h | h | h
  · simp [h]
  · simp [show ¬(k < 8) by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show k - 8 - 8 < 8 by omega, show 16 + (k - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 < 8 by omega, show 24 + (k - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 < 8 by omega, show 32 + (k - 8 - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (k - 8 - 8 - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 48 + (k - 8 - 8 - 8 - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 56 + (k - 8 - 8 - 8 - 8 - 8 - 8 - 8) = k by omega]

private theorem read64_eq_of_read8_eq (m1 m2 : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j < 8, m1.read8 (a + BitVec.ofNat 64 j) = m2.read8 (a + BitVec.ofNat 64 j)) :
    m1.read64 a = m2.read64 a := by
  unfold Arm64.Memory.read64; dsimp only
  have h0 : m1.read8 (a + 0#64) = m2.read8 (a + 0#64) := h 0 (by omega)
  rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hperm : ∀ q, m1.perm q = m2.perm q)
    (hlazy : ∀ q, m2.isLazyFree q = false → m1.isLazyFree q = false)
    (base : BitVec 64) (n : Nat) (h : m2.canRead base n = true) :
    m1.canRead base n = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h ⊢
  refine ⟨?_, ?_⟩
  · have step : ∀ k b, m2.allPerm (fun p => match p with | some p => p.r | none => false) b k = true →
        m1.allPerm (fun p => match p with | some p => p.r | none => false) b k = true := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro b hb
        simp only [Arm64.Memory.allPerm, Bool.and_eq_true] at hb ⊢
        exact ⟨by rw [hperm]; exact hb.1, ih _ hb.2⟩
    exact step n base h.1
  · have step : ∀ k b, m2.allNoLazyFree b k = true → m1.allNoLazyFree b k = true := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro b hb
        simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true] at hb ⊢
        exact ⟨by simp [hlazy b (by simpa using hb.1)], ih _ hb.2⟩
    exact step n base h.2

private theorem codeLoaded_of_mem_outside {base : BitVec 64} {words : List (BitVec 32)}
    {m1 m2 : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base words).CodeLoaded m1)
    (hperm : ∀ q, m2.perm q = m1.perm q)
    (hlazy : ∀ q, m1.isLazyFree q = false → m2.isLazyFree q = false)
    (hread : ∀ i < words.length * 4, m2.read8 (base + BitVec.ofNat 64 i) = m1.read8 (base + BitVec.ofNat 64 i)) :
    (Arm64.Program.ofWords base words).CodeLoaded m2 := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  refine ⟨hload.1, hload.2.1, fun i hi => ?_⟩
  obtain ⟨hr, hp, hl⟩ := hload.2.2 i hi
  have hlen : (Arm64.Program.ofWords base words).code.length = 4 * words.length :=
    ofWords_code_length base words
  have hi4 : i < words.length * 4 := by rw [hlen] at hi; omega
  refine ⟨?_, ?_, ?_⟩
  · change m2.read8 (base + BitVec.ofNat 64 i) = _; rw [hread i hi4]; exact hr
  · change m2.perm (base + BitVec.ofNat 64 i) = some Perm.rx; rw [hperm]; exact hp
  · change m2.isLazyFree (base + BitVec.ofNat 64 i) = false; exact hlazy _ hl

private theorem canRead_store_field {m : Lantern.Reference.Memory} {a : IsWithinSlotRange.Args}
    {e : Contract.Env}
    (hadm : Admissible (IsWithinSlotRange.argsList a)
      (IsWithinSlotRange.spec.stackBound .arm64 m a)
      (IsWithinSlotRange.spec.readable m a) (IsWithinSlotRange.spec.writable m a) e m)
    (hfit : Fits a.store STORE_FIXED)
    {off : Nat} (hoff : off + 8 ≤ STORE_FIXED) :
    e.state.mem.canRead (addr (a.store + off)) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply hadm.readPerm
  change Within a.store STORE_FIXED (addr (a.store + off) + BitVec.ofNat 64 j)
  rw [addr_add_nat _ _ (by unfold Fits at hfit; omega)]
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem read64_eq_ofNat_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (k : Nat) :
    mem.read64 (addr k) = BitVec.ofNat 64 (u64At m k) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm k, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (IsWithinSlotRange.u64At_lt m k)]

/-! ### Instruction Step Lemmas -/

private theorem step_stp_sp_pre {svc : Arm64.State → Arm64.State} (rt1 rt2 : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcw1 : s.mem.canWrite (s.sp + imm) 8 = true)
    (hcw2 : s.mem.canWrite (s.sp + imm + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.stp .W64 (.gpr rt1) (.gpr rt2) (.PreIndex .sp imm)) s =
      (((s.setMem ((s.mem.write64 (s.sp + imm) (s.readReg64 (.gpr rt1))).write64
        (s.sp + imm + 8#64) (s.readReg64 (.gpr rt2)))).writeReg64 .sp (s.sp + imm)).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PreIndex .sp imm) = true := hsp
  have hev : Arm64.evalAddrMode s (.PreIndex .sp imm) = (s.sp + imm, some (.sp, s.sp + imm)) := rfl
  have hcw : (s.mem.canWrite (s.sp + imm) 8 && s.mem.canWrite (s.sp + imm + 8#64) 8) = true := by
    rw [hcw1, hcw2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem step_stp_sp_off {svc : Arm64.State → Arm64.State} (rt1 rt2 : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcw1 : s.mem.canWrite (s.sp + off) 8 = true)
    (hcw2 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt1))).write64
        (s.sp + off + 8#64) (s.readReg64 (.gpr rt2)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  have hcw : (s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8#64) 8) = true := by
    rw [hcw1, hcw2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem step_ldp_sp_off {svc : Arm64.State → Arm64.State} (rt1 rt2 : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcr1 : s.mem.canRead (s.sp + off) 8 = true)
    (hcr2 : s.mem.canRead (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s =
      (((s.writeReg64 (.gpr rt1) (s.mem.read64 (s.sp + off))).writeReg64
        (.gpr rt2) (s.mem.read64 (s.sp + off + 8#64))).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  have hcr : (s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8#64) 8) = true := by
    rw [hcr1, hcr2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, Bool.false_eq_true]
  rfl

private theorem step_ldp_sp_post {svc : Arm64.State → Arm64.State} (rt1 rt2 : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcr1 : s.mem.canRead s.sp 8 = true)
    (hcr2 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.PostIndex .sp imm)) s =
      ((((s.writeReg64 .sp (s.sp + imm)).writeReg64 (.gpr rt1) (s.mem.read64 s.sp)).writeReg64
        (.gpr rt2) (s.mem.read64 (s.sp + 8#64))).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PostIndex .sp imm) = true := hsp
  have hev : Arm64.evalAddrMode s (.PostIndex .sp imm) = (s.sp, some (.sp, s.sp + imm)) := rfl
  have hcr : (s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8#64) 8) = true := by
    rw [hcr1, hcr2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, Bool.false_eq_true]
  rfl

private theorem step_add_imm_zero {svc : Arm64.State → Arm64.State} (rd rn : Arm64.Reg) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.addSubImm .W64 .ADD rd rn 0#12 false) s =
      (s.writeReg64 rd (s.readReg64 rn)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_false_res,
    State.writeReg, State.readReg]

private theorem step_orr_mov {svc : Arm64.State → Arm64.State} (rd rm : BitVec 5) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr rd) .xzr (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rm))).advancePC := by
  have hxzr : s.readReg64 .xzr = 0#64 := rfl
  simp [Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.shiftVal, Arm64.shift64, State.writeReg, State.readReg, hxzr]

private theorem step_adds_imm1_gen (prog : Arm64.Program) (rd rn : BitVec 5) (hrd : rd ≠ 31#5)
    (s : Arm64.State) :
    let x := s.readReg64 (.gpr rn)
    let s' := prog.evalInst (.addSubImm .W64 .ADDS (.gpr rd) (.gpr rn) 1#12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = x + 1#64 ∧
    s'.pstate.c = decide (2 ^ 64 ≤ x.toNat + 1) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.addSubImm .W64 .ADDS (.gpr rd) (.gpr rn) 1#12 false) s =
      ((s.writeReg64 (.gpr rd) (AddWithCarry64 (s.readReg64 (.gpr rn)) 1#64 false).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) 1#64 false).2).advancePC := by
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr rd) = _
    rw [writeReg64_readReg64_same _ _ hrd, addWithCarry64_false_res]
  · change (AddWithCarry64 (s.readReg64 (.gpr rn)) 1#64 false).2.c = _
    simpa using addWithCarry64_false_c (s.readReg64 (.gpr rn)) 1#64
  · intro k hk
    change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr k) = s.readReg64 (.gpr k)
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_ubfm_lsr (prog : Arm64.Program) (rd rn : BitVec 5) (hrd : rd ≠ 31#5)
    (immr : Nat) (him : immr = 59 ∨ immr = 61) (s : Arm64.State) :
    let s' := prog.evalInst (.bitfield .W64 .UBFM (.gpr rd) (.gpr rn) immr 63) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) >>> immr ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval_bf :
      evalBitfield .W64 .UBFM (s.readReg .W64 (.gpr rd)) (s.readReg .W64 (.gpr rn)) immr 63 =
        s.readReg64 (.gpr rn) >>> immr := by
    rcases him with rfl | rfl <;> rfl
  have hev : prog.evalInst (.bitfield .W64 .UBFM (.gpr rd) (.gpr rn) immr 63) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) >>> immr)).advancePC := by
    dsimp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execBitfield]
    rw [heval_bf]; rfl
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_ubfm_lsl (prog : Arm64.Program) (rd rn : BitVec 5) (hrd : rd ≠ 31#5)
    (sh : Nat) (hsh : sh = 5 ∨ sh = 3) (s : Arm64.State) :
    let immr := 64 - sh
    let imms := 63 - sh
    let s' := prog.evalInst (.bitfield .W64 .UBFM (.gpr rd) (.gpr rn) immr imms) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) <<< sh ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval_bf :
      evalBitfield .W64 .UBFM (s.readReg .W64 (.gpr rd)) (s.readReg .W64 (.gpr rn)) (64 - sh) (63 - sh) =
        s.readReg64 (.gpr rn) <<< sh := by
    rcases hsh with rfl | rfl <;> rfl
  have hev : prog.evalInst (.bitfield .W64 .UBFM (.gpr rd) (.gpr rn) (64 - sh) (63 - sh)) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) <<< sh)).advancePC := by
    dsimp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execBitfield]
    rw [heval_bf]; rfl
  dsimp only; rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_movz (prog : Arm64.Program) (rd : BitVec 5) (hrd : rd ≠ 31#5)
    (imm : BitVec 16) (s : Arm64.State) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hev : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm 0) s =
      (s.writeReg64 (.gpr rd) (imm.zeroExtend 64)).advancePC := by
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg]
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_cbnz (prog : Arm64.Program) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.cbz .W64 true (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) ≠ 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : s.readReg64 (.gpr rt) = 0#64
  · have hcond : ((s.readReg64 (.gpr rt) == 0#64) != true) = false := by simp [hz]
    have hs' : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.advancePC := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        Bool.false_eq_true, ↓reduceIte]
    rw [hs']; refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩; simp [Arm64.State.advancePC, hz]
  · have hcond : ((s.readReg64 (.gpr rt) == 0#64) != true) = true := by simp [hz]
    have hs' : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.setPC (s.pc + off) := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hcond, ↓reduceIte]
    rw [hs']; refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩; simp [Arm64.State.setPC, hz]

private theorem step_bCond_cs (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.bCond .CS off) s
    s'.pc = (if s.pstate.c then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hif : prog.evalInst (.bCond .CS off) s =
      if s.pstate.c then s.setPC (s.pc + off) else s.advancePC := rfl
  rw [hif]
  cases hc : s.pstate.c <;>
    simp [Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.readReg64]

private theorem step_bCond_cc (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.bCond .CC off) s
    s'.pc = (if !s.pstate.c then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hif : prog.evalInst (.bCond .CC off) s =
      if !s.pstate.c then s.setPC (s.pc + off) else s.advancePC := rfl
  rw [hif]
  cases hc : s.pstate.c <;>
    simp [Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.readReg64]

private theorem step_b (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.b off) s
    s'.pc = s.pc + off ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_bl (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.bl off) s
    s'.pc = s.pc + off ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 30#5) = s.pc + 4#64 ∧
    (∀ k : BitVec 5, k ≠ 30#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.bl off) s =
      (s.writeReg64 (.gpr 30#5) (s.pc + 4#64)).setPC (s.pc + off) := by
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact writeReg64_readReg64_same _ _ (by decide) _
  · intro k hk; exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst (.ret (.gpr 30#5)) s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-! ### Callee `lantern_is_within_slot_range` Trace & Contract Composition -/

private def iwsrReads (storeAddr : BitVec 64) (m : Lantern.Reference.Memory)
    (storeNat slotNat rangeNat curNat : Nat) : List DataAccess :=
  [⟨false, storeAddr + BitVec.ofNat 64 STORE_SLOT_DURATION_MS, 8⟩] ++
  (if 2 ^ 64 ≤ slotNat * slotDurationMs m storeNat then []
   else [⟨false, storeAddr + BitVec.ofNat 64 STORE_GENESIS_TIME_MS, 8⟩]) ++
  [⟨false, storeAddr + BitVec.ofNat 64 STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, 8⟩] ++
  (if curNat + disparity m storeNat <
        slotNat * slotDurationMs m storeNat + genesisTimeMs m storeNat ∨
      2 ^ 64 ≤ slotNat + rangeNat ∨ 2 ^ 64 ≤ slotNat + rangeNat + 1 then []
   else [⟨false, storeAddr + BitVec.ofNat 64 STORE_SLOT_DURATION_MS, 8⟩] ++
        (if 2 ^ 64 ≤ (slotNat + rangeNat + 1) * slotDurationMs m storeNat then []
         else [⟨false, storeAddr + BitVec.ofNat 64 STORE_GENESIS_TIME_MS, 8⟩]) ++
        [⟨false, storeAddr + BitVec.ofNat 64 STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, 8⟩])

private def iwsrSteps (m : Lantern.Reference.Memory)
    (storeNat slotNat rangeNat curNat : Nat) : Nat :=
  (if 2 ^ 64 ≤ slotNat * slotDurationMs m storeNat then 5
   else if 2 ^ 64 ≤ slotNat * slotDurationMs m storeNat + genesisTimeMs m storeNat then 8
   else 7) + 5 +
  (if curNat + disparity m storeNat <
        slotNat * slotDurationMs m storeNat + genesisTimeMs m storeNat then 2
   else if 2 ^ 64 ≤ slotNat + rangeNat then 4
   else if 2 ^ 64 ≤ slotNat + rangeNat + 1 then 6
   else 6 +
     (if 2 ^ 64 ≤ (slotNat + rangeNat + 1) * slotDurationMs m storeNat then 5
      else if 2 ^ 64 ≤ (slotNat + rangeNat + 1) * slotDurationMs m storeNat + genesisTimeMs m storeNat then 8
      else 7) + 5)

private theorem iwsrSteps_le (m : Lantern.Reference.Memory)
    (storeNat slotNat rangeNat curNat : Nat) :
    iwsrSteps m storeNat slotNat rangeNat curNat ≤ 32 := by
  unfold iwsrSteps
  repeat' split
  all_goals omega

private theorem iwsrReads_write_false (storeAddr : BitVec 64) (m : Lantern.Reference.Memory)
    (storeNat slotNat rangeNat curNat : Nat) :
    ∀ da ∈ iwsrReads storeAddr m storeNat slotNat rangeNat curNat, da.write = false := by
  intro da hda; unfold iwsrReads at hda
  simp only [List.mem_append] at hda
  rcases hda with ((h | h) | h) | h
  · simp at h; rw [h]
  · split at h <;> simp at h; rw [h]
  · simp at h; rw [h]
  · split at h
    · simp at h
    · simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · simp at h; rw [h]
      · split at h <;> simp at h; rw [h]
      · simp at h; rw [h]

private abbrev iwsrMkEv := Lantern.ARM64.lantern_is_within_slot_range.mkEv

private def ci0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x1a0#64)
private def ci1  : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 17#5) (.gpr 1#5) (.gpr 16#5) .xzr
private def ci2  : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 4#5) (.gpr 1#5) (.gpr 16#5) .xzr
private def ci3  : Arm64.Instr := .cbz .W64 true (.gpr 17#5) 16#64
private def ci4  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x10#64)
private def ci5  : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 4#5) (.gpr 4#5) (.gpr 16#5) .LSL 0
private def ci6  : Arm64.Instr := .bCond .CC 8#64
private def ci7  : Arm64.Instr := .moveWide .W64 .MOVN (.gpr 4#5) 0#16 0
private def ci8  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x280#64)
private def ci9  : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 5#5) (.gpr 3#5) (.gpr 16#5) .LSL 0
private def ci10 : Arm64.Instr := .condSelect .W64 .CSINV (.gpr 5#5) (.gpr 5#5) .xzr .CC
private def ci11 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 4#5) .LSL 0
private def ci12 : Arm64.Instr := .bCond .CC 0x50#64
private def ci13 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 6#5) (.gpr 1#5) (.gpr 2#5) .LSL 0
private def ci14 : Arm64.Instr := .bCond .CS 0x40#64
private def ci15 : Arm64.Instr := .addSubImm .W64 .ADDS (.gpr 6#5) (.gpr 6#5) 1#12 false
private def ci16 : Arm64.Instr := .bCond .CS 0x38#64
private def ci17 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x1a0#64)
private def ci18 : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 17#5) (.gpr 6#5) (.gpr 16#5) .xzr
private def ci19 : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 4#5) (.gpr 6#5) (.gpr 16#5) .xzr
private def ci20 : Arm64.Instr := .cbz .W64 true (.gpr 17#5) 16#64
private def ci21 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x10#64)
private def ci22 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 4#5) (.gpr 4#5) (.gpr 16#5) .LSL 0
private def ci23 : Arm64.Instr := .bCond .CC 8#64
private def ci24 : Arm64.Instr := .moveWide .W64 .MOVN (.gpr 4#5) 0#16 0
private def ci25 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x280#64)
private def ci26 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 4#5) (.gpr 4#5) (.gpr 16#5) .LSL 0
private def ci27 : Arm64.Instr := .condSelect .W64 .CSINV (.gpr 4#5) (.gpr 4#5) .xzr .CC
private def ci28 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 3#5) .LSL 0
private def ci29 : Arm64.Instr := .bCond .CC 12#64
private def ci30 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0
private def ci31 : Arm64.Instr := .ret (.gpr 30#5)
private def ci32 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def ci33 : Arm64.Instr := .ret (.gpr 30#5)

private theorem cdec0  : Arm64.decode c1Words[0]  = some ci0  := by decide
private theorem cdec1  : Arm64.decode c1Words[1]  = some ci1  := by decide
private theorem cdec2  : Arm64.decode c1Words[2]  = some ci2  := by decide
private theorem cdec3  : Arm64.decode c1Words[3]  = some ci3  := by decide
private theorem cdec4  : Arm64.decode c1Words[4]  = some ci4  := by decide
private theorem cdec5  : Arm64.decode c1Words[5]  = some ci5  := by decide
private theorem cdec6  : Arm64.decode c1Words[6]  = some ci6  := by decide
private theorem cdec7  : Arm64.decode c1Words[7]  = some ci7  := by decide
private theorem cdec8  : Arm64.decode c1Words[8]  = some ci8  := by decide
private theorem cdec9  : Arm64.decode c1Words[9]  = some ci9  := by decide
private theorem cdec10 : Arm64.decode c1Words[10] = some ci10 := by decide
private theorem cdec11 : Arm64.decode c1Words[11] = some ci11 := by decide
private theorem cdec12 : Arm64.decode c1Words[12] = some ci12 := by decide
private theorem cdec13 : Arm64.decode c1Words[13] = some ci13 := by decide
private theorem cdec14 : Arm64.decode c1Words[14] = some ci14 := by decide
private theorem cdec15 : Arm64.decode c1Words[15] = some ci15 := by decide
private theorem cdec16 : Arm64.decode c1Words[16] = some ci16 := by decide
private theorem cdec17 : Arm64.decode c1Words[17] = some ci17 := by decide
private theorem cdec18 : Arm64.decode c1Words[18] = some ci18 := by decide
private theorem cdec19 : Arm64.decode c1Words[19] = some ci19 := by decide
private theorem cdec20 : Arm64.decode c1Words[20] = some ci20 := by decide
private theorem cdec21 : Arm64.decode c1Words[21] = some ci21 := by decide
private theorem cdec22 : Arm64.decode c1Words[22] = some ci22 := by decide
private theorem cdec23 : Arm64.decode c1Words[23] = some ci23 := by decide
private theorem cdec24 : Arm64.decode c1Words[24] = some ci24 := by decide
private theorem cdec25 : Arm64.decode c1Words[25] = some ci25 := by decide
private theorem cdec26 : Arm64.decode c1Words[26] = some ci26 := by decide
private theorem cdec27 : Arm64.decode c1Words[27] = some ci27 := by decide
private theorem cdec28 : Arm64.decode c1Words[28] = some ci28 := by decide
private theorem cdec29 : Arm64.decode c1Words[29] = some ci29 := by decide
private theorem cdec30 : Arm64.decode c1Words[30] = some ci30 := by decide
private theorem cdec31 : Arm64.decode c1Words[31] = some ci31 := by decide
private theorem cdec32 : Arm64.decode c1Words[32] = some ci32 := by decide
private theorem cdec33 : Arm64.decode c1Words[33] = some ci33 := by decide

private theorem cstep_ldr (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea : BitVec 64)
    (hins : ins = .ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off))
    (hrt : rt ≠ 31#5) (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hea, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem umulh_val (x y : BitVec 64) :
    ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64 =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hle : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hprod : x.toNat * y.toNat < 2 ^ 128 := by omega
  have h128 : (x.zeroExtend 128 * y.zeroExtend 128).toNat = x.toNat * y.toNat := by
    dsimp only [BitVec.zeroExtend]
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128), Nat.mod_eq_of_lt hprod]
  dsimp only [BitVec.truncate]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h128, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]

private theorem cstep_umulh (prog : Arm64.Program) (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5)
    (s : Arm64.State) :
    let s' := prog.evalInst (.dataProc3 .W64 .UMULH (.gpr rd) (.gpr rn) (.gpr rm) .xzr) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr rn)).toNat * (s.readReg64 (.gpr rm)).toNat) / 2 ^ 64) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc3,
    Arm64.State.writeReg, Arm64.State.advancePC, umulh_val]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem cstep_mul (prog : Arm64.Program) (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5)
    (s : Arm64.State) :
    let s' := prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) .xzr) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr rn)).toNat * (s.readReg64 (.gpr rm)).toNat) % 2 ^ 64) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hxzr : s.readReg64 .xzr = 0#64 := rfl
  have hmul : s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr rn)).toNat * (s.readReg64 (.gpr rm)).toNat) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc3, hxzr,
    BitVec.zero_add, hmul, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem cstep_adds (prog : Arm64.Program) (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5)
    (s : Arm64.State) :
    let x := s.readReg64 (.gpr rn)
    let y := s.readReg64 (.gpr rm)
    let s' := prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = x + y ∧
    s'.pstate.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 (.gpr rd) (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr rd) = _
    rw [writeReg64_readReg64_same _ _ hrd, addWithCarry64_false_res]
  · exact addWithCarry64_false_c _ _
  · intro k hk
    change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr k) = s.readReg64 (.gpr k)
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem cstep_movn_x4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst (.moveWide .W64 .MOVN (.gpr 4#5) 0#16 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hval : ~~~((0#16 : BitVec 16).zeroExtend 64 <<< 0) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  have hev : prog.evalInst (.moveWide .W64 .MOVN (.gpr 4#5) 0#16 0) s =
      (s.writeReg64 (.gpr 4#5) (BitVec.ofNat 64 (2 ^ 64 - 1))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide, hval, Arm64.State.writeReg]
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem cstep_csinv_cc (prog : Arm64.Program) (rd : BitVec 5) (hrd : rd ≠ 31#5)
    (s : Arm64.State) :
    let s' := prog.evalInst (.condSelect .W64 .CSINV (.gpr rd) (.gpr rd) .xzr .CC) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = (if s.pstate.c then BitVec.ofNat 64 (2 ^ 64 - 1) else s.readReg64 (.gpr rd)) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hxzr : s.readReg64 .xzr = 0#64 := rfl
  have hnot0 : ~~~(0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  by_cases hc : s.pstate.c
  · have hcond : ConditionHolds .CC s.pstate = false := by simp [ConditionHolds, hc]
    have hev : prog.evalInst (.condSelect .W64 .CSINV (.gpr rd) (.gpr rd) .xzr .CC) s =
        (s.writeReg64 (.gpr rd) (BitVec.ofNat 64 (2 ^ 64 - 1))).advancePC := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect,
        hcond, Bool.false_eq_true, ↓reduceIte, Arm64.State.readReg, hxzr, hnot0, Arm64.State.writeReg]
    rw [hev]
    refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
    simp only [hc, ↓reduceIte]; exact writeReg64_readReg64_same _ _ hrd _
  · have hcf : s.pstate.c = false := Bool.eq_false_iff.mpr hc
    have hcond : ConditionHolds .CC s.pstate = true := by simp [ConditionHolds, hcf]
    have hev : prog.evalInst (.condSelect .W64 .CSINV (.gpr rd) (.gpr rd) .xzr .CC) s =
        (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rd))).advancePC := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect,
        hcond, ↓reduceIte, Arm64.State.readReg, Arm64.State.writeReg]
    rw [hev]
    refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact writeReg64_readReg64_same _ _ hrd _

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt; have hy := y.isLt
  have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_not]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hny]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat =
      1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hny65, hx65,
      show (1#65 : BitVec 65).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.msb_eq_decide, hsum]
  by_cases h : y.toNat ≤ x.toNat
  · have : 2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by omega
    simp [h, this]
  · have : ¬(2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - y.toNat + x.toNat)) := by omega
    simp [h, this]

private theorem cstep_cmp (prog : Arm64.Program) (rn rm : BitVec 5) (s : Arm64.State) :
    let x := s.readReg64 (.gpr rn)
    let y := s.readReg64 (.gpr rm)
    let s' := prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (y.toNat ≤ x.toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hev : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg]; rfl
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  exact addWithCarry64_sub_c (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm))
private theorem store_fixed_val : IsWithinSlotRange.STORE_FIXED = 2224 := rfl
private theorem store_dur_val : IsWithinSlotRange.STORE_SLOT_DURATION_MS = 416 := rfl
private theorem store_gen_val : IsWithinSlotRange.STORE_GENESIS_TIME_MS = 16 := rfl
private theorem store_disp_val : IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY = 640 := rfl

private def satSlotTime (m : Lantern.Reference.Memory) (storeNat sVal : Nat) : Nat :=
  min (sVal * slotDurationMs m storeNat + genesisTimeMs m storeNat) (2 ^ 64 - 1)

private theorem satSlotTime_lt (m : Lantern.Reference.Memory) (storeNat sVal : Nat) :
    satSlotTime m storeNat sVal < 2 ^ 64 := by
  unfold satSlotTime; omega

private def satWithDisp (base disp : Nat) : Nat :=
  min (base + disp) (2 ^ 64 - 1)

private theorem satWithDisp_lt (base disp : Nat) : satWithDisp base disp < 2 ^ 64 := by
  unfold satWithDisp; omega

private theorem iwsr_slotTime_exec (e : Contract.Env) (m : Lantern.Reference.Memory) (a : IsWithinSlotRange.Args)
    (wOff : Nat) (hwoff : wOff = 0 ∨ wOff = 17)
    (sReg : BitVec 5) (hsReg : sReg = (if wOff = 0 then 1#5 else 6#5))
    (sVal : Nat) (hsVal : sVal < 2 ^ 64)
    (s0 : Arm64.State)
    (hprog : e.prog = Arm64.Program.ofWords e.base c1Words.toList)
    (hmk : e.mkEvent = iwsrMkEv)
    (hload : e.prog.CodeLoaded e.state.mem)
    (hstore_fit : Fits a.store STORE_FIXED)
    (hadm : Admissible (IsWithinSlotRange.argsList a) (IsWithinSlotRange.spec.stackBound .arm64 m a)
      (IsWithinSlotRange.spec.readable m a) (IsWithinSlotRange.spec.writable m a) e m)
    (hrun0 : s0.status = .Running) (hmem0 : s0.mem = e.state.mem)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (4 * wOff))
    (hsp0 : s0.sp = e.state.sp)
    (hx0 : s0.readReg64 (.gpr 0#5) = addr a.store)
    (hsr : s0.readReg64 (.gpr sReg) = BitVec.ofNat 64 sVal)
    (hx1 : s0.readReg64 (.gpr 1#5) = addr a.slot)
    (hx2 : s0.readReg64 (.gpr 2#5) = addr a.slot_range)
    (hx3 : s0.readReg64 (.gpr 3#5) = addr a.current_time_ms) :
    ∃ sOut evs,
      DSeg e.prog e.mkEvent s0 sOut evs ∧
      sOut.status = .Running ∧
      sOut.mem = e.state.mem ∧
      sOut.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 8)) ∧
      sOut.sp = e.state.sp ∧
      sOut.readReg64 (.gpr 0#5) = addr a.store ∧
      sOut.readReg64 (.gpr 1#5) = addr a.slot ∧
      sOut.readReg64 (.gpr 2#5) = addr a.slot_range ∧
      sOut.readReg64 (.gpr 3#5) = addr a.current_time_ms ∧
      sOut.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satSlotTime m a.store sVal) ∧
      evs.flatMap Event.accesses =
        (if 2 ^ 64 ≤ sVal * slotDurationMs m a.store then
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩]
         else
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
           ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ∧
      evs.length =
        (if 2 ^ 64 ≤ sVal * slotDurationMs m a.store then 5
         else if 2 ^ 64 ≤ sVal * slotDurationMs m a.store + genesisTimeMs m a.store then 8
         else 7) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  have hdur_fit : Fits (a.store + STORE_SLOT_DURATION_MS) 8 := by
    change a.store + 2224 ≤ 2 ^ 64 at hstore_fit; change a.store + 416 + 8 ≤ 2 ^ 64; omega
  have hgen_fit : Fits (a.store + STORE_GENESIS_TIME_MS) 8 := by
    change a.store + 2224 ≤ 2 ^ 64 at hstore_fit; change a.store + 16 + 8 ≤ 2 ^ 64; omega
  have hadd_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS) := by
    change addr a.store + 0x1a0#64 = addr (a.store + 416)
    exact addr_add_nat a.store 416 (by change a.store + 416 + 8 ≤ 2 ^ 64 at hdur_fit; omega)
  have hadd_gen : addr a.store + 0x10#64 = addr (a.store + STORE_GENESIS_TIME_MS) := by
    change addr a.store + 0x10#64 = addr (a.store + 16)
    exact addr_add_nat a.store 16 (by change a.store + 16 + 8 ≤ 2 ^ 64 at hgen_fit; omega)
  have hcanR_dur : e.state.mem.canRead (addr (a.store + STORE_SLOT_DURATION_MS)) 8 = true :=
    canRead_store_field hadm hstore_fit (by change 416 + 8 ≤ 2224; omega)
  have hcanR_gen : e.state.mem.canRead (addr (a.store + STORE_GENESIS_TIME_MS)) 8 = true :=
    canRead_store_field hadm hstore_fit (by change 16 + 8 ≤ 2224; omega)
  have hfetch_k : ∀ (st : Arm64.State) (k : Fin c1Words.size),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem st.mem st.pc = Arm64.decode c1Words[k.val] := by
    intro st k hm hpc; rw [hprog, hpc, hm]
    exact fetch_word_at e.base c1Words e.state.mem (hprog ▸ hload) k
  have hsReg_ne_0 : sReg ≠ 0#5 := by rcases hwoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_4 : sReg ≠ 4#5 := by rcases hwoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_16 : sReg ≠ 16#5 := by rcases hwoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_17 : sReg ≠ 17#5 := by rcases hwoff with rfl | rfl <;> rw [hsReg] <;> decide
  let ins0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x1a0#64)
  let ins1 : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 17#5) (.gpr sReg) (.gpr 16#5) .xzr
  let ins2 : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 4#5) (.gpr sReg) (.gpr 16#5) .xzr
  let ins3 : Arm64.Instr := .cbz .W64 true (.gpr 17#5) 16#64
  let ins4 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x10#64)
  let ins5 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 4#5) (.gpr 4#5) (.gpr 16#5) .LSL 0
  let ins6 : Arm64.Instr := .bCond .CC 8#64
  let ins7 : Arm64.Instr := .moveWide .W64 .MOVN (.gpr 4#5) 0#16 0
  have hwoff_lt : ∀ j ≤ 7, wOff + j < c1Words.size := by
    intro j hj; rcases hwoff with rfl | rfl <;> rw [c1Words_size] <;> omega
  have hdec0 : Arm64.decode (c1Words[wOff]'(hwoff_lt 0 (by omega))) = some ins0 := by
    rcases hwoff with rfl | rfl; exact cdec0; exact cdec17
  have hdec1 : Arm64.decode (c1Words[wOff + 1]'(hwoff_lt 1 (by omega))) = some ins1 := by
    dsimp only [ins1]; rw [hsReg]
    rcases hwoff with rfl | rfl
    · exact cdec1
    · exact cdec18
  have hdec2 : Arm64.decode (c1Words[wOff + 2]'(hwoff_lt 2 (by omega))) = some ins2 := by
    dsimp only [ins2]; rw [hsReg]
    rcases hwoff with rfl | rfl
    · exact cdec2
    · exact cdec19
  have hdec3 : Arm64.decode (c1Words[wOff + 3]'(hwoff_lt 3 (by omega))) = some ins3 := by
    rcases hwoff with rfl | rfl; exact cdec3; exact cdec20
  have hdec4 : Arm64.decode (c1Words[wOff + 4]'(hwoff_lt 4 (by omega))) = some ins4 := by
    rcases hwoff with rfl | rfl; exact cdec4; exact cdec21
  have hdec5 : Arm64.decode (c1Words[wOff + 5]'(hwoff_lt 5 (by omega))) = some ins5 := by
    rcases hwoff with rfl | rfl; exact cdec5; exact cdec22
  have hdec6 : Arm64.decode (c1Words[wOff + 6]'(hwoff_lt 6 (by omega))) = some ins6 := by
    rcases hwoff with rfl | rfl; exact cdec6; exact cdec23
  have hdec7 : Arm64.decode (c1Words[wOff + 7]'(hwoff_lt 7 (by omega))) = some ins7 := by
    rcases hwoff with rfl | rfl; exact cdec7; exact cdec24
  -- Step 0: ldr x16, [x0, #0x1a0]
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some ins0 := by
    rw [← hdec0]; exact hfetch_k s0 ⟨wOff, hwoff_lt 0 (by omega)⟩ hmem0 hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst ins0 s0 := ⟨_, rfl⟩
  have hst0 := cstep_ldr e.prog ins0 s0 16#5 0#5 0x1a0#64 (addr (a.store + STORE_SLOT_DURATION_MS))
    rfl (by decide) (by rw [hx0, hadd_dur]) (by rw [hmem0]; exact hcanR_dur)
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_x16_0, hs1_regs⟩ := hst0
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem0]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 1)) := by
    rw [hs1_pc0, hpc0, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.store := by rw [hs1_regs 0#5 (by decide), hx0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs1_regs 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs1_regs 2#5 (by decide), hx2]
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs1_regs 3#5 (by decide), hx3]
  have hs1_sr : s1.readReg64 (.gpr sReg) = BitVec.ofNat 64 sVal := by rw [hs1_regs sReg hsReg_ne_16, hsr]
  have hs1_x16 : s1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (slotDurationMs m a.store) := by
    rw [hs1_x16_0, hmem0]
    exact read64_eq_ofNat_u64At e.state.mem m hadm.memory (a.store + STORE_SLOT_DURATION_MS)
  have hev0_acc : (e.mkEvent ins0 s0).accesses =
      [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] := by
    rw [hmk]; simp [iwsrMkEv, Lantern.ARM64.lantern_is_within_slot_range.mkEv, ins0, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hx0, hadd_dur]
  -- Step 1: umulh x17, sReg, x16
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some ins1 := by
    rw [← hdec1]; exact hfetch_k s1 ⟨wOff + 1, hwoff_lt 1 (by omega)⟩ hs1_mem hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst ins1 s1 := ⟨_, rfl⟩
  have hst1 := cstep_umulh e.prog 17#5 sReg 16#5 (by decide) s1; dsimp only [ins1] at hs2_eq; rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x17_0, hs2_regs⟩ := hst1
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 2)) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.store := by rw [hs2_regs 0#5 (by decide), hs1_x0]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs2_regs 1#5 (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs2_regs 2#5 (by decide), hs1_x2]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs2_regs 3#5 (by decide), hs1_x3]
  have hs2_sr : s2.readReg64 (.gpr sReg) = BitVec.ofNat 64 sVal := by rw [hs2_regs sReg hsReg_ne_17, hs1_sr]
  have hs2_x16 : s2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (slotDurationMs m a.store) := by
    rw [hs2_regs 16#5 (by decide), hs1_x16]
  have hdur_lt : slotDurationMs m a.store < 2 ^ 64 := IsWithinSlotRange.u64At_lt m _
  have hgen_lt : genesisTimeMs m a.store < 2 ^ 64 := IsWithinSlotRange.u64At_lt m _
  have hs2_x17 : s2.readReg64 (.gpr 17#5) =
      BitVec.ofNat 64 ((sVal * slotDurationMs m a.store) / 2 ^ 64) := by
    rw [hs2_x17_0, hs1_sr, hs1_x16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsVal,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdur_lt]
  have hev1_acc : (e.mkEvent ins1 s1).accesses = [] := by rw [hmk]; rfl
  -- Step 2: mul x4, sReg, x16
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some ins2 := by
    rw [← hdec2]; exact hfetch_k s2 ⟨wOff + 2, hwoff_lt 2 (by omega)⟩ hs2_mem hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst ins2 s2 := ⟨_, rfl⟩
  have hst2 := cstep_mul e.prog 4#5 sReg 16#5 (by decide) s2; dsimp only [ins2] at hs3_eq; rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x4_0, hs3_regs⟩ := hst2
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 3)) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.store := by rw [hs3_regs 0#5 (by decide), hs2_x0]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs3_regs 1#5 (by decide), hs2_x1]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs3_regs 2#5 (by decide), hs2_x2]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs3_regs 3#5 (by decide), hs2_x3]
  have hs3_x17 : s3.readReg64 (.gpr 17#5) =
      BitVec.ofNat 64 ((sVal * slotDurationMs m a.store) / 2 ^ 64) := by
    rw [hs3_regs 17#5 (by decide), hs2_x17]
  have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 ((sVal * slotDurationMs m a.store) % 2 ^ 64) := by
    rw [hs3_x4_0, hs2_sr, hs2_x16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsVal,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdur_lt]
  have hev2_acc : (e.mkEvent ins2 s2).accesses = [] := by rw [hmk]; rfl
  -- Step 3: cbnz x17, +0x10 (to wOff + 7)
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some ins3 := by
    rw [← hdec3]; exact hfetch_k s3 ⟨wOff + 3, hwoff_lt 3 (by omega)⟩ hs3_mem hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst ins3 s3 := ⟨_, rfl⟩
  have hst3 := step_cbnz e.prog 17#5 16#64 s3; dsimp only [ins3] at hs4_eq; rw [← hs4_eq] at hst3
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs⟩ := hst3
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.store := by rw [hs4_regs 0#5, hs3_x0]
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs4_regs 1#5, hs3_x1]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs4_regs 2#5, hs3_x2]
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs4_regs 3#5, hs3_x3]
  have hs4_x4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 ((sVal * slotDurationMs m a.store) % 2 ^ 64) := by
    rw [hs4_regs 4#5, hs3_x4]
  have hev3_acc : (e.mkEvent ins3 s3).accesses = [] := by rw [hmk]; rfl
  by_cases hov1 : 2 ^ 64 ≤ sVal * slotDurationMs m a.store
  · have hq_pos : 0 < (sVal * slotDurationMs m a.store) / 2 ^ 64 :=
      Nat.div_pos hov1 (by decide)
    have hq_lt : (sVal * slotDurationMs m a.store) / 2 ^ 64 < 2 ^ 64 := by
      have hm_le : sVal * slotDurationMs m a.store ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact Nat.div_lt_of_lt_mul (by omega)
    have hx17_ne : s3.readReg64 (.gpr 17#5) ≠ 0#64 := by
      rw [hs3_x17]; intro heq
      have ht := congrArg BitVec.toNat heq
      have hpos : 0 < (sVal * slotDurationMs m a.store) / 2 ^ 64 := Nat.div_pos hov1 (by decide)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt, show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; omega
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 7)) := by
      simp only [hs4_pc0, hx17_ne, ne_eq, not_false_eq_true, ↓reduceIte, hs3_pc, BitVec.add_assoc]
      rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    -- Step 7: movn x4, #0
    have hf7 : e.prog.fetchMem s4.mem s4.pc = some ins7 := by
      rw [← hdec7]; exact hfetch_k s4 ⟨wOff + 7, hwoff_lt 7 (by omega)⟩ hs4_mem hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst ins7 s4 := ⟨_, rfl⟩
    have hst7 := cstep_movn_x4 e.prog s4; dsimp only [ins7] at hs5_eq; rw [← hs5_eq] at hst7
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x4_0, hs5_regs⟩ := hst7
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 8)) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    have hsat : satSlotTime m a.store sVal = 2 ^ 64 - 1 := by unfold satSlotTime; omega
    let evs := [e.mkEvent ins0 s0, e.mkEvent ins1 s1, e.mkEvent ins2 s2, e.mkEvent ins3 s3, e.mkEvent ins7 s4]
    have hseg : DSeg e.prog e.mkEvent s0 s5 evs :=
      .step hrun0 hf0 rfl rfl hs1_eq (.step hs1_run hf1 rfl rfl hs2_eq
        (.step hs2_run hf2 rfl rfl hs3_eq (.step hs3_run hf3 rfl rfl hs4_eq
          (.step hs4_run hf7 rfl rfl hs5_eq (.nil s5)))))
    refine ⟨s5, evs, hseg, hs5_run, hs5_mem, hs5_pc, hs5_sp,
      (hs5_regs 0#5 (by decide)).trans hs4_x0,
      (hs5_regs 1#5 (by decide)).trans hs4_x1,
      (hs5_regs 2#5 (by decide)).trans hs4_x2,
      (hs5_regs 3#5 (by decide)).trans hs4_x3,
      by rw [hs5_x4_0, hsat], ?_, by simp [evs, hov1], ?_⟩
    · simp only [evs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hev0_acc, hev1_acc, hev2_acc, hev3_acc]; simp [hov1, hmk, iwsrMkEv, Lantern.ARM64.lantern_is_within_slot_range.mkEv, ins7, dataAccesses]
    · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> rw [hmk]
      · exact ⟨hsp0, rfl⟩
      · exact ⟨hs1_sp, rfl⟩
      · exact ⟨hs2_sp, rfl⟩
      · exact ⟨hs3_sp, rfl⟩
      · exact ⟨hs4_sp, rfl⟩
  · have hm_lt : sVal * slotDurationMs m a.store < 2 ^ 64 := Nat.lt_of_not_le hov1
    have hq_zero : (sVal * slotDurationMs m a.store) / 2 ^ 64 = 0 := Nat.div_eq_of_lt hm_lt
    have hx17_z : s3.readReg64 (.gpr 17#5) = 0#64 := by rw [hs3_x17, hq_zero]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 4)) := by
      simp only [hs4_pc0, hx17_z, ne_eq, not_true_eq_false, ↓reduceIte, hs3_pc, BitVec.add_assoc]
      rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    -- Step 4: ldr x16, [x0, #0x10]
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some ins4 := by
      rw [← hdec4]; exact hfetch_k s4 ⟨wOff + 4, hwoff_lt 4 (by omega)⟩ hs4_mem hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst ins4 s4 := ⟨_, rfl⟩
    have hst4 := cstep_ldr e.prog ins4 s4 16#5 0#5 0x10#64 (addr (a.store + STORE_GENESIS_TIME_MS))
      rfl (by decide) (by rw [hs4_x0, hadd_gen]) (by rw [hs4_mem]; exact hcanR_gen)
    rw [← hs5_eq] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x16_0, hs5_regs⟩ := hst4
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 5)) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.store := by rw [hs5_regs 0#5 (by decide), hs4_x0]
    have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs5_regs 1#5 (by decide), hs4_x1]
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs5_regs 2#5 (by decide), hs4_x2]
    have hs5_x3 : s5.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs5_regs 3#5 (by decide), hs4_x3]
    have hs5_x4 : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (sVal * slotDurationMs m a.store) := by
      rw [hs5_regs 4#5 (by decide), hs4_x4, Nat.mod_eq_of_lt hm_lt]
    have hs5_x16 : s5.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (genesisTimeMs m a.store) := by
      rw [hs5_x16_0, hs4_mem]
      exact read64_eq_ofNat_u64At e.state.mem m hadm.memory (a.store + STORE_GENESIS_TIME_MS)
    have hev4_acc : (e.mkEvent ins4 s4).accesses =
        [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩] := by
      rw [hmk]; simp [iwsrMkEv, Lantern.ARM64.lantern_is_within_slot_range.mkEv, ins4, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hs4_x0, hadd_gen]
    -- Step 5: adds x4, x4, x16
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some ins5 := by
      rw [← hdec5]; exact hfetch_k s5 ⟨wOff + 5, hwoff_lt 5 (by omega)⟩ hs5_mem hs5_pc
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst ins5 s5 := ⟨_, rfl⟩
    have hst5 := cstep_adds e.prog 4#5 4#5 16#5 (by decide) s5; dsimp only [ins5] at hs6_eq; rw [← hs6_eq] at hst5
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_x4_0, hs6_c0, hs6_regs⟩ := hst5
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
    have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 6)) := by
      rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.store := by rw [hs6_regs 0#5 (by decide), hs5_x0]
    have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs6_regs 1#5 (by decide), hs5_x1]
    have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs6_regs 2#5 (by decide), hs5_x2]
    have hs6_x3 : s6.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs6_regs 3#5 (by decide), hs5_x3]
    have hs6_x4 : s6.readReg64 (.gpr 4#5) =
        BitVec.ofNat 64 (sVal * slotDurationMs m a.store + genesisTimeMs m a.store) := by
      rw [hs6_x4_0, hs5_x4, hs5_x16, ← BitVec.ofNat_add]
    have hs6_c : s6.pstate.c =
        decide (2 ^ 64 ≤ sVal * slotDurationMs m a.store + genesisTimeMs m a.store) := by
      rw [hs6_c0, hs5_x4, hs5_x16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgen_lt]
    have hev5_acc : (e.mkEvent ins5 s5).accesses = [] := by rw [hmk]; rfl
    -- Step 6: b.lo +0x8 (to wOff + 8)
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some ins6 := by
      rw [← hdec6]; exact hfetch_k s6 ⟨wOff + 6, hwoff_lt 6 (by omega)⟩ hs6_mem hs6_pc
    obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst ins6 s6 := ⟨_, rfl⟩
    have hst6 := step_bCond_cc e.prog 8#64 s6; dsimp only [ins6] at hs7_eq; rw [← hs7_eq] at hst6
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_regs⟩ := hst6
    have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
    have hs7_mem : s7.mem = e.state.mem := by rw [hs7_mem0, hs6_mem]
    have hs7_sp : s7.sp = e.state.sp := by rw [hs7_sp0, hs6_sp]
    have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.store := by rw [hs7_regs 0#5, hs6_x0]
    have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs7_regs 1#5, hs6_x1]
    have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs7_regs 2#5, hs6_x2]
    have hs7_x3 : s7.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs7_regs 3#5, hs6_x3]
    have hs7_x4 : s7.readReg64 (.gpr 4#5) =
        BitVec.ofNat 64 (sVal * slotDurationMs m a.store + genesisTimeMs m a.store) := by
      rw [hs7_regs 4#5, hs6_x4]
    have hev6_acc : (e.mkEvent ins6 s6).accesses = [] := by rw [hmk]; rfl
    by_cases hov2 : 2 ^ 64 ≤ sVal * slotDurationMs m a.store + genesisTimeMs m a.store
    · have hc_t : s6.pstate.c = true := by rw [hs6_c, decide_eq_true_iff]; exact hov2
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 7)) := by
        simp only [hs7_pc0, hc_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs6_pc, BitVec.add_assoc]
        rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
      -- Step 7: movn x4, #0
      have hf7 : e.prog.fetchMem s7.mem s7.pc = some ins7 := by
        rw [← hdec7]; exact hfetch_k s7 ⟨wOff + 7, hwoff_lt 7 (by omega)⟩ hs7_mem hs7_pc
      obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst ins7 s7 := ⟨_, rfl⟩
      have hst7 := cstep_movn_x4 e.prog s7; dsimp only [ins7] at hs8_eq; rw [← hs8_eq] at hst7
      obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x4_0, hs8_regs⟩ := hst7
      have hs8_run : s8.status = .Running := by rw [hs8_run0, hs7_run]
      have hs8_mem : s8.mem = e.state.mem := by rw [hs8_mem0, hs7_mem]
      have hs8_sp : s8.sp = e.state.sp := by rw [hs8_sp0, hs7_sp]
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 8)) := by
        rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
      have hsat : satSlotTime m a.store sVal = 2 ^ 64 - 1 := by unfold satSlotTime; omega
      let evs := [e.mkEvent ins0 s0, e.mkEvent ins1 s1, e.mkEvent ins2 s2, e.mkEvent ins3 s3,
        e.mkEvent ins4 s4, e.mkEvent ins5 s5, e.mkEvent ins6 s6, e.mkEvent ins7 s7]
      have hseg : DSeg e.prog e.mkEvent s0 s8 evs :=
        .step hrun0 hf0 rfl rfl hs1_eq (.step hs1_run hf1 rfl rfl hs2_eq
          (.step hs2_run hf2 rfl rfl hs3_eq (.step hs3_run hf3 rfl rfl hs4_eq
            (.step hs4_run hf4 rfl rfl hs5_eq (.step hs5_run hf5 rfl rfl hs6_eq
              (.step hs6_run hf6 rfl rfl hs7_eq (.step hs7_run hf7 rfl rfl hs8_eq (.nil s8))))))))
      refine ⟨s8, evs, hseg, hs8_run, hs8_mem, hs8_pc, hs8_sp,
        (hs8_regs 0#5 (by decide)).trans hs7_x0,
        (hs8_regs 1#5 (by decide)).trans hs7_x1,
        (hs8_regs 2#5 (by decide)).trans hs7_x2,
        (hs8_regs 3#5 (by decide)).trans hs7_x3,
        by rw [hs8_x4_0, hsat], ?_, by simp [evs, hov1, hov2], ?_⟩
      · simp only [evs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc]
        simp [hov1, hmk, iwsrMkEv, Lantern.ARM64.lantern_is_within_slot_range.mkEv, ins7, dataAccesses]
      · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk]
        · exact ⟨hsp0, rfl⟩
        · exact ⟨hs1_sp, rfl⟩
        · exact ⟨hs2_sp, rfl⟩
        · exact ⟨hs3_sp, rfl⟩
        · exact ⟨hs4_sp, rfl⟩
        · exact ⟨hs5_sp, rfl⟩
        · exact ⟨hs6_sp, rfl⟩
        · exact ⟨hs7_sp, rfl⟩
    · have hc_f : s6.pstate.c = false := by rw [hs6_c, decide_eq_false_iff_not]; exact hov2
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 8)) := by
        simp only [hs7_pc0, hc_f, Bool.not_false, ↓reduceIte, hs6_pc, BitVec.add_assoc]
        rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
      have hsat : satSlotTime m a.store sVal =
          sVal * slotDurationMs m a.store + genesisTimeMs m a.store := by
        unfold satSlotTime; omega
      let evs := [e.mkEvent ins0 s0, e.mkEvent ins1 s1, e.mkEvent ins2 s2, e.mkEvent ins3 s3,
        e.mkEvent ins4 s4, e.mkEvent ins5 s5, e.mkEvent ins6 s6]
      have hseg : DSeg e.prog e.mkEvent s0 s7 evs :=
        .step hrun0 hf0 rfl rfl hs1_eq (.step hs1_run hf1 rfl rfl hs2_eq
          (.step hs2_run hf2 rfl rfl hs3_eq (.step hs3_run hf3 rfl rfl hs4_eq
            (.step hs4_run hf4 rfl rfl hs5_eq (.step hs5_run hf5 rfl rfl hs6_eq
              (.step hs6_run hf6 rfl rfl hs7_eq (.nil s7)))))))
      refine ⟨s7, evs, hseg, hs7_run, hs7_mem, hs7_pc, hs7_sp,
        hs7_x0, hs7_x1, hs7_x2, hs7_x3, by rw [hs7_x4, hsat], ?_, by simp [evs, hov1, hov2], ?_⟩
      · simp only [evs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc]; simp [hov1]
      · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk]
        · exact ⟨hsp0, rfl⟩
        · exact ⟨hs1_sp, rfl⟩
        · exact ⟨hs2_sp, rfl⟩
        · exact ⟨hs3_sp, rfl⟩
        · exact ⟨hs4_sp, rfl⟩
        · exact ⟨hs5_sp, rfl⟩
        · exact ⟨hs6_sp, rfl⟩

private theorem iwsr_withDisp1_exec (e : Contract.Env) (m : Lantern.Reference.Memory) (a : IsWithinSlotRange.Args)
    (s0 : Arm64.State)
    (hprog : e.prog = Arm64.Program.ofWords e.base c1Words.toList)
    (hmk : e.mkEvent = iwsrMkEv)
    (hload : e.prog.CodeLoaded e.state.mem)
    (hent : IsWithinSlotRange.spec.entry m a)
    (hadm : Admissible (IsWithinSlotRange.argsList a) (IsWithinSlotRange.spec.stackBound .arm64 m a)
      (IsWithinSlotRange.spec.readable m a) (IsWithinSlotRange.spec.writable m a) e m)
    (hrun0 : s0.status = .Running) (hmem0 : s0.mem = e.state.mem)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (4 * 8)) (hsp0 : s0.sp = e.state.sp)
    (hx0 : s0.readReg64 (.gpr 0#5) = addr a.store)
    (hx1 : s0.readReg64 (.gpr 1#5) = addr a.slot)
    (hx2 : s0.readReg64 (.gpr 2#5) = addr a.slot_range)
    (hx3 : s0.readReg64 (.gpr 3#5) = addr a.current_time_ms)
    (hx4 : s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satSlotTime m a.store a.slot)) :
    ∃ sOut evs,
      DSeg e.prog e.mkEvent s0 sOut evs ∧
      sOut.status = .Running ∧ sOut.mem = e.state.mem ∧
      sOut.pc = e.base + BitVec.ofNat 64 (4 * 11) ∧ sOut.sp = e.state.sp ∧
      sOut.readReg64 (.gpr 0#5) = addr a.store ∧
      sOut.readReg64 (.gpr 1#5) = addr a.slot ∧
      sOut.readReg64 (.gpr 2#5) = addr a.slot_range ∧
      sOut.readReg64 (.gpr 3#5) = addr a.current_time_ms ∧
      sOut.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satSlotTime m a.store a.slot) ∧
      sOut.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (a.current_time_ms + disparity m a.store) ∧
      evs.flatMap Event.accesses = [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ∧
      evs.length = 3 ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  rcases hent with ⟨_, hstore_fit, _, _, hcur_lt, _, hclk_lt⟩
  have hdisp_fit : Fits (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by
    change a.store + 2224 ≤ 2 ^ 64 at hstore_fit; change a.store + 640 + 8 ≤ 2 ^ 64; omega
  have hadd_disp : addr a.store + 0x280#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := by
    change addr a.store + 0x280#64 = addr (a.store + 640)
    exact addr_add_nat a.store 640 (by change a.store + 640 + 8 ≤ 2 ^ 64 at hdisp_fit; omega)
  have hcanR_disp : e.state.mem.canRead (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) 8 = true :=
    canRead_store_field hadm hstore_fit (by change 640 + 8 ≤ 2224; omega)
  have hfetch_k : ∀ (st : Arm64.State) (k : Fin c1Words.size),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem st.mem st.pc = Arm64.decode c1Words[k.val] := by
    intro st k hm hpc; rw [hprog, hpc, hm]; exact fetch_word_at e.base c1Words e.state.mem (hprog ▸ hload) k
  -- Step 8: ldr x16, [x0, #0x280]
  have hf8 : e.prog.fetchMem s0.mem s0.pc = some ci8 := by
    rw [← cdec8]; exact hfetch_k s0 ⟨8, by rw [c1Words_size]; decide⟩ hmem0 hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst ci8 s0 := ⟨_, rfl⟩
  have hst8 := cstep_ldr e.prog ci8 s0 16#5 0#5 0x280#64 (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY))
    rfl (by decide) (by rw [hx0, hadd_disp]) (by rw [hmem0]; exact hcanR_disp)
  rw [← hs1_eq] at hst8
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_x16_0, hs1_regs⟩ := hst8
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem0]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
    rw [hs1_pc0, hpc0, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.store := by rw [hs1_regs 0#5 (by decide), hx0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs1_regs 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs1_regs 2#5 (by decide), hx2]
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs1_regs 3#5 (by decide), hx3]
  have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satSlotTime m a.store a.slot) := by rw [hs1_regs 4#5 (by decide), hx4]
  have hs1_x16 : s1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (disparity m a.store) := by
    rw [hs1_x16_0, hmem0]
    exact read64_eq_ofNat_u64At e.state.mem m hadm.memory (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)
  have hev8_acc : (e.mkEvent ci8 s0).accesses =
      [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] := by
    rw [hmk]; simp [iwsrMkEv, Lantern.ARM64.lantern_is_within_slot_range.mkEv, ci8, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hx0, hadd_disp]
  -- Step 9: adds x5, x3, x16
  have hf9 : e.prog.fetchMem s1.mem s1.pc = some ci9 := by
    rw [← cdec9]; exact hfetch_k s1 ⟨9, by rw [c1Words_size]; decide⟩ hs1_mem hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst ci9 s1 := ⟨_, rfl⟩
  have hst9 := cstep_adds e.prog 5#5 3#5 16#5 (by decide) s1; dsimp only [ci9] at hs2_eq; rw [← hs2_eq] at hst9
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x5_0, hs2_c0, hs2_regs⟩ := hst9
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hdisp_lt : disparity m a.store < 2 ^ 64 := IsWithinSlotRange.u64At_lt m _
  have hs2_x5 : s2.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (a.current_time_ms + disparity m a.store) := by
    rw [hs2_x5_0, hs1_x3, hs1_x16]; unfold addr; rw [← BitVec.ofNat_add]
  have hclk_lt' : a.current_time_ms + disparity m a.store < 2 ^ 64 - 1 := hclk_lt
  have hs2_c : s2.pstate.c = false := by
    rw [hs2_c0, hs1_x3, hs1_x16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdisp_lt, decide_eq_false_iff_not]; omega
  -- Step 10: csinv x5, x5, xzr, lo
  have hf10 : e.prog.fetchMem s2.mem s2.pc = some ci10 := by
    rw [← cdec10]; exact hfetch_k s2 ⟨10, by rw [c1Words_size]; decide⟩ hs2_mem hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst ci10 s2 := ⟨_, rfl⟩
  have hst10 := cstep_csinv_cc e.prog 5#5 (by decide) s2; dsimp only [ci10] at hs3_eq; rw [← hs3_eq] at hst10
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x5_0, hs3_regs⟩ := hst10
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_x5 : s3.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (a.current_time_ms + disparity m a.store) := by
    rw [hs3_x5_0, hs2_c]; simp [hs2_x5]
  let evs := [e.mkEvent ci8 s0, e.mkEvent ci9 s1, e.mkEvent ci10 s2]
  have hseg : DSeg e.prog e.mkEvent s0 s3 evs :=
    .step hrun0 hf8 rfl rfl hs1_eq (.step hs1_run hf9 rfl rfl hs2_eq (.step hs2_run hf10 rfl rfl hs3_eq (.nil s3)))
  refine ⟨s3, evs, hseg, hs3_run, hs3_mem, hs3_pc, hs3_sp,
    (hs3_regs 0#5 (by decide)).trans ((hs2_regs 0#5 (by decide)).trans hs1_x0),
    (hs3_regs 1#5 (by decide)).trans ((hs2_regs 1#5 (by decide)).trans hs1_x1),
    (hs3_regs 2#5 (by decide)).trans ((hs2_regs 2#5 (by decide)).trans hs1_x2),
    (hs3_regs 3#5 (by decide)).trans ((hs2_regs 3#5 (by decide)).trans hs1_x3),
    (hs3_regs 4#5 (by decide)).trans ((hs2_regs 4#5 (by decide)).trans hs1_x4),
    hs3_x5, ?_, rfl, ?_⟩
  · simp only [evs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hev8_acc]; simp [hmk, iwsrMkEv, Lantern.ARM64.lantern_is_within_slot_range.mkEv, ci9, ci10, dataAccesses]
  · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> rw [hmk]
    · exact ⟨hsp0, rfl⟩
    · exact ⟨hs1_sp, rfl⟩
    · exact ⟨hs2_sp, rfl⟩

private theorem iwsr_withDisp2_exec (e : Contract.Env) (m : Lantern.Reference.Memory) (a : IsWithinSlotRange.Args)
    (endSat : Nat) (hendSat : endSat < 2 ^ 64) (s0 : Arm64.State)
    (hprog : e.prog = Arm64.Program.ofWords e.base c1Words.toList)
    (hmk : e.mkEvent = iwsrMkEv)
    (hload : e.prog.CodeLoaded e.state.mem)
    (hstore_fit : Fits a.store STORE_FIXED)
    (hadm : Admissible (IsWithinSlotRange.argsList a) (IsWithinSlotRange.spec.stackBound .arm64 m a)
      (IsWithinSlotRange.spec.readable m a) (IsWithinSlotRange.spec.writable m a) e m)
    (hrun0 : s0.status = .Running) (hmem0 : s0.mem = e.state.mem)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (4 * 25)) (hsp0 : s0.sp = e.state.sp)
    (hx0 : s0.readReg64 (.gpr 0#5) = addr a.store)
    (hx3 : s0.readReg64 (.gpr 3#5) = addr a.current_time_ms)
    (hx4 : s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 endSat) :
    ∃ sOut evs,
      DSeg e.prog e.mkEvent s0 sOut evs ∧
      sOut.status = .Running ∧ sOut.mem = e.state.mem ∧
      sOut.pc = e.base + BitVec.ofNat 64 (4 * 28) ∧ sOut.sp = e.state.sp ∧
      sOut.readReg64 (.gpr 3#5) = addr a.current_time_ms ∧
      sOut.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satWithDisp endSat (disparity m a.store)) ∧
      evs.flatMap Event.accesses = [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ∧
      evs.length = 3 ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  have hdisp_fit : Fits (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by
    change a.store + 2224 ≤ 2 ^ 64 at hstore_fit; change a.store + 640 + 8 ≤ 2 ^ 64; omega
  have hadd_disp : addr a.store + 0x280#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := by
    change addr a.store + 0x280#64 = addr (a.store + 640)
    exact addr_add_nat a.store 640 (by change a.store + 640 + 8 ≤ 2 ^ 64 at hdisp_fit; omega)
  have hcanR_disp : e.state.mem.canRead (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) 8 = true :=
    canRead_store_field hadm hstore_fit (by change 640 + 8 ≤ 2224; omega)
  have hfetch_k : ∀ (st : Arm64.State) (k : Fin c1Words.size),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem st.mem st.pc = Arm64.decode c1Words[k.val] := by
    intro st k hm hpc; rw [hprog, hpc, hm]; exact fetch_word_at e.base c1Words e.state.mem (hprog ▸ hload) k
  -- Step 25: ldr x16, [x0, #0x280]
  have hf25 : e.prog.fetchMem s0.mem s0.pc = some ci25 := by
    rw [← cdec25]; exact hfetch_k s0 ⟨25, by rw [c1Words_size]; decide⟩ hmem0 hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst ci25 s0 := ⟨_, rfl⟩
  have hst25 := cstep_ldr e.prog ci25 s0 16#5 0#5 0x280#64 (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY))
    rfl (by decide) (by rw [hx0, hadd_disp]) (by rw [hmem0]; exact hcanR_disp)
  rw [← hs1_eq] at hst25
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_x16_0, hs1_regs⟩ := hst25
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem0]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 26) := by
    rw [hs1_pc0, hpc0, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs1_regs 3#5 (by decide), hx3]
  have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 endSat := by rw [hs1_regs 4#5 (by decide), hx4]
  have hs1_x16 : s1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (disparity m a.store) := by
    rw [hs1_x16_0, hmem0]
    exact read64_eq_ofNat_u64At e.state.mem m hadm.memory (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)
  have hev25_acc : (e.mkEvent ci25 s0).accesses =
      [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] := by
    rw [hmk]; simp [iwsrMkEv, Lantern.ARM64.lantern_is_within_slot_range.mkEv, ci25, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hx0, hadd_disp]
  -- Step 26: adds x4, x4, x16
  have hf26 : e.prog.fetchMem s1.mem s1.pc = some ci26 := by
    rw [← cdec26]; exact hfetch_k s1 ⟨26, by rw [c1Words_size]; decide⟩ hs1_mem hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst ci26 s1 := ⟨_, rfl⟩
  have hst26 := cstep_adds e.prog 4#5 4#5 16#5 (by decide) s1; dsimp only [ci26] at hs2_eq; rw [← hs2_eq] at hst26
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x4_0, hs2_c0, hs2_regs⟩ := hst26
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 27) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hdisp_lt : disparity m a.store < 2 ^ 64 := IsWithinSlotRange.u64At_lt m _
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (endSat + disparity m a.store) := by
    rw [hs2_x4_0, hs1_x4, hs1_x16, ← BitVec.ofNat_add]
  have hs2_c : s2.pstate.c = decide (2 ^ 64 ≤ endSat + disparity m a.store) := by
    rw [hs2_c0, hs1_x4, hs1_x16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hendSat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdisp_lt]
  -- Step 27: csinv x4, x4, xzr, lo
  have hf27 : e.prog.fetchMem s2.mem s2.pc = some ci27 := by
    rw [← cdec27]; exact hfetch_k s2 ⟨27, by rw [c1Words_size]; decide⟩ hs2_mem hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst ci27 s2 := ⟨_, rfl⟩
  have hst27 := cstep_csinv_cc e.prog 4#5 (by decide) s2; dsimp only [ci27] at hs3_eq; rw [← hs3_eq] at hst27
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x4_0, hs3_regs⟩ := hst27
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 28) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satWithDisp endSat (disparity m a.store)) := by
    rw [hs3_x4_0, hs2_c]
    by_cases hov : 2 ^ 64 ≤ endSat + disparity m a.store
    · have hs : satWithDisp endSat (disparity m a.store) = 2 ^ 64 - 1 := by unfold satWithDisp; omega
      simp [hov, hs]
    · have hs : satWithDisp endSat (disparity m a.store) = endSat + disparity m a.store := by
        unfold satWithDisp; omega
      simp [hov, hs, hs2_x4]
  let evs := [e.mkEvent ci25 s0, e.mkEvent ci26 s1, e.mkEvent ci27 s2]
  have hseg : DSeg e.prog e.mkEvent s0 s3 evs :=
    .step hrun0 hf25 rfl rfl hs1_eq (.step hs1_run hf26 rfl rfl hs2_eq (.step hs2_run hf27 rfl rfl hs3_eq (.nil s3)))
  refine ⟨s3, evs, hseg, hs3_run, hs3_mem, hs3_pc, hs3_sp,
    (hs3_regs 3#5 (by decide)).trans ((hs2_regs 3#5 (by decide)).trans hs1_x3),
    hs3_x4, ?_, rfl, ?_⟩
  · simp only [evs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hev25_acc]; simp [hmk, iwsrMkEv, Lantern.ARM64.lantern_is_within_slot_range.mkEv, ci26, ci27, dataAccesses]
  · intro ev hev; simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> rw [hmk]
    · exact ⟨hsp0, rfl⟩
    · exact ⟨hs1_sp, rfl⟩
    · exact ⟨hs2_sp, rfl⟩

private theorem iwsr_ret_exec (e : Contract.Env)
    (retVal : BitVec 16) (wMov wRet : Nat)
    (hw : (retVal = 1#16 ∧ wMov = 30 ∧ wRet = 31) ∨ (retVal = 0#16 ∧ wMov = 32 ∧ wRet = 33))
    (s0 : Arm64.State)
    (hprog : e.prog = Arm64.Program.ofWords e.base c1Words.toList)
    (hmk : e.mkEvent = iwsrMkEv)
    (hload : e.prog.CodeLoaded e.state.mem)
    (hrun0 : s0.status = .Running) (hmem0 : s0.mem = e.state.mem)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (4 * wMov)) (hsp0 : s0.sp = e.state.sp) :
    ∃ f evs,
      NoCallWalk e.prog e.mkEvent s0 f evs ∧
      f.mem = e.state.mem ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  have hfetch_k : ∀ (st : Arm64.State) (k : Fin c1Words.size),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem st.mem st.pc = Arm64.decode c1Words[k.val] := by
    intro st k hm hpc; rw [hprog, hpc, hm]; exact fetch_word_at e.base c1Words e.state.mem (hprog ▸ hload) k
  let insM : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) retVal 0
  let insR : Arm64.Instr := .ret (.gpr 30#5)
  have hw_lt : wMov < c1Words.size ∧ wRet < c1Words.size := by
    rcases hw with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rw [c1Words_size] <;> decide
  have hdecM : Arm64.decode (c1Words[wMov]'hw_lt.1) = some insM := by
    rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact cdec30; exact cdec32
  have hdecR : Arm64.decode (c1Words[wRet]'hw_lt.2) = some insR := by
    rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact cdec31; exact cdec33
  have hfM : e.prog.fetchMem s0.mem s0.pc = some insM := by
    rw [← hdecM]; exact hfetch_k s0 ⟨wMov, hw_lt.1⟩ hmem0 hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst insM s0 := ⟨_, rfl⟩
  have hstM := step_movz e.prog 0#5 (by decide) retVal s0; dsimp only [insM] at hs1_eq; rw [← hs1_eq] at hstM
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, _, _⟩ := hstM
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem0]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * wRet) := by
    rw [hs1_pc0, hpc0, BitVec.add_assoc]
    rcases hw with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact congrArg (e.base + ·) (by decide)
  have hfR : e.prog.fetchMem s1.mem s1.pc = some insR := by
    rw [← hdecR]; exact hfetch_k s1 ⟨wRet, hw_lt.2⟩ hs1_mem hs1_pc
  obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst insR s1 := ⟨_, rfl⟩
  have hstR := step_ret e.prog s1; dsimp only [insR] at hf_eq; rw [← hf_eq] at hstR
  obtain ⟨_, hf_mem, hf_run0, _, _⟩ := hstR
  have hf_run : (e.prog.evalInst insR s1).status = .Running := by rw [← hf_eq, hf_run0, hs1_run]
  refine ⟨f, [e.mkEvent insM s0, e.mkEvent insR s1],
    ncwalk_flat_step_eq hrun0 hfM rfl rfl hs1_eq (hf_eq ▸ .last hs1_run hfR rfl rfl rfl hf_run),
    by rw [hf_mem, hs1_mem], ?_, rfl, ?_⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [hmk]; simp [iwsrMkEv, Lantern.ARM64.lantern_is_within_slot_range.mkEv, insM, insR, dataAccesses]
  · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> rw [hmk]
    · exact ⟨hsp0, rfl⟩
    · exact ⟨hs1_sp, rfl⟩

private theorem iwsr_trace_info (e : Contract.Env) (m : Lantern.Reference.Memory) (a : IsWithinSlotRange.Args)
    (hprog : e.prog = Arm64.Program.ofWords e.base c1Words.toList)
    (hmk : e.mkEvent = iwsrMkEv)
    (heoff : e.entryOffset = 0)
    (hent : IsWithinSlotRange.spec.entry m a)
    (hadm : Admissible (IsWithinSlotRange.argsList a) (IsWithinSlotRange.spec.stackBound .arm64 m a)
      (IsWithinSlotRange.spec.readable m a) (IsWithinSlotRange.spec.writable m a) e m) :
    ∃ f evs,
      NoCallWalk e.prog e.mkEvent e.state f evs ∧
      f.mem = e.state.mem ∧
      evs.flatMap Event.accesses = iwsrReads (addr a.store) m a.store a.slot a.slot_range a.current_time_ms ∧
      evs.length = iwsrSteps m a.store a.slot a.slot_range a.current_time_ms ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  have hent0 := hent
  obtain ⟨_, hstore_fit, hslot_lt, hrange_lt, hcur_lt, _, _⟩ := hent
  have hload := hadm.loaded
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by simpa [heoff] using hadm.pc
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.store := by
    simpa [IsWithinSlotRange.argsList, argReg] using hadm.argRegs 0 (by simp [IsWithinSlotRange.argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.slot := by
    simpa [IsWithinSlotRange.argsList, argReg] using hadm.argRegs 1 (by simp [IsWithinSlotRange.argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.slot_range := by
    simpa [IsWithinSlotRange.argsList, argReg] using hadm.argRegs 2 (by simp [IsWithinSlotRange.argsList])
  have hx3 : e.state.readReg64 (.gpr 3#5) = addr a.current_time_ms := by
    simpa [IsWithinSlotRange.argsList, argReg] using hadm.argRegs 3 (by simp [IsWithinSlotRange.argsList])
  have hfetch_k : ∀ (st : Arm64.State) (k : Fin c1Words.size),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem st.mem st.pc = Arm64.decode c1Words[k.val] := by
    intro st k hm hpc; rw [hprog, hpc, hm]; exact fetch_word_at e.base c1Words e.state.mem (hprog ▸ hload) k
  obtain ⟨s1, evs1, hseg1, hs1_run, hs1_mem, hs1_pc, hs1_sp, hs1_x0, hs1_x1, hs1_x2, hs1_x3, hs1_x4,
      hevs1_acc, hevs1_len, hevs1_ev⟩ :=
    iwsr_slotTime_exec e m a 0 (Or.inl rfl) 1#5 rfl a.slot hslot_lt e.state
      hprog hmk hload hstore_fit hadm hadm.running rfl hpc0 rfl hx0 hx1 hx1 hx2 hx3
  obtain ⟨s2, evs2, hseg2, hs2_run, hs2_mem, hs2_pc, hs2_sp, hs2_x0, hs2_x1, hs2_x2, hs2_x3, hs2_x4, hs2_x5,
      hevs2_acc, hevs2_len, hevs2_ev⟩ :=
    iwsr_withDisp1_exec e m a s1 hprog hmk hload hent0 hadm hs1_run hs1_mem hs1_pc hs1_sp hs1_x0 hs1_x1 hs1_x2 hs1_x3 hs1_x4
  have hseg_s2 := dseg_append hseg1 hseg2
  -- Step 11: cmp x5, x4
  have hf11 : e.prog.fetchMem s2.mem s2.pc = some ci11 := by
    rw [← cdec11]; exact hfetch_k s2 ⟨11, by rw [c1Words_size]; decide⟩ hs2_mem hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst ci11 s2 := ⟨_, rfl⟩
  have hst11 := cstep_cmp e.prog 5#5 4#5 s2; dsimp only [ci11] at hs3_eq; rw [← hs3_eq] at hst11
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_c0, hs3_regs⟩ := hst11
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.store := by rw [hs3_regs 0#5, hs2_x0]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs3_regs 1#5, hs2_x1]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs3_regs 2#5, hs2_x2]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs3_regs 3#5, hs2_x3]
  have hclk_lt : a.current_time_ms + disparity m a.store < 2 ^ 64 - 1 := hent0.2.2.2.2.2.2
  have hs3_c : s3.pstate.c =
      decide (satSlotTime m a.store a.slot ≤ a.current_time_ms + disparity m a.store) := by
    rw [hs3_c0, hs2_x4, hs2_x5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (satSlotTime_lt m a.store a.slot),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hev11_acc : (e.mkEvent ci11 s2).accesses = [] := by rw [hmk]; rfl
  -- Step 12: b.lo +0x50 (to 32)
  have hf12 : e.prog.fetchMem s3.mem s3.pc = some ci12 := by
    rw [← cdec12]; exact hfetch_k s3 ⟨12, by rw [c1Words_size]; decide⟩ hs3_mem hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst ci12 s3 := ⟨_, rfl⟩
  have hst12 := step_bCond_cc e.prog 0x50#64 s3; dsimp only [ci12] at hs4_eq; rw [← hs4_eq] at hst12
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs⟩ := hst12
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.store := by rw [hs4_regs 0#5, hs3_x0]
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs4_regs 1#5, hs3_x1]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs4_regs 2#5, hs3_x2]
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs4_regs 3#5, hs3_x3]
  have hev12_acc : (e.mkEvent ci12 s3).accesses = [] := by rw [hmk]; rfl
  have hseg_s4 := dseg_append hseg_s2 (.step hs2_run hf11 rfl rfl hs3_eq (.step hs3_run hf12 rfl rfl hs4_eq (.nil s4)))
  have hs4_ev : ∀ ev ∈ (evs1 ++ evs2 ++ [e.mkEvent ci11 s2, e.mkEvent ci12 s3]), ev.low = e.state.sp ∧ ev.target = none := by
    intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h
    · rw [List.mem_append] at h; rcases h with h | h; exact hevs1_ev ev h; exact hevs2_ev ev h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rw [hmk] <;> first | exact ⟨hs2_sp, rfl⟩ | exact ⟨hs3_sp, rfl⟩
  have hr_dur : addr a.store + BitVec.ofNat 64 STORE_SLOT_DURATION_MS =
      addr (a.store + STORE_SLOT_DURATION_MS) := by
    change a.store + 2224 ≤ 2 ^ 64 at hstore_fit
    change addr a.store + BitVec.ofNat 64 416 = addr (a.store + 416)
    exact addr_add_nat a.store 416 (by omega)
  have hr_gen : addr a.store + BitVec.ofNat 64 STORE_GENESIS_TIME_MS =
      addr (a.store + STORE_GENESIS_TIME_MS) := by
    change a.store + 2224 ≤ 2 ^ 64 at hstore_fit
    change addr a.store + BitVec.ofNat 64 16 = addr (a.store + 16)
    exact addr_add_nat a.store 16 (by omega)
  have hr_disp : addr a.store + BitVec.ofNat 64 STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY =
      addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := by
    change a.store + 2224 ≤ 2 ^ 64 at hstore_fit
    change addr a.store + BitVec.ofNat 64 640 = addr (a.store + 640)
    exact addr_add_nat a.store 640 (by omega)
  by_cases hfut : a.current_time_ms + disparity m a.store <
      a.slot * slotDurationMs m a.store + genesisTimeMs m a.store
  · have hc_f : s3.pstate.c = false := by
      rw [hs3_c, decide_eq_false_iff_not]; unfold satSlotTime; omega
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 32) := by
      simp only [hs4_pc0, hc_f, Bool.not_false, ↓reduceIte, hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    obtain ⟨f, evs_ret, hdw_ret, hf_mem, hret_acc, hret_len, hret_ev⟩ :=
      iwsr_ret_exec e 0#16 32 33 (Or.inr ⟨rfl, rfl, rfl⟩) s4 hprog hmk hload hs4_run hs4_mem hs4_pc hs4_sp
    refine ⟨f, _, dseg_to_ncwalk hseg_s4 hdw_ret, hf_mem, ?_, ?_, ?_⟩
    · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hevs1_acc, hevs2_acc, hev11_acc, hev12_acc, hret_acc, iwsrReads, hfut, true_or, ↓reduceIte]
      rw [hr_dur, hr_gen, hr_disp]; by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a.store <;> simp [h1]
    · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len, hret_len, iwsrSteps, hfut, ↓reduceIte]
    · intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h; exact hs4_ev ev h; exact hret_ev ev h
  · have hge_start : a.slot * slotDurationMs m a.store + genesisTimeMs m a.store ≤
        a.current_time_ms + disparity m a.store := Nat.le_of_not_lt hfut
    have hc_t : s3.pstate.c = true := by rw [hs3_c, decide_eq_true_iff]; unfold satSlotTime; omega
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
      simp only [hs4_pc0, hc_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 13: adds x6, x1, x2
    have hf13 : e.prog.fetchMem s4.mem s4.pc = some ci13 := by
      rw [← cdec13]; exact hfetch_k s4 ⟨13, by rw [c1Words_size]; decide⟩ hs4_mem hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst ci13 s4 := ⟨_, rfl⟩
    have hst13 := cstep_adds e.prog 6#5 1#5 2#5 (by decide) s4; dsimp only [ci13] at hs5_eq; rw [← hs5_eq] at hst13
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x6_0, hs5_c0, hs5_regs⟩ := hst13
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.store := by rw [hs5_regs 0#5 (by decide), hs4_x0]
    have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs5_regs 1#5 (by decide), hs4_x1]
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs5_regs 2#5 (by decide), hs4_x2]
    have hs5_x3 : s5.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs5_regs 3#5 (by decide), hs4_x3]
    have hs5_x6 : s5.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (a.slot + a.slot_range) := by
      rw [hs5_x6_0, hs4_x1, hs4_x2]; unfold addr; rw [← BitVec.ofNat_add]
    have hs5_c : s5.pstate.c = decide (2 ^ 64 ≤ a.slot + a.slot_range) := by
      rw [hs5_c0, hs4_x1, hs4_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrange_lt]
    have hev13_acc : (e.mkEvent ci13 s4).accesses = [] := by rw [hmk]; rfl
    -- Step 14: b.hs +0x40 (to 30)
    have hf14 : e.prog.fetchMem s5.mem s5.pc = some ci14 := by
      rw [← cdec14]; exact hfetch_k s5 ⟨14, by rw [c1Words_size]; decide⟩ hs5_mem hs5_pc
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst ci14 s5 := ⟨_, rfl⟩
    have hst14 := step_bCond_cs e.prog 0x40#64 s5; dsimp only [ci14] at hs6_eq; rw [← hs6_eq] at hst14
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_regs⟩ := hst14
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
    have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
    have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.store := by rw [hs6_regs 0#5, hs5_x0]
    have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs6_regs 1#5, hs5_x1]
    have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs6_regs 2#5, hs5_x2]
    have hs6_x3 : s6.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs6_regs 3#5, hs5_x3]
    have hs6_x6 : s6.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (a.slot + a.slot_range) := by rw [hs6_regs 6#5, hs5_x6]
    have hev14_acc : (e.mkEvent ci14 s5).accesses = [] := by rw [hmk]; rfl
    have hseg_s6 := dseg_append hseg_s4 (.step hs4_run hf13 rfl rfl hs5_eq (.step hs5_run hf14 rfl rfl hs6_eq (.nil s6)))
    have hs6_ev : ∀ ev ∈ (evs1 ++ evs2 ++ [e.mkEvent ci11 s2, e.mkEvent ci12 s3] ++ [e.mkEvent ci13 s4, e.mkEvent ci14 s5]),
        ev.low = e.state.sp ∧ ev.target = none := by
      intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h
      · exact hs4_ev ev h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rw [hmk] <;> first | exact ⟨hs4_sp, rfl⟩ | exact ⟨hs5_sp, rfl⟩
    by_cases hov_sr : 2 ^ 64 ≤ a.slot + a.slot_range
    · have hc_t2 : s5.pstate.c = true := by rw [hs5_c, decide_eq_true_iff]; exact hov_sr
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 30) := by
        simp only [hs6_pc0, hc_t2, ↓reduceIte, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      obtain ⟨f, evs_ret, hdw_ret, hf_mem, hret_acc, hret_len, hret_ev⟩ :=
        iwsr_ret_exec e 1#16 30 31 (Or.inl ⟨rfl, rfl, rfl⟩) s6 hprog hmk hload hs6_run hs6_mem hs6_pc hs6_sp
      refine ⟨f, _, dseg_to_ncwalk hseg_s6 hdw_ret, hf_mem, ?_, ?_, ?_⟩
      · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hevs1_acc, hevs2_acc, hev11_acc, hev12_acc, hev13_acc, hev14_acc, hret_acc,
          iwsrReads, hfut, hov_sr, or_true, true_or, ↓reduceIte]
        rw [hr_dur, hr_gen, hr_disp]; by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a.store <;> simp [h1]
      · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len, hret_len,
          iwsrSteps, hfut, hov_sr, ↓reduceIte]
      · intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h; exact hs6_ev ev h; exact hret_ev ev h
    · have hsr_lt : a.slot + a.slot_range < 2 ^ 64 := Nat.lt_of_not_le hov_sr
      have hc_f2 : s5.pstate.c = false := by rw [hs5_c, decide_eq_false_iff_not]; exact hov_sr
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
        simp only [hs6_pc0, hc_f2, Bool.false_eq_true, ↓reduceIte, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      -- Step 15: adds x6, x6, #1
      have hf15 : e.prog.fetchMem s6.mem s6.pc = some ci15 := by
        rw [← cdec15]; exact hfetch_k s6 ⟨15, by rw [c1Words_size]; decide⟩ hs6_mem hs6_pc
      obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst ci15 s6 := ⟨_, rfl⟩
      have hst15 := step_adds_imm1_gen e.prog 6#5 6#5 (by decide) s6; dsimp only [ci15] at hs7_eq; rw [← hs7_eq] at hst15
      obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x6_0, hs7_c0, hs7_regs⟩ := hst15
      have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
      have hs7_mem : s7.mem = e.state.mem := by rw [hs7_mem0, hs6_mem]
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7_sp0, hs6_sp]
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 16) := by
        rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.store := by rw [hs7_regs 0#5 (by decide), hs6_x0]
      have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs7_regs 1#5 (by decide), hs6_x1]
      have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs7_regs 2#5 (by decide), hs6_x2]
      have hs7_x3 : s7.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs7_regs 3#5 (by decide), hs6_x3]
      have hs7_x6 : s7.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (a.slot + a.slot_range + 1) := by
        rw [hs7_x6_0, hs6_x6, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have hs7_c : s7.pstate.c = decide (2 ^ 64 ≤ a.slot + a.slot_range + 1) := by
        rw [hs7_c0, hs6_x6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsr_lt]
      have hev15_acc : (e.mkEvent ci15 s6).accesses = [] := by rw [hmk]; rfl
      -- Step 16: b.hs +0x38 (to 30)
      have hf16 : e.prog.fetchMem s7.mem s7.pc = some ci16 := by
        rw [← cdec16]; exact hfetch_k s7 ⟨16, by rw [c1Words_size]; decide⟩ hs7_mem hs7_pc
      obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst ci16 s7 := ⟨_, rfl⟩
      have hst16 := step_bCond_cs e.prog 0x38#64 s7; dsimp only [ci16] at hs8_eq; rw [← hs8_eq] at hst16
      obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_regs⟩ := hst16
      have hs8_run : s8.status = .Running := by rw [hs8_run0, hs7_run]
      have hs8_mem : s8.mem = e.state.mem := by rw [hs8_mem0, hs7_mem]
      have hs8_sp : s8.sp = e.state.sp := by rw [hs8_sp0, hs7_sp]
      have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.store := by rw [hs8_regs 0#5, hs7_x0]
      have hs8_x1 : s8.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs8_regs 1#5, hs7_x1]
      have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs8_regs 2#5, hs7_x2]
      have hs8_x3 : s8.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs8_regs 3#5, hs7_x3]
      have hs8_x6 : s8.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (a.slot + a.slot_range + 1) := by rw [hs8_regs 6#5, hs7_x6]
      have hev16_acc : (e.mkEvent ci16 s7).accesses = [] := by rw [hmk]; rfl
      have hseg_s8 := dseg_append hseg_s6 (.step hs6_run hf15 rfl rfl hs7_eq (.step hs7_run hf16 rfl rfl hs8_eq (.nil s8)))
      have hs8_ev : ∀ ev ∈ (evs1 ++ evs2 ++ [e.mkEvent ci11 s2, e.mkEvent ci12 s3] ++
          [e.mkEvent ci13 s4, e.mkEvent ci14 s5] ++ [e.mkEvent ci15 s6, e.mkEvent ci16 s7]),
          ev.low = e.state.sp ∧ ev.target = none := by
        intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h
        · exact hs6_ev ev h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> rw [hmk] <;> first | exact ⟨hs6_sp, rfl⟩ | exact ⟨hs7_sp, rfl⟩
      by_cases hov_after : 2 ^ 64 ≤ a.slot + a.slot_range + 1
      · have hc_t3 : s7.pstate.c = true := by rw [hs7_c, decide_eq_true_iff]; exact hov_after
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 30) := by
          simp only [hs8_pc0, hc_t3, ↓reduceIte, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        obtain ⟨f, evs_ret, hdw_ret, hf_mem, hret_acc, hret_len, hret_ev⟩ :=
          iwsr_ret_exec e 1#16 30 31 (Or.inl ⟨rfl, rfl, rfl⟩) s8 hprog hmk hload hs8_run hs8_mem hs8_pc hs8_sp
        refine ⟨f, _, dseg_to_ncwalk hseg_s8 hdw_ret, hf_mem, ?_, ?_, ?_⟩
        · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            hevs1_acc, hevs2_acc, hev11_acc, hev12_acc, hev13_acc, hev14_acc, hev15_acc, hev16_acc,
            hret_acc, iwsrReads, hfut, hov_sr, hov_after, or_true, ↓reduceIte]
          rw [hr_dur, hr_gen, hr_disp]; by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a.store <;> simp [h1]
        · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len, hret_len,
            iwsrSteps, hfut, hov_sr, hov_after, ↓reduceIte]
        · intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h; exact hs8_ev ev h; exact hret_ev ev h
      · have hafter_lt : a.slot + a.slot_range + 1 < 2 ^ 64 := Nat.lt_of_not_le hov_after
        have hc_f3 : s7.pstate.c = false := by rw [hs7_c, decide_eq_false_iff_not]; exact hov_after
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
          simp only [hs8_pc0, hc_f3, Bool.false_eq_true, ↓reduceIte, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        obtain ⟨s9, evs3, hseg3, hs9_run, hs9_mem, hs9_pc, hs9_sp, hs9_x0, _, _, hs9_x3, hs9_x4,
            hevs3_acc, hevs3_len, hevs3_ev⟩ :=
          iwsr_slotTime_exec e m a 17 (Or.inr rfl) 6#5 rfl (a.slot + a.slot_range + 1) hafter_lt s8
            hprog hmk hload hstore_fit hadm hs8_run hs8_mem hs8_pc hs8_sp hs8_x0 hs8_x6 hs8_x1 hs8_x2 hs8_x3
        obtain ⟨s10, evs4, hseg4, hs10_run, hs10_mem, hs10_pc, hs10_sp, hs10_x3, hs10_x4,
            hevs4_acc, hevs4_len, hevs4_ev⟩ :=
          iwsr_withDisp2_exec e m a (satSlotTime m a.store (a.slot + a.slot_range + 1))
            (satSlotTime_lt m a.store _) s9 hprog hmk hload hstore_fit hadm hs9_run hs9_mem hs9_pc hs9_sp
            hs9_x0 hs9_x3 hs9_x4
        -- Step 28: cmp x4, x3
        have hf28 : e.prog.fetchMem s10.mem s10.pc = some ci28 := by
          rw [← cdec28]; exact hfetch_k s10 ⟨28, by rw [c1Words_size]; decide⟩ hs10_mem hs10_pc
        obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = e.prog.evalInst ci28 s10 := ⟨_, rfl⟩
        have hst28 := cstep_cmp e.prog 4#5 3#5 s10; dsimp only [ci28] at hs11_eq; rw [← hs11_eq] at hst28
        obtain ⟨hs11_pc0, hs11_mem0, hs11_run0, hs11_sp0, hs11_c0, _⟩ := hst28
        have hs11_run : s11.status = .Running := by rw [hs11_run0, hs10_run]
        have hs11_mem : s11.mem = e.state.mem := by rw [hs11_mem0, hs10_mem]
        have hs11_sp : s11.sp = e.state.sp := by rw [hs11_sp0, hs10_sp]
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 29) := by
          rw [hs11_pc0, hs10_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs11_c : s11.pstate.c =
            decide (a.current_time_ms ≤ satWithDisp (satSlotTime m a.store (a.slot + a.slot_range + 1))
              (disparity m a.store)) := by
          rw [hs11_c0, hs10_x4, hs10_x3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (satWithDisp_lt _ _)]
        have hev28_acc : (e.mkEvent ci28 s10).accesses = [] := by rw [hmk]; rfl
        -- Step 29: b.lo +0xc (to 32)
        have hf29 : e.prog.fetchMem s11.mem s11.pc = some ci29 := by
          rw [← cdec29]; exact hfetch_k s11 ⟨29, by rw [c1Words_size]; decide⟩ hs11_mem hs11_pc
        obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = e.prog.evalInst ci29 s11 := ⟨_, rfl⟩
        have hst29 := step_bCond_cc e.prog 12#64 s11; dsimp only [ci29] at hs12_eq; rw [← hs12_eq] at hst29
        obtain ⟨hs12_pc0, hs12_mem0, hs12_run0, hs12_sp0, _⟩ := hst29
        have hs12_run : s12.status = .Running := by rw [hs12_run0, hs11_run]
        have hs12_mem : s12.mem = e.state.mem := by rw [hs12_mem0, hs11_mem]
        have hs12_sp : s12.sp = e.state.sp := by rw [hs12_sp0, hs11_sp]
        have hev29_acc : (e.mkEvent ci29 s11).accesses = [] := by rw [hmk]; rfl
        have hseg_tail : DSeg e.prog e.mkEvent s10 s12 [e.mkEvent ci28 s10, e.mkEvent ci29 s11] :=
          .step hs10_run hf28 rfl rfl hs11_eq (.step hs11_run hf29 rfl rfl hs12_eq (.nil s12))
        have hseg_s12 := dseg_append hseg_s8 (dseg_append (dseg_append hseg3 hseg4) hseg_tail)
        have hs12_ev : ∀ ev ∈ (evs1 ++ evs2 ++ [e.mkEvent ci11 s2, e.mkEvent ci12 s3] ++
            [e.mkEvent ci13 s4, e.mkEvent ci14 s5] ++ [e.mkEvent ci15 s6, e.mkEvent ci16 s7] ++
            (evs3 ++ evs4 ++ [e.mkEvent ci28 s10, e.mkEvent ci29 s11])),
            ev.low = e.state.sp ∧ ev.target = none := by
          intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h
          · exact hs8_ev ev h
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with (h | h) | (rfl | rfl)
            · exact hevs3_ev ev h
            · exact hevs4_ev ev h
            · rw [hmk]; exact ⟨hs10_sp, rfl⟩
            · rw [hmk]; exact ⟨hs11_sp, rfl⟩
        by_cases hpast : satWithDisp (satSlotTime m a.store (a.slot + a.slot_range + 1))
            (disparity m a.store) < a.current_time_ms
        · have hc_f4 : s11.pstate.c = false := by rw [hs11_c, decide_eq_false_iff_not]; omega
          have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 32) := by
            simp only [hs12_pc0, hc_f4, Bool.not_false, ↓reduceIte, hs11_pc, BitVec.add_assoc]
            exact congrArg (e.base + ·) (by decide)
          obtain ⟨f, evs_ret, hdw_ret, hf_mem, hret_acc, hret_len, hret_ev⟩ :=
            iwsr_ret_exec e 0#16 32 33 (Or.inr ⟨rfl, rfl, rfl⟩) s12 hprog hmk hload hs12_run hs12_mem hs12_pc hs12_sp
          refine ⟨f, _, dseg_to_ncwalk hseg_s12 hdw_ret, hf_mem, ?_, ?_, ?_⟩
          · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              hevs1_acc, hevs2_acc, hev11_acc, hev12_acc, hev13_acc, hev14_acc, hev15_acc, hev16_acc,
              hevs3_acc, hevs4_acc, hev28_acc, hev29_acc, hret_acc, iwsrReads, hfut, hov_sr, hov_after]
            by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a.store <;>
              by_cases h2 : 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a.store <;>
              simp [hr_dur, hr_gen, hr_disp, h1, h2]
          · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len,
              hevs3_len, hevs4_len, hret_len, iwsrSteps, hfut, hov_sr, hov_after, ↓reduceIte]
            omega
          · intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h; exact hs12_ev ev h; exact hret_ev ev h
        · have hc_t4 : s11.pstate.c = true := by rw [hs11_c, decide_eq_true_iff]; omega
          have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 30) := by
            simp only [hs12_pc0, hc_t4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs11_pc, BitVec.add_assoc]
            exact congrArg (e.base + ·) (by decide)
          obtain ⟨f, evs_ret, hdw_ret, hf_mem, hret_acc, hret_len, hret_ev⟩ :=
            iwsr_ret_exec e 1#16 30 31 (Or.inl ⟨rfl, rfl, rfl⟩) s12 hprog hmk hload hs12_run hs12_mem hs12_pc hs12_sp
          refine ⟨f, _, dseg_to_ncwalk hseg_s12 hdw_ret, hf_mem, ?_, ?_, ?_⟩
          · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              hevs1_acc, hevs2_acc, hev11_acc, hev12_acc, hev13_acc, hev14_acc, hev15_acc, hev16_acc,
              hevs3_acc, hevs4_acc, hev28_acc, hev29_acc, hret_acc, iwsrReads, hfut, hov_sr, hov_after]
            by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a.store <;>
              by_cases h2 : 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a.store <;>
              simp [hr_dur, hr_gen, hr_disp, h1, h2]
          · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len,
              hevs3_len, hevs4_len, hret_len, iwsrSteps, hfut, hov_sr, hov_after, ↓reduceIte]
            omega
          · intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h; exact hs12_ev ev h; exact hret_ev ev h

private theorem call_iwsr
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c1Base : BitVec 64) (slotArg : Nat) (retSite : BitVec 64)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (_hc1Name : e.calleeName c1Base = "lantern_is_within_slot_range")
    (_hc1NoStk : ∀ p, Within c1Base.toNat 136 p → ¬Contract.stack e p)
    (hstore_align : a.store % 8 = 0)
    (hstore_fit : Fits a.store STORE_FIXED)
    (hdur_nz : 0 < slotDurationMs m a.store)
    (hclk : a.current_time_ms + disparity m a.store < 2 ^ 64 - 1)
    (hslot_lt : slotArg < 2 ^ 64)
    (hcur_lt : a.current_time_ms < 2 ^ 64)
    (sCall : Arm64.State)
    (hs_run : sCall.status = .Running)
    (hs_pc : sCall.pc = c1Base)
    (hs_sp_eq : sCall.sp = e.state.sp - 96#64)
    (hs_mem_out : ∀ q, ¬Contract.stack e q → sCall.mem.read8 q = e.state.mem.read8 q)
    (hs_perm : ∀ q, sCall.mem.perm q = e.state.mem.perm q)
    (hs_lazy : ∀ q, e.state.mem.isLazyFree q = false → sCall.mem.isLazyFree q = false)
    (hc1Load : (Arm64.Program.ofWords c1Base c1Words.toList).CodeLoaded sCall.mem)
    (hs_x0 : sCall.readReg64 (.gpr 0#5) = addr a.store)
    (hs_x1 : sCall.readReg64 (.gpr 1#5) = addr slotArg)
    (hs_x2 : sCall.readReg64 (.gpr 2#5) = addr (slotsPerEpoch a.preset - 1))
    (hs_x3 : sCall.readReg64 (.gpr 3#5) = addr a.current_time_ms)
    (hs_lr : sCall.readReg64 (.gpr 30#5) = retSite) :
    ∃ fc evsC,
      NoCallWalk (Arm64.Program.ofWords c1Base c1Words.toList) iwsrMkEv sCall fc evsC ∧
      fc.status = .Running ∧
      fc.mem = sCall.mem ∧
      fc.pc = retSite ∧
      fc.sp = sCall.sp ∧
      (fc.readReg64 (argReg 0)).toNat =
        IsWithinSlotRange.expectedFlag m ⟨a.store, slotArg, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ ∧
      (∀ k, 19 ≤ k → k ≤ 29 → fc.readReg64 (argReg k) = sCall.readReg64 (argReg k)) ∧
      fc.readReg64 (argReg 18) = sCall.readReg64 (argReg 18) ∧
      evsC.flatMap Event.accesses =
        iwsrReads (addr a.store) m a.store slotArg (slotsPerEpoch a.preset - 1) a.current_time_ms ∧
      evsC.length = iwsrSteps m a.store slotArg (slotsPerEpoch a.preset - 1) a.current_time_ms ∧
      (∀ ev ∈ evsC, ev.low = sCall.sp ∧ ev.target = none) := by
  have hsb : e.stackBytes = 96 := hadm.stackBytes
  have hsp96 : 96 ≤ e.state.sp.toNat := hadm.stackRoom
  let cArgs : IsWithinSlotRange.Args :=
    ⟨a.store, slotArg, slotsPerEpoch a.preset - 1, a.current_time_ms⟩
  let eC : Contract.Env :=
    { state := sCall
      prog := Arm64.Program.ofWords c1Base c1Words.toList
      base := c1Base
      textBytes := 4 * c1Words.size
      calleeName := e.calleeName
      mkEvent := iwsrMkEv
      stackBytes := 0
      entryOffset := 0 }
  have hrange_lt : slotsPerEpoch a.preset - 1 < 2 ^ 64 := by cases a.preset <;> decide
  have hcEnt : IsWithinSlotRange.spec.entry sCall.mem.read8 cArgs := by
    have hm_read : ∀ p, Within a.store STORE_FIXED p → sCall.mem.read8 p = m p := fun p hp => by
      have hnst : ¬Contract.stack e p := fun hst => (hadm.stackApart p hst).2.1 hp
      rw [hs_mem_out p hnst]; exact hadm.memory p
    have hdur_eq : slotDurationMs sCall.mem.read8 a.store =
        slotDurationMs m a.store := by
      unfold slotDurationMs u64At
      have heq : ∀ j < 8, sCall.mem.read8 (addr (a.store + STORE_SLOT_DURATION_MS + j)) =
          m (addr (a.store + STORE_SLOT_DURATION_MS + j)) := fun j hj => by
        apply hm_read; unfold Within addr
        change a.store + 2224 ≤ 2 ^ 64 at hstore_fit
        change a.store ≤ (BitVec.ofNat 64 (a.store + 416 + j)).toNat ∧ (BitVec.ofNat 64 (a.store + 416 + j)).toNat < a.store + 2224
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hstep : ∀ w k, k + w ≤ 8 →
          (∀ j < w, sCall.mem.read8 (addr (a.store + STORE_SLOT_DURATION_MS + k + j)) =
            m (addr (a.store + STORE_SLOT_DURATION_MS + k + j))) →
          readLE sCall.mem.read8 (a.store + STORE_SLOT_DURATION_MS + k) w =
          readLE m (a.store + STORE_SLOT_DURATION_MS + k) w := by
        intro w; induction w with
        | zero => intro _ _ _; rfl
        | succ w ih =>
          intro k hk hj; unfold readLE byteAt
          have hj0 := hj 0 (by omega); simp only [Nat.add_zero] at hj0
          rw [hj0, show a.store + STORE_SLOT_DURATION_MS + k + 1 = a.store + STORE_SLOT_DURATION_MS + (k + 1) by omega,
            ih (k + 1) (by omega) (fun j hj' => by
              rw [show a.store + STORE_SLOT_DURATION_MS + (k + 1) + j = a.store + STORE_SLOT_DURATION_MS + k + (j + 1) by omega]
              exact hj (j + 1) (by omega))]
      exact hstep 8 0 (by omega) heq
    have hdisp_eq : disparity sCall.mem.read8 a.store =
        disparity m a.store := by
      unfold disparity u64At
      have heq : ∀ j < 8, sCall.mem.read8 (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + j)) =
          m (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + j)) := fun j hj => by
        apply hm_read; unfold Within addr
        change a.store + 2224 ≤ 2 ^ 64 at hstore_fit
        change a.store ≤ (BitVec.ofNat 64 (a.store + 640 + j)).toNat ∧ (BitVec.ofNat 64 (a.store + 640 + j)).toNat < a.store + 2224
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hstep : ∀ w k, k + w ≤ 8 →
          (∀ j < w, sCall.mem.read8 (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k + j)) =
            m (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k + j))) →
          readLE sCall.mem.read8 (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) w =
          readLE m (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) w := by
        intro w; induction w with
        | zero => intro _ _ _; rfl
        | succ w ih =>
          intro k hk hj; unfold readLE byteAt
          have hj0 := hj 0 (by omega); simp only [Nat.add_zero] at hj0
          rw [hj0, show a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k + 1 =
              a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + (k + 1) by omega,
            ih (k + 1) (by omega) (fun j hj' => by
              rw [show a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + (k + 1) + j =
                a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k + (j + 1) by omega]
              exact hj (j + 1) (by omega))]
      exact hstep 8 0 (by omega) heq
    refine ⟨hstore_align, hstore_fit, hslot_lt, hrange_lt, hcur_lt,
      by change 0 < slotDurationMs sCall.mem.read8 a.store; rw [hdur_eq]; exact hdur_nz,
      by change cArgs.current_time_ms + disparity sCall.mem.read8 a.store < 2 ^ 64 - 1; rw [hdisp_eq]; exact hclk⟩
  have hcAdm : Lantern.ARM64.lantern_is_within_slot_range.machine.admissible eC sCall.mem.read8 cArgs := by
    refine ⟨⟨rfl, by simp [eC, c1Words_size], rfl, rfl⟩, ?_⟩
    refine
      { loaded := hc1Load
        placed := by
          have hcl := hc1Load; rw [Arm64.Program.CodeLoaded] at hcl; exact hcl.2.1
        running := hs_run
        pc := by simpa [eC] using hs_pc
        memory := fun _ => rfl
        argCount := by simp [ARM64.lantern_is_within_slot_range.argsList, IsWithinSlotRange.argsList]
        argRegs := fun i hi => by
          simp only [IsWithinSlotRange.argsList, List.length_cons, List.length_nil] at hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
          · simpa [eC, cArgs, IsWithinSlotRange.argsList, argReg, addr] using hs_x0
          · simpa [eC, cArgs, IsWithinSlotRange.argsList, argReg, addr] using hs_x1
          · simpa [eC, cArgs, IsWithinSlotRange.argsList, argReg, addr] using hs_x2
          · simpa [eC, cArgs, IsWithinSlotRange.argsList, argReg, addr] using hs_x3
        argFit := fun x hx => by
          dsimp only [ARM64.lantern_is_within_slot_range.argsList, cArgs, IsWithinSlotRange.argsList] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · unfold Fits at hstore_fit; change a.store + 2224 ≤ 2 ^ 64 at hstore_fit; omega
          · exact hslot_lt
          · exact hrange_lt
          · exact hcur_lt
        spAligned := by
          have h16 : e.state.sp.toNat % 16 = 0 := hadm.spAligned
          have htoNat : sCall.sp.toNat = e.state.sp.toNat - 96 := by
            rw [hs_sp_eq, BitVec.toNat_sub, show (96#64 : BitVec 64).toNat = 96 from rfl]
            have := e.state.sp.isLt; omega
          change sCall.sp.toNat % 16 = 0; rw [htoNat]; omega
        stackBytes := rfl
        stackRoom := Nat.zero_le _
        stackApart := fun p hp => by
          exfalso; unfold Contract.stack at hp; dsimp only [eC] at hp; omega
        dataApart := fun p hp => by cases hp
        stackPerm := fun p hp => by
          exfalso; unfold Contract.stack at hp; dsimp only [eC] at hp; omega
        readPerm := fun p hr => by
          apply canRead_of_perm_mono hs_perm hs_lazy
          exact hadm.readPerm p hr
        writePerm := fun p hw => by cases hw }
  obtain ⟨⟨fc, runC, evsC, hwC, rfl⟩, hForallC⟩ :=
    Lantern.ARM64.lantern_is_within_slot_range.equal eC sCall.mem.read8 cArgs hcEnt hcAdm
  obtain ⟨hGC, hRetC⟩ := hForallC fc (project eC fc evsC) ⟨evsC, hwC, rfl⟩
  obtain ⟨fc0, evsC0, hwC0_nc, hfc0_mem, hevsC0_acc, hevsC0_len, hevsC0_ev⟩ :=
    iwsr_trace_info eC sCall.mem.read8 cArgs rfl rfl rfl hcEnt hcAdm.2
  have hwC0 : DWalk (Arm64.Program.ofWords c1Base c1Words.toList) iwsrMkEv 0 sCall fc0 evsC0 :=
    ncwalk_to_dwalk hwC0_nc
  obtain ⟨hfc_eq, hevs_eq⟩ := DWalk.unique hwC hwC0
  have hfc_mem : fc.mem = sCall.mem := by rw [hfc_eq]; exact hfc0_mem
  have hexp_eq : IsWithinSlotRange.expectedFlag sCall.mem.read8 cArgs =
      IsWithinSlotRange.expectedFlag m cArgs := by
    have hm_read : ∀ p, Within a.store STORE_FIXED p → sCall.mem.read8 p = m p := fun p hp => by
      have hnst : ¬Contract.stack e p := fun hst => (hadm.stackApart p hst).2.1 hp
      rw [hs_mem_out p hnst]; exact hadm.memory p
    have hu : ∀ {off : Nat}, off + 8 ≤ STORE_FIXED →
        u64At sCall.mem.read8 (a.store + off) = u64At m (a.store + off) := fun {off} hoff => by
      unfold u64At
      have heq : ∀ j < 8, sCall.mem.read8 (addr (a.store + off + j)) = m (addr (a.store + off + j)) := fun j hj => by
        apply hm_read; unfold Within addr
        change a.store + 2224 ≤ 2 ^ 64 at hstore_fit
        change off + 8 ≤ 2224 at hoff
        change a.store ≤ (BitVec.ofNat 64 (a.store + off + j)).toNat ∧ (BitVec.ofNat 64 (a.store + off + j)).toNat < a.store + 2224
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hstep : ∀ w k, k + w ≤ 8 →
          (∀ j < w, sCall.mem.read8 (addr (a.store + off + k + j)) = m (addr (a.store + off + k + j))) →
          readLE sCall.mem.read8 (a.store + off + k) w = readLE m (a.store + off + k) w := by
        intro w; induction w with
        | zero => intro _ _ _; rfl
        | succ w ih =>
          intro k hk hj; unfold readLE byteAt
          have hj0 := hj 0 (by omega); simp only [Nat.add_zero] at hj0
          rw [hj0, show a.store + off + k + 1 = a.store + off + (k + 1) by omega,
            ih (k + 1) (by omega) (fun j hj' => by
              rw [show a.store + off + (k + 1) + j = a.store + off + k + (j + 1) by omega]
              exact hj (j + 1) (by omega))]
      exact hstep 8 0 (by omega) heq
    have hdur_eq : slotDurationMs sCall.mem.read8 a.store =
        slotDurationMs m a.store := hu (by change 416 + 8 ≤ 2224; omega)
    have hgen_eq : genesisTimeMs sCall.mem.read8 a.store =
        genesisTimeMs m a.store := hu (by change 16 + 8 ≤ 2224; omega)
    have hdisp_eq : disparity sCall.mem.read8 a.store =
        disparity m a.store := hu (by change 640 + 8 ≤ 2224; omega)
    rw [IsWithinSlotRange.expectedFlag_eq sCall.mem.read8 cArgs hslot_lt hrange_lt hcur_lt,
      IsWithinSlotRange.expectedFlag_eq m cArgs hslot_lt hrange_lt hcur_lt]
    unfold IsWithinSlotRange.isWithinSlotRangeNat
    dsimp only [cArgs]; rw [show IsWithinSlotRange.slotDurationMs sCall.mem.read8 ⟨a.store, slotArg, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ = slotDurationMs sCall.mem.read8 a.store from rfl, hdur_eq,
      show IsWithinSlotRange.genesisTimeMs sCall.mem.read8 ⟨a.store, slotArg, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ = genesisTimeMs sCall.mem.read8 a.store from rfl, hgen_eq,
      show IsWithinSlotRange.disparity sCall.mem.read8 ⟨a.store, slotArg, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ = disparity sCall.mem.read8 a.store from rfl, hdisp_eq]; rfl
  have hreads_eq : iwsrReads (addr a.store) sCall.mem.read8 a.store slotArg (slotsPerEpoch a.preset - 1) a.current_time_ms =
      iwsrReads (addr a.store) m a.store slotArg (slotsPerEpoch a.preset - 1) a.current_time_ms := by
    have hm_read : ∀ p, Within a.store STORE_FIXED p → sCall.mem.read8 p = m p := fun p hp => by
      have hnst : ¬Contract.stack e p := fun hst => (hadm.stackApart p hst).2.1 hp
      rw [hs_mem_out p hnst]; exact hadm.memory p
    have hu : ∀ {off : Nat}, off + 8 ≤ STORE_FIXED →
        u64At sCall.mem.read8 (a.store + off) = u64At m (a.store + off) := fun {off} hoff => by
      unfold u64At
      have heq : ∀ j < 8, sCall.mem.read8 (addr (a.store + off + j)) = m (addr (a.store + off + j)) := fun j hj => by
        apply hm_read; unfold Within addr
        change a.store + 2224 ≤ 2 ^ 64 at hstore_fit
        change off + 8 ≤ 2224 at hoff
        change a.store ≤ (BitVec.ofNat 64 (a.store + off + j)).toNat ∧ (BitVec.ofNat 64 (a.store + off + j)).toNat < a.store + 2224
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hstep : ∀ w k, k + w ≤ 8 →
          (∀ j < w, sCall.mem.read8 (addr (a.store + off + k + j)) = m (addr (a.store + off + k + j))) →
          readLE sCall.mem.read8 (a.store + off + k) w = readLE m (a.store + off + k) w := by
        intro w; induction w with
        | zero => intro _ _ _; rfl
        | succ w ih =>
          intro k hk hj; unfold readLE byteAt
          have hj0 := hj 0 (by omega); simp only [Nat.add_zero] at hj0
          rw [hj0, show a.store + off + k + 1 = a.store + off + (k + 1) by omega,
            ih (k + 1) (by omega) (fun j hj' => by
              rw [show a.store + off + (k + 1) + j = a.store + off + k + (j + 1) by omega]
              exact hj (j + 1) (by omega))]
      exact hstep 8 0 (by omega) heq
    have hdur_eq : slotDurationMs sCall.mem.read8 a.store =
        slotDurationMs m a.store := hu (by change 416 + 8 ≤ 2224; omega)
    have hgen_eq : genesisTimeMs sCall.mem.read8 a.store =
        genesisTimeMs m a.store := hu (by change 16 + 8 ≤ 2224; omega)
    have hdisp_eq : disparity sCall.mem.read8 a.store =
        disparity m a.store := hu (by change 640 + 8 ≤ 2224; omega)
    unfold iwsrReads; simp only [hdur_eq, hgen_eq, hdisp_eq]
  have hsteps_eq : iwsrSteps sCall.mem.read8 a.store slotArg (slotsPerEpoch a.preset - 1) a.current_time_ms =
      iwsrSteps m a.store slotArg (slotsPerEpoch a.preset - 1) a.current_time_ms := by
    have hm_read : ∀ p, Within a.store STORE_FIXED p → sCall.mem.read8 p = m p := fun p hp => by
      have hnst : ¬Contract.stack e p := fun hst => (hadm.stackApart p hst).2.1 hp
      rw [hs_mem_out p hnst]; exact hadm.memory p
    have hu : ∀ {off : Nat}, off + 8 ≤ STORE_FIXED →
        u64At sCall.mem.read8 (a.store + off) = u64At m (a.store + off) := fun {off} hoff => by
      unfold u64At
      have heq : ∀ j < 8, sCall.mem.read8 (addr (a.store + off + j)) = m (addr (a.store + off + j)) := fun j hj => by
        apply hm_read; unfold Within addr
        change a.store + 2224 ≤ 2 ^ 64 at hstore_fit
        change off + 8 ≤ 2224 at hoff
        change a.store ≤ (BitVec.ofNat 64 (a.store + off + j)).toNat ∧ (BitVec.ofNat 64 (a.store + off + j)).toNat < a.store + 2224
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hstep : ∀ w k, k + w ≤ 8 →
          (∀ j < w, sCall.mem.read8 (addr (a.store + off + k + j)) = m (addr (a.store + off + k + j))) →
          readLE sCall.mem.read8 (a.store + off + k) w = readLE m (a.store + off + k) w := by
        intro w; induction w with
        | zero => intro _ _ _; rfl
        | succ w ih =>
          intro k hk hj; unfold readLE byteAt
          have hj0 := hj 0 (by omega); simp only [Nat.add_zero] at hj0
          rw [hj0, show a.store + off + k + 1 = a.store + off + (k + 1) by omega,
            ih (k + 1) (by omega) (fun j hj' => by
              rw [show a.store + off + (k + 1) + j = a.store + off + k + (j + 1) by omega]
              exact hj (j + 1) (by omega))]
      exact hstep 8 0 (by omega) heq
    have hdur_eq : slotDurationMs sCall.mem.read8 a.store =
        slotDurationMs m a.store := hu (by change 416 + 8 ≤ 2224; omega)
    have hgen_eq : genesisTimeMs sCall.mem.read8 a.store =
        genesisTimeMs m a.store := hu (by change 16 + 8 ≤ 2224; omega)
    have hdisp_eq : disparity sCall.mem.read8 a.store =
        disparity m a.store := hu (by change 640 + 8 ≤ 2224; omega)
    unfold iwsrSteps; simp only [hdur_eq, hgen_eq, hdisp_eq]
  refine ⟨fc, evsC, hfc_eq ▸ hevs_eq ▸ hwC0_nc, hwC.alive, hfc_mem, ?_, ?_, ?_, hRetC.2.2.1, hRetC.2.2.2, ?_, ?_, ?_⟩
  · simpa [Contract.ret, eC, hs_lr, argReg] using hRetC.1
  · exact hRetC.2.1
  · have := hGC.result.2; simp only [project] at this; rw [this, hexp_eq]
  · rw [hevs_eq, hevsC0_acc, hreads_eq]
  · rw [hevs_eq, hevsC0_len, hsteps_eq]
  · rw [hevs_eq]; exact hevsC0_ev
/-! ### Caller Instructions & Decodes (`lantern_is_current_or_previous_epoch`) -/

private def i0  : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffa0#64)
private def i1  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2  : Arm64.Instr := .stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)
private def i3  : Arm64.Instr := .stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)
private def i4  : Arm64.Instr := .stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64)
private def i5  : Arm64.Instr := .stp .W64 (.gpr 25#5) (.gpr 26#5) (.Offset .sp 0x40#64)
private def i6  : Arm64.Instr := .stp .W64 (.gpr 27#5) (.gpr 28#5) (.Offset .sp 0x50#64)
private def i7  : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0
private def i8  : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0
private def i9  : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 2#5) .LSL 0
private def i10 (p : Preset) : Arm64.Instr :=
  .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 20#5) (64 - log2SlotsPerEpoch p) 63
private def i11 : Arm64.Instr := .cbz .W64 true (.gpr 9#5) 0x18#64
private def i12 (p : Preset) : Arm64.Instr :=
  .bitfield .W64 .UBFM (.gpr 1#5) (.gpr 20#5) (64 - log2SlotsPerEpoch p) (63 - log2SlotsPerEpoch p)
private def i13 (p : Preset) : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 2#5) (BitVec.ofNat 16 (slotsPerEpoch p - 1)) 0
private def i14 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 21#5) .LSL 0
private def i16 : Arm64.Instr := .cbz .W64 true (.gpr 0#5) 0x30#64
private def i17 : Arm64.Instr := .addSubImm .W64 .ADDS (.gpr 9#5) (.gpr 20#5) 1#12 false
private def i18 : Arm64.Instr := .bCond .CS 0x24#64
private def i19 (p : Preset) : Arm64.Instr :=
  .bitfield .W64 .UBFM (.gpr 10#5) (.gpr 9#5) (64 - log2SlotsPerEpoch p) 63
private def i20 : Arm64.Instr := .cbz .W64 true (.gpr 10#5) 0x1c#64
private def i21 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0
private def i22 (p : Preset) : Arm64.Instr :=
  .bitfield .W64 .UBFM (.gpr 1#5) (.gpr 9#5) (64 - log2SlotsPerEpoch p) (63 - log2SlotsPerEpoch p)
private def i23 (p : Preset) : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 2#5) (BitVec.ofNat 16 (slotsPerEpoch p - 1)) 0
private def i24 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 21#5) .LSL 0
private def i26 : Arm64.Instr := .b 8#64
private def i27 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i28 : Arm64.Instr := .ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset .sp 0x50#64)
private def i29 : Arm64.Instr := .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 0x40#64)
private def i30 : Arm64.Instr := .ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64)
private def i31 : Arm64.Instr := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)
private def i32 : Arm64.Instr := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)
private def i33 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x60#64)
private def i34 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_common (p : Preset) (base c1Base : BitVec 64) :
    Arm64.decode ((linkedArr p base c1Base)[0]'(by rw [linkedArr_size]; decide)) = some i0 ∧
    Arm64.decode ((linkedArr p base c1Base)[1]'(by rw [linkedArr_size]; decide)) = some i1 ∧
    Arm64.decode ((linkedArr p base c1Base)[2]'(by rw [linkedArr_size]; decide)) = some i2 ∧
    Arm64.decode ((linkedArr p base c1Base)[3]'(by rw [linkedArr_size]; decide)) = some i3 ∧
    Arm64.decode ((linkedArr p base c1Base)[4]'(by rw [linkedArr_size]; decide)) = some i4 ∧
    Arm64.decode ((linkedArr p base c1Base)[5]'(by rw [linkedArr_size]; decide)) = some i5 ∧
    Arm64.decode ((linkedArr p base c1Base)[6]'(by rw [linkedArr_size]; decide)) = some i6 ∧
    Arm64.decode ((linkedArr p base c1Base)[7]'(by rw [linkedArr_size]; decide)) = some i7 ∧
    Arm64.decode ((linkedArr p base c1Base)[8]'(by rw [linkedArr_size]; decide)) = some i8 ∧
    Arm64.decode ((linkedArr p base c1Base)[9]'(by rw [linkedArr_size]; decide)) = some i9 ∧
    Arm64.decode ((linkedArr p base c1Base)[10]'(by rw [linkedArr_size]; decide)) = some (i10 p) ∧
    Arm64.decode ((linkedArr p base c1Base)[11]'(by rw [linkedArr_size]; decide)) = some i11 ∧
    Arm64.decode ((linkedArr p base c1Base)[12]'(by rw [linkedArr_size]; decide)) = some (i12 p) ∧
    Arm64.decode ((linkedArr p base c1Base)[13]'(by rw [linkedArr_size]; decide)) = some (i13 p) ∧
    Arm64.decode ((linkedArr p base c1Base)[14]'(by rw [linkedArr_size]; decide)) = some i14 ∧
    Arm64.decode ((linkedArr p base c1Base)[16]'(by rw [linkedArr_size]; decide)) = some i16 ∧
    Arm64.decode ((linkedArr p base c1Base)[17]'(by rw [linkedArr_size]; decide)) = some i17 ∧
    Arm64.decode ((linkedArr p base c1Base)[18]'(by rw [linkedArr_size]; decide)) = some i18 ∧
    Arm64.decode ((linkedArr p base c1Base)[19]'(by rw [linkedArr_size]; decide)) = some (i19 p) ∧
    Arm64.decode ((linkedArr p base c1Base)[20]'(by rw [linkedArr_size]; decide)) = some i20 ∧
    Arm64.decode ((linkedArr p base c1Base)[21]'(by rw [linkedArr_size]; decide)) = some i21 ∧
    Arm64.decode ((linkedArr p base c1Base)[22]'(by rw [linkedArr_size]; decide)) = some (i22 p) ∧
    Arm64.decode ((linkedArr p base c1Base)[23]'(by rw [linkedArr_size]; decide)) = some (i23 p) ∧
    Arm64.decode ((linkedArr p base c1Base)[24]'(by rw [linkedArr_size]; decide)) = some i24 ∧
    Arm64.decode ((linkedArr p base c1Base)[26]'(by rw [linkedArr_size]; decide)) = some i26 ∧
    Arm64.decode ((linkedArr p base c1Base)[27]'(by rw [linkedArr_size]; decide)) = some i27 ∧
    Arm64.decode ((linkedArr p base c1Base)[28]'(by rw [linkedArr_size]; decide)) = some i28 ∧
    Arm64.decode ((linkedArr p base c1Base)[29]'(by rw [linkedArr_size]; decide)) = some i29 ∧
    Arm64.decode ((linkedArr p base c1Base)[30]'(by rw [linkedArr_size]; decide)) = some i30 ∧
    Arm64.decode ((linkedArr p base c1Base)[31]'(by rw [linkedArr_size]; decide)) = some i31 ∧
    Arm64.decode ((linkedArr p base c1Base)[32]'(by rw [linkedArr_size]; decide)) = some i32 ∧
    Arm64.decode ((linkedArr p base c1Base)[33]'(by rw [linkedArr_size]; decide)) = some i33 ∧
    Arm64.decode ((linkedArr p base c1Base)[34]'(by rw [linkedArr_size]; decide)) = some i34 := by
  have hget : ∀ (k : Nat) (hk : k < 35) (h15 : k ≠ 15) (h25 : k ≠ 25),
      (linkedArr p base c1Base)[k]'(by rw [linkedArr_size]; exact hk) =
        (presetArr p)[k]'(by rw [presetArr_size]; exact hk) := by
    intro k hk h15 h25
    unfold linkedArr
    have hsz0 : (presetArr p).size = 35 := presetArr_size p
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds (by rw [Array.size_setIfInBounds, hsz0]; omega)]
    simp only [h25.symm, ↓reduceIte]
    rw [Array.getElem_setIfInBounds (by rw [hsz0]; omega)]
    simp only [h15.symm, ↓reduceIte]
  have hp0 : ∀ (k : Nat) (hk : k < 35) (h15 : k ≠ 15) (h25 : k ≠ 25) (ins : Arm64.Instr),
      Arm64.decode ((presetArr p)[k]'(by rw [presetArr_size]; exact hk)) = some ins →
      Arm64.decode ((linkedArr p base c1Base)[k]'(by rw [linkedArr_size]; exact hk)) = some ins := by
    intro k hk h15 h25 ins h
    rw [hget k hk h15 h25]; exact h
  cases p <;> refine ⟨hp0 0 (by decide) (by decide) (by decide) _ (by decide),
    hp0 1 (by decide) (by decide) (by decide) _ (by decide),
    hp0 2 (by decide) (by decide) (by decide) _ (by decide),
    hp0 3 (by decide) (by decide) (by decide) _ (by decide),
    hp0 4 (by decide) (by decide) (by decide) _ (by decide),
    hp0 5 (by decide) (by decide) (by decide) _ (by decide),
    hp0 6 (by decide) (by decide) (by decide) _ (by decide),
    hp0 7 (by decide) (by decide) (by decide) _ (by decide),
    hp0 8 (by decide) (by decide) (by decide) _ (by decide),
    hp0 9 (by decide) (by decide) (by decide) _ (by decide),
    hp0 10 (by decide) (by decide) (by decide) _ (by decide),
    hp0 11 (by decide) (by decide) (by decide) _ (by decide),
    hp0 12 (by decide) (by decide) (by decide) _ (by decide),
    hp0 13 (by decide) (by decide) (by decide) _ (by decide),
    hp0 14 (by decide) (by decide) (by decide) _ (by decide),
    hp0 16 (by decide) (by decide) (by decide) _ (by decide),
    hp0 17 (by decide) (by decide) (by decide) _ (by decide),
    hp0 18 (by decide) (by decide) (by decide) _ (by decide),
    hp0 19 (by decide) (by decide) (by decide) _ (by decide),
    hp0 20 (by decide) (by decide) (by decide) _ (by decide),
    hp0 21 (by decide) (by decide) (by decide) _ (by decide),
    hp0 22 (by decide) (by decide) (by decide) _ (by decide),
    hp0 23 (by decide) (by decide) (by decide) _ (by decide),
    hp0 24 (by decide) (by decide) (by decide) _ (by decide),
    hp0 26 (by decide) (by decide) (by decide) _ (by decide),
    hp0 27 (by decide) (by decide) (by decide) _ (by decide),
    hp0 28 (by decide) (by decide) (by decide) _ (by decide),
    hp0 29 (by decide) (by decide) (by decide) _ (by decide),
    hp0 30 (by decide) (by decide) (by decide) _ (by decide),
    hp0 31 (by decide) (by decide) (by decide) _ (by decide),
    hp0 32 (by decide) (by decide) (by decide) _ (by decide),
    hp0 33 (by decide) (by decide) (by decide) _ (by decide),
    hp0 34 (by decide) (by decide) (by decide) _ (by decide)⟩

private theorem dec_bl15 (p : Preset) (base c1Base : BitVec 64) :
    Arm64.decode ((linkedArr p base c1Base)[15]'(by rw [linkedArr_size]; decide)) =
      some (.bl (((callImm (base + 60#64) c1Base).signExtend 64) <<< 2)) := by
  have h1 : (linkedArr p base c1Base)[15]'(by rw [linkedArr_size]; decide) =
      blWord (callImm (base + 60#64) c1Base) := by
    cases p <;> rfl
  rw [h1]; exact decode_blWord _

private theorem dec_bl25 (p : Preset) (base c1Base : BitVec 64) :
    Arm64.decode ((linkedArr p base c1Base)[25]'(by rw [linkedArr_size]; decide)) =
      some (.bl (((callImm (base + 100#64) c1Base).signExtend 64) <<< 2)) := by
  have h1 : (linkedArr p base c1Base)[25]'(by rw [linkedArr_size]; decide) =
      blWord (callImm (base + 100#64) c1Base) := by
    cases p <;> rfl
  rw [h1]; exact decode_blWord _

private theorem bv_sub_off_le_96 (sp : BitVec 64) (off : Nat) (hsp : 96 ≤ sp.toNat) (hoff : off ≤ 96) :
    (sp - (sp - BitVec.ofNat 64 off)).toNat ≤ 96 := by
  have h1 : (sp - BitVec.ofNat 64 off).toNat = sp.toNat - off := bv_sub_toNat sp off (by omega)
  have hle : sp - BitVec.ofNat 64 off ≤ sp := by rw [BitVec.le_def, h1]; omega
  rw [BitVec.toNat_sub_of_le hle, h1]; omega

private theorem stack_dataBytes_nil (e : Contract.Env) (write : Bool) (evs : List Event)
    (h : ∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, Contract.stack e p) :
    dataBytes e write evs = [] := by
  unfold dataBytes
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_flatMap, List.mem_filter] at hp
  obtain ⟨acc, ⟨⟨ev, hev, hacc⟩, _⟩, hpa⟩ := hp
  have hst : Contract.stack e p := h ev hev acc hacc p hpa
  simp [hst]

private theorem dataBytes_append (e : Contract.Env) (write : Bool) (evs1 evs2 : List Event) :
    dataBytes e write (evs1 ++ evs2) = dataBytes e write evs1 ++ dataBytes e write evs2 := by
  simp only [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Contract.Env) (evs1 evs2 : List Event) :
    calls e (evs1 ++ evs2) = calls e evs1 ++ calls e evs2 := by
  simp only [calls, List.filterMap_append]

private theorem dataAccess_addresses_within_8 (base : BitVec 64) (p : BitVec 64)
    (hp : p ∈ (DataAccess.mk write base 8).addresses) :
    ∃ j < 8, p = base + BitVec.ofNat 64 j := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  exact ⟨j, hj, rfl⟩

/-! ### Expected Trace Quantities & Caller Modules -/

private def expectedReads (storeAddr : BitVec 64) (m : Lantern.Reference.Memory) (a : Args) :
    List DataAccess :=
  let S := slotsPerEpoch a.preset
  let R := S - 1
  let r1 := if 2 ^ 64 ≤ a.epoch * S then []
            else iwsrReads storeAddr m a.store (a.epoch * S) R a.current_time_ms
  if 2 ^ 64 ≤ a.epoch * S then
    if 2 ^ 64 ≤ a.epoch + 1 then r1
    else if 2 ^ 64 ≤ (a.epoch + 1) * S then r1
    else r1 ++ iwsrReads storeAddr m a.store ((a.epoch + 1) * S) R a.current_time_ms
  else if IsWithinSlotRange.expectedFlag m ⟨a.store, a.epoch * S, R, a.current_time_ms⟩ ≠ 0 then r1
  else if 2 ^ 64 ≤ a.epoch + 1 then r1
  else if 2 ^ 64 ≤ (a.epoch + 1) * S then r1
  else r1 ++ iwsrReads storeAddr m a.store ((a.epoch + 1) * S) R a.current_time_ms

private def expectedCalls (m : Lantern.Reference.Memory) (a : Args) : List String :=
  let S := slotsPerEpoch a.preset
  let R := S - 1
  let c1 := if 2 ^ 64 ≤ a.epoch * S then [] else ["lantern_is_within_slot_range"]
  if 2 ^ 64 ≤ a.epoch * S then
    if 2 ^ 64 ≤ a.epoch + 1 then c1
    else if 2 ^ 64 ≤ (a.epoch + 1) * S then c1
    else c1 ++ ["lantern_is_within_slot_range"]
  else if IsWithinSlotRange.expectedFlag m ⟨a.store, a.epoch * S, R, a.current_time_ms⟩ ≠ 0 then c1
  else if 2 ^ 64 ≤ a.epoch + 1 then c1
  else if 2 ^ 64 ≤ (a.epoch + 1) * S then c1
  else c1 ++ ["lantern_is_within_slot_range"]

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  let S := slotsPerEpoch a.preset
  let R := S - 1
  if 2 ^ 64 ≤ a.epoch * S then
    if 2 ^ 64 ≤ a.epoch + 1 then 22
    else if 2 ^ 64 ≤ (a.epoch + 1) * S then 24
    else 29 + iwsrSteps m a.store ((a.epoch + 1) * S) R a.current_time_ms
  else
    let s1 := iwsrSteps m a.store (a.epoch * S) R a.current_time_ms
    if IsWithinSlotRange.expectedFlag m ⟨a.store, a.epoch * S, R, a.current_time_ms⟩ ≠ 0 then
      24 + s1
    else if 2 ^ 64 ≤ a.epoch + 1 then 27 + s1
    else if 2 ^ 64 ≤ (a.epoch + 1) * S then 29 + s1
    else 34 + s1 + iwsrSteps m a.store ((a.epoch + 1) * S) R a.current_time_ms

private theorem expectedSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  unfold expectedSteps stepBound; dsimp only
  have h1 := iwsrSteps_le m a.store (a.epoch * slotsPerEpoch a.preset) (slotsPerEpoch a.preset - 1) a.current_time_ms
  have h2 := iwsrSteps_le m a.store ((a.epoch + 1) * slotsPerEpoch a.preset) (slotsPerEpoch a.preset - 1) a.current_time_ms
  repeat' split
  all_goals omega

private theorem expectedReads_within (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.store STORE_FIXED)
    (da : DataAccess) (hda : da ∈ expectedReads (addr a.store) m a)
    (p : BitVec 64) (hp : p ∈ da.addresses) :
    spec.readable m a p := by
  have hacc_sub : ∀ (slotVal : Nat),
      ∀ da' ∈ iwsrReads (addr a.store) m a.store slotVal (slotsPerEpoch a.preset - 1) a.current_time_ms,
      ∀ q ∈ da'.addresses, Within a.store STORE_FIXED q := by
    intro slotVal da' hda' q hq
    have hmem_acc : da' = ⟨false, addr a.store + BitVec.ofNat 64 STORE_SLOT_DURATION_MS, 8⟩ ∨
        da' = ⟨false, addr a.store + BitVec.ofNat 64 STORE_GENESIS_TIME_MS, 8⟩ ∨
        da' = ⟨false, addr a.store + BitVec.ofNat 64 STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, 8⟩ := by
      unfold iwsrReads at hda'
      simp only [List.mem_append] at hda'
      rcases hda' with ((h | h) | h) | h
      · simp at h; left; exact h
      · split at h
        · simp at h
        · simp at h; right; left; exact h
      · simp at h; right; right; exact h
      · split at h
        · simp at h
        · simp only [List.mem_append] at h
          rcases h with (h | h) | h
          · simp at h; left; exact h
          · split at h
            · simp at h
            · simp at h; right; left; exact h
          · simp at h; right; right; exact h
    have hcheck : ∀ off, off + 8 ≤ STORE_FIXED → da' = ⟨false, addr a.store + BitVec.ofNat 64 off, 8⟩ →
        Within a.store STORE_FIXED q := by
      intro off hoff heq; subst heq
      obtain ⟨j, hj, rfl⟩ := dataAccess_addresses_within_8 (addr a.store + BitVec.ofNat 64 off) q hq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold Within at ⊢; unfold Fits at hfit
      change a.store + 2224 ≤ 2 ^ 64 at hfit
      change off + 8 ≤ 2224 at hoff
      change a.store ≤ (BitVec.ofNat 64 a.store + BitVec.ofNat 64 (off + j)).toNat ∧
        (BitVec.ofNat 64 a.store + BitVec.ofNat 64 (off + j)).toNat < a.store + 2224
      rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rcases hmem_acc with h | h | h
    · exact hcheck STORE_SLOT_DURATION_MS (by change 416 + 8 ≤ 2224; omega) h
    · exact hcheck STORE_GENESIS_TIME_MS (by change 16 + 8 ≤ 2224; omega) h
    · exact hcheck STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY (by change 640 + 8 ≤ 2224; omega) h
  unfold expectedReads at hda; dsimp only at hda
  by_cases h1 : 2 ^ 64 ≤ a.epoch * slotsPerEpoch a.preset
  · simp only [h1, ↓reduceIte] at hda
    by_cases h2 : 2 ^ 64 ≤ a.epoch + 1
    · simp [h2] at hda
    · simp only [h2, ↓reduceIte] at hda
      by_cases h3 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset
      · simp [h3] at hda
      · simp only [h3, ↓reduceIte, List.nil_append] at hda
        exact hacc_sub _ da hda p hp
  · simp only [h1, ↓reduceIte] at hda
    split at hda
    · exact hacc_sub _ da hda p hp
    · split at hda
      · exact hacc_sub _ da hda p hp
      · split at hda
        · exact hacc_sub _ da hda p hp
        · simp only [List.mem_append] at hda
          rcases hda with h | h <;> exact hacc_sub _ da h p hp

private theorem caller_prologue_stores
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (c1Base : BitVec 64)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hText : e.textBytes = bytes0.size)
    (hMk : e.mkEvent = mkEvent)
    (hOff : e.entryOffset = 0)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base c1Base)) :
    ∃ s7 evs7,
      DSeg e.prog e.mkEvent e.state s7 evs7 ∧
      s7.status = .Running ∧
      s7.pc = e.base + BitVec.ofNat 64 (4 * 7) ∧
      s7.sp = e.state.sp - 96#64 ∧
      (∀ q, ¬Contract.stack e q → s7.mem.read8 q = e.state.mem.read8 q) ∧
      (∀ q, s7.mem.perm q = e.state.mem.perm q) ∧
      (∀ q, e.state.mem.isLazyFree q = false → s7.mem.isLazyFree q = false) ∧
      (∀ k : BitVec 5, k ≠ 29#5 → s7.readReg64 (.gpr k) = e.state.readReg64 (.gpr k)) ∧
      s7.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 29) ∧
      s7.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 30) ∧
      s7.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 19) ∧
      s7.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 20) ∧
      s7.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 21) ∧
      s7.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 22) ∧
      s7.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 23) ∧
      s7.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 24) ∧
      s7.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 25) ∧
      s7.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 26) ∧
      s7.mem.read64 (e.state.sp - 16#64) = e.state.readReg64 (argReg 27) ∧
      s7.mem.read64 (e.state.sp - 8#64) = e.state.readReg64 (argReg 28) ∧
      evs7.length = 7 ∧
      dataBytes e false evs7 = [] ∧
      dataBytes e true evs7 = [] ∧
      (∀ ev ∈ evs7, (e.state.sp - ev.low).toNat ≤ 96 ∧ ev.target = none) := by
  let s0 := e.state
  have hsp16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 96 := hadm.stackBytes
  have hsp96 : 96 ≤ s0.sp.toNat := hadm.stackRoom
  have hload := hadm.loaded
  have hspAligned0 : s0.spAligned = true := by
    unfold Arm64.State.spAligned; apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; change s0.sp.toNat % 16 = 0; exact hsp16
  have hspSub96_aligned : ∀ st : Arm64.State, st.sp = s0.sp - 96#64 → st.spAligned = true := by
    intro st hst; unfold Arm64.State.spAligned; rw [hst]; apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    have hlt := s0.sp.isLt
    have htn : (s0.sp - 96#64).toNat = s0.sp.toNat - 96 := by
      rw [BitVec.toNat_sub, show (96#64 : BitVec 64).toNat = 96 from rfl]; omega
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, htn, show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
  have hstackIn : ∀ k, 8 ≤ k → k ≤ 96 → ∀ j < 8, Contract.stack e (s0.sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    intro k hk1 hk2 j hj; unfold Contract.stack; rw [hsb]; exact bv_sub_off_add_lt s0.sp k j ⟨hk1, hk2⟩ hj hsp96
  have hcw_at : ∀ (mem : Arm64.Memory) (k : Nat),
      (∀ q, mem.perm q = s0.mem.perm q) → 8 ≤ k → k ≤ 96 →
      mem.canWrite (s0.sp - BitVec.ofNat 64 k) 8 = true := by
    intro mem k hpm hk1 hk2
    have hcw_eq : mem.canWrite (s0.sp - BitVec.ofNat 64 k) 8 = s0.mem.canWrite (s0.sp - BitVec.ofNat 64 k) 8 := by
      simp only [Arm64.Memory.canWrite]
      have hall : ∀ n b, mem.allPerm (fun p => p.w && !p.x) b n =
          s0.mem.allPerm (fun p => p.w && !p.x) b n := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih => intro b; simp only [Arm64.Memory.allPerm, hpm b, ih]
      exact hall 8 _
    rw [hcw_eq]
    exact canWrite8_of_canWrite1 s0.mem _ fun j hj => (hadm.stackPerm _ (hstackIn k hk1 hk2 j hj)).2
  have hfetch_k : ∀ (st : Arm64.State) (k : Fin 35),
      (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c1Base)).CodeLoaded st.mem →
      st.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem st.mem st.pc = Arm64.decode ((linkedArr a.preset e.base c1Base)[k.val]'(by rw [linkedArr_size]; exact k.isLt)) := by
    intro st k hml hpc; rw [hProg, hpc]
    exact fetch_word_at e.base (linkedArr a.preset e.base c1Base) st.mem hml ⟨k.val, by rw [linkedArr_size]; exact k.isLt⟩
  have hdec := dec_common a.preset e.base c1Base
  -- Step 0: stp x29, x30, [sp, #-0x60]!
  have hpc0 : s0.pc = e.base + BitVec.ofNat 64 (4 * 0) := by simpa [hOff] using hadm.pc
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [← hdec.1]; exact hfetch_k s0 ⟨0, by omega⟩ (hProg ▸ hload) hpc0
  let s1 := e.prog.evalInst i0 s0
  have hs0_sub96 : s0.sp + 0xffffffffffffffa0#64 = s0.sp - 96#64 := by
    apply BitVec.eq_of_toNat_eq; have hlt := s0.sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub, show (0xffffffffffffffa0#64 : BitVec 64).toNat = 2 ^ 64 - 96 from rfl,
      show (96#64 : BitVec 64).toNat = 96 from rfl]; omega
  have hs0_sub88 : s0.sp - 96#64 + 8#64 = s0.sp - 88#64 := bv_sub_add_eq s0.sp 96 8 hsp96 (by omega)
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 96#64) (s0.readReg64 (.gpr 29#5))).write64
      (s0.sp - 88#64) (s0.readReg64 (.gpr 30#5)))).writeReg64 .sp (s0.sp - 96#64)).advancePC) := by
    dsimp only [s1, Arm64.Program.evalInst, i0]
    rw [step_stp_sp_pre 29#5 30#5 0xffffffffffffffa0#64 s0 hspAligned0
      (by rw [hs0_sub96]; exact hcw_at s0.mem 96 (fun _ => rfl) (by omega) (by omega))
      (by rw [hs0_sub96, hs0_sub88]; exact hcw_at s0.mem 88 (fun _ => rfl) (by omega) (by omega)),
      hs0_sub96, hs0_sub88]
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hadm.running
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_eq]; dsimp only [State.advancePC, State.writeReg64, State.setMem]; rw [hpc0, BitVec.add_assoc]; rfl
  have hs1_sp : s1.sp = s0.sp - 96#64 := by rw [hs1_eq]; rfl
  have hs1_perm : ∀ q, s1.mem.perm q = s0.mem.perm q := fun q => by
    rw [hs1_eq]; dsimp only [State.advancePC, State.writeReg64, State.setMem]; rw [perm_write64, perm_write64]
  have hs1_lazy : ∀ q, s0.mem.isLazyFree q = false → s1.mem.isLazyFree q = false := fun q hq => by
    rw [hs1_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)
  have hs1_out : ∀ q, ¬Contract.stack e q → s1.mem.read8 q = s0.mem.read8 q := fun q hq => by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    rw [read8_write64_ne_of_forall _ _ _ q (fun j hj heq => hq (heq ▸ hstackIn 88 (by omega) (by omega) j hj)),
      read8_write64_ne_of_forall _ _ _ q (fun j hj heq => hq (heq ▸ hstackIn 96 (by omega) (by omega) j hj))]
  have hs1_gpr : ∀ k : BitVec 5, s1.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := fun k => by
    rw [hs1_eq]; rfl
  have hs1_r29 : s1.mem.read64 (s0.sp - 96#64) = s0.readReg64 (argReg 29) := by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    rw [read64_eq_of_read8_eq _ (s0.mem.write64 (s0.sp - 96#64) (s0.readReg64 (.gpr 29#5))) _
      (fun j hj => read8_write64_ne_of_forall _ _ _ _ fun j' hj' =>
        bv_sub_ne_sub s0.sp 96 88 j j' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hj hj' (Or.inr (by omega)) hsp96),
      read64_write64 _ _ _ (by unfold Fits; rw [bv_sub_toNat s0.sp 96 hsp96]; have := s0.sp.isLt; omega)]; rfl
  have hs1_r30 : s1.mem.read64 (s0.sp - 88#64) = s0.readReg64 (argReg 30) := by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    rw [read64_write64 _ _ _ (by unfold Fits; rw [bv_sub_toNat s0.sp 88 (by omega)]; have := s0.sp.isLt; omega)]; rfl
  have hnot_stk_caller : ∀ (mem : Arm64.Memory),
      (∀ q, ¬Contract.stack e q → mem.read8 q = s0.mem.read8 q) →
      (∀ q, mem.perm q = s0.mem.perm q) →
      (∀ q, s0.mem.isLazyFree q = false → mem.isLazyFree q = false) →
      (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c1Base)).CodeLoaded mem := by
    intro mem hout hpm hlf
    apply codeLoaded_of_mem_outside (hProg ▸ hload) hpm hlf
    intro i hi; apply hout
    intro hst; apply (hadm.stackApart _ hst).1
    unfold image Within; rw [hText]; rw [linkedWords_length] at hi
    have hsz : bytes0.size = 140 := by decide
    have hpl := hadm.placed; rw [hText, hsz] at hpl
    have hi2 : i < 2 ^ 64 := by omega
    have hadd : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt (by omega)]
    rw [hadd]; rw [hsz]; exact ⟨Nat.le_add_right _ _, by omega⟩
  -- Helper for stp [sp, #off] steps 2..6
  have hstp_off_step : ∀ (st : Arm64.State) (idx : Fin 35) (rt1 rt2 : BitVec 5) (off : Nat) (k1 k2 : Nat),
      st.status = .Running → st.sp = s0.sp - 96#64 →
      st.pc = e.base + BitVec.ofNat 64 (4 * idx.val) →
      (∀ q, st.mem.perm q = s0.mem.perm q) →
      (∀ q, s0.mem.isLazyFree q = false → st.mem.isLazyFree q = false) →
      (∀ q, ¬Contract.stack e q → st.mem.read8 q = s0.mem.read8 q) →
      Arm64.decode ((linkedArr a.preset e.base c1Base)[idx.val]'(by rw [linkedArr_size]; exact idx.isLt)) =
        some (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset .sp (BitVec.ofNat 64 off))) →
      off ≤ 88 → k1 = 96 - off → k2 = 88 - off → 8 ≤ k2 → k1 ≤ 96 →
      let ins := .stp .W64 (.gpr rt1) (.gpr rt2) (.Offset .sp (BitVec.ofNat 64 off))
      let st' := e.prog.evalInst ins st
      e.prog.fetchMem st.mem st.pc = some ins ∧
      st' = (st.setMem ((st.mem.write64 (s0.sp - BitVec.ofNat 64 k1) (st.readReg64 (.gpr rt1))).write64
        (s0.sp - BitVec.ofNat 64 k2) (st.readReg64 (.gpr rt2)))).advancePC ∧
      st'.status = .Running ∧ st'.sp = s0.sp - 96#64 ∧
      st'.pc = e.base + BitVec.ofNat 64 (4 * (idx.val + 1)) ∧
      (∀ q, st'.mem.perm q = s0.mem.perm q) ∧
      (∀ q, s0.mem.isLazyFree q = false → st'.mem.isLazyFree q = false) ∧
      (∀ q, ¬Contract.stack e q → st'.mem.read8 q = s0.mem.read8 q) ∧
      (∀ k : BitVec 5, st'.readReg64 (.gpr k) = st.readReg64 (.gpr k)) ∧
      st'.mem.read64 (s0.sp - BitVec.ofNat 64 k1) = st.readReg64 (.gpr rt1) ∧
      st'.mem.read64 (s0.sp - BitVec.ofNat 64 k2) = st.readReg64 (.gpr rt2) ∧
      (∀ m, 8 ≤ m → m ≤ 96 → k1 + 8 ≤ m →
        st'.mem.read64 (s0.sp - BitVec.ofNat 64 m) = st.mem.read64 (s0.sp - BitVec.ofNat 64 m)) := by
    intro st idx rt1 rt2 off k1 k2 hrun hsp hpc hpm hlf hout hdi hoff hk1 hk2 hk2_ge hk1_le
    have hcl := hnot_stk_caller st.mem hout hpm hlf
    have hf : e.prog.fetchMem st.mem st.pc = some (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset .sp (BitVec.ofNat 64 off))) := by
      rw [← hdi]; exact hfetch_k st idx hcl hpc
    have ha1 : st.sp + BitVec.ofNat 64 off = s0.sp - BitVec.ofNat 64 k1 := by
      rw [hsp, hk1]; exact bv_sub_add_eq s0.sp 96 off hsp96 (by omega)
    have ha2 : st.sp + BitVec.ofNat 64 off + 8#64 = s0.sp - BitVec.ofNat 64 k2 := by
      rw [ha1, hk1, hk2, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
      have h96 : 96 - off ≤ s0.sp.toNat := by omega
      rw [bv_sub_add_eq s0.sp (96 - off) 8 h96 (by omega), show 96 - off - 8 = 88 - off by omega]
    have heq : e.prog.evalInst (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset .sp (BitVec.ofNat 64 off))) st =
        (st.setMem ((st.mem.write64 (s0.sp - BitVec.ofNat 64 k1) (st.readReg64 (.gpr rt1))).write64
          (s0.sp - BitVec.ofNat 64 k2) (st.readReg64 (.gpr rt2)))).advancePC := by
      dsimp only [Arm64.Program.evalInst]
      rw [step_stp_sp_off rt1 rt2 (BitVec.ofNat 64 off) st (hspSub96_aligned st hsp)
        (by rw [ha1]; exact hcw_at st.mem k1 hpm (by omega) hk1_le)
        (by rw [ha2]; exact hcw_at st.mem k2 hpm hk2_ge (by omega)), ha2, ha1]
    refine ⟨hf, heq, by rw [heq]; exact hrun, by rw [heq]; exact hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [heq]; simp only [State.advancePC, State.setMem, hpc, BitVec.add_assoc]
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
        show (4 * idx.val + 4 : Nat) = 4 * (idx.val + 1) by omega]
    · intro q; rw [heq]; simp only [State.advancePC, State.setMem, perm_write64, hpm]
    · intro q hq; rw [heq]; simp only [State.advancePC, State.setMem]
      exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hlf q hq))
    · intro q hq; rw [heq]; simp only [State.advancePC, State.setMem]
      rw [read8_write64_ne_of_forall _ _ _ q (fun j hj hne => hq (hne ▸ hstackIn k2 hk2_ge (by omega) j hj)),
        read8_write64_ne_of_forall _ _ _ q (fun j hj hne => hq (hne ▸ hstackIn k1 (by omega) hk1_le j hj)),
        hout q hq]
    · intro k; rw [heq]; rfl
    · rw [heq]; simp only [State.advancePC, State.setMem]
      rw [read64_eq_of_read8_eq _ (st.mem.write64 (s0.sp - BitVec.ofNat 64 k1) (st.readReg64 (.gpr rt1))) _
        (fun j hj => read8_write64_ne_of_forall _ _ _ _ fun j' hj' =>
          bv_sub_ne_sub s0.sp k1 k2 j j' ⟨by omega, hk1_le⟩ ⟨hk2_ge, by omega⟩ hj hj' (Or.inr (by omega)) hsp96),
        read64_write64 _ _ _ (by unfold Fits; rw [bv_sub_toNat s0.sp k1 (by omega)]; have := s0.sp.isLt; omega)]
    · rw [heq]; simp only [State.advancePC, State.setMem]
      exact read64_write64 _ _ _ (by unfold Fits; rw [bv_sub_toNat s0.sp k2 (by omega)]; have := s0.sp.isLt; omega)
    · intro m hm1 hm2 hm_disj; rw [heq]; simp only [State.advancePC, State.setMem]
      apply read64_eq_of_read8_eq; intro j hj
      rw [read8_write64_ne_of_forall _ _ _ _ (fun j' hj' =>
            bv_sub_ne_sub s0.sp m k2 j j' ⟨hm1, hm2⟩ ⟨hk2_ge, by omega⟩ hj hj' (Or.inr (by omega)) hsp96),
          read8_write64_ne_of_forall _ _ _ _ (fun j' hj' =>
            bv_sub_ne_sub s0.sp m k1 j j' ⟨hm1, hm2⟩ ⟨by omega, hk1_le⟩ hj hj' (Or.inr (by omega)) hsp96)]
  -- Step 1: mov x29, sp
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [← hdec.2.1]; exact hfetch_k s1 ⟨1, by omega⟩ (hnot_stk_caller _ hs1_out hs1_perm hs1_lazy) hs1_pc
  let s2 := e.prog.evalInst i1 s1
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) (s0.sp - 96#64)).advancePC := by
    dsimp only [s2, Arm64.Program.evalInst, i1]; rw [step_add_imm_zero (.gpr 29#5) .sp s1]; simp [State.readReg64, hs1_sp]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_sp : s2.sp = s0.sp - 96#64 := by rw [hs2_eq]; exact hs1_sp
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  have hs2_gpr : ∀ k : BitVec 5, k ≠ 29#5 → s2.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := fun k hk => by
    rw [hs2_eq]; change (s1.writeReg64 (.gpr 29#5) (s0.sp - 96#64)).readReg64 (.gpr k) = _
    rw [writeReg64_readReg64_diff s1 29#5 k _ hk, hs1_gpr]
  -- Steps 2..6: stp x19..x28
  obtain ⟨hf2, _, hs3_run, hs3_sp, hs3_pc, hs3_perm, hs3_lazy, hs3_out, hs3_gpr, hs3_80, hs3_72, hs3_keep⟩ :=
    hstp_off_step s2 ⟨2, by omega⟩ 19#5 20#5 16 80 72 hs2_run hs2_sp hs2_pc (hs2_mem ▸ hs1_perm)
      (hs2_mem ▸ hs1_lazy) (hs2_mem ▸ hs1_out) hdec.2.2.1 (by omega) rfl rfl (by omega) (by omega)
  let s3 := e.prog.evalInst i2 s2
  obtain ⟨hf3, _, hs4_run, hs4_sp, hs4_pc, hs4_perm, hs4_lazy, hs4_out, hs4_gpr, hs4_64, hs4_56, hs4_keep⟩ :=
    hstp_off_step s3 ⟨3, by omega⟩ 21#5 22#5 32 64 56 hs3_run hs3_sp hs3_pc hs3_perm hs3_lazy hs3_out
      hdec.2.2.2.1 (by omega) rfl rfl (by omega) (by omega)
  let s4 := e.prog.evalInst i3 s3
  obtain ⟨hf4, _, hs5_run, hs5_sp, hs5_pc, hs5_perm, hs5_lazy, hs5_out, hs5_gpr, hs5_48, hs5_40, hs5_keep⟩ :=
    hstp_off_step s4 ⟨4, by omega⟩ 23#5 24#5 48 48 40 hs4_run hs4_sp hs4_pc hs4_perm hs4_lazy hs4_out
      hdec.2.2.2.2.1 (by omega) rfl rfl (by omega) (by omega)
  let s5 := e.prog.evalInst i4 s4
  obtain ⟨hf5, _, hs6_run, hs6_sp, hs6_pc, hs6_perm, hs6_lazy, hs6_out, hs6_gpr, hs6_32, hs6_24, hs6_keep⟩ :=
    hstp_off_step s5 ⟨5, by omega⟩ 25#5 26#5 64 32 24 hs5_run hs5_sp hs5_pc hs5_perm hs5_lazy hs5_out
      hdec.2.2.2.2.2.1 (by omega) rfl rfl (by omega) (by omega)
  let s6 := e.prog.evalInst i5 s5
  obtain ⟨hf6, _, hs7_run, hs7_sp, hs7_pc, hs7_perm, hs7_lazy, hs7_out, hs7_gpr, hs7_16, hs7_8, hs7_keep⟩ :=
    hstp_off_step s6 ⟨6, by omega⟩ 27#5 28#5 80 16 8 hs6_run hs6_sp hs6_pc hs6_perm hs6_lazy hs6_out
      hdec.2.2.2.2.2.2.1 (by omega) rfl rfl (by omega) (by omega)
  let s7 := e.prog.evalInst i6 s6
  have hs3_sp' : s3.sp = s0.sp - 96#64 := hs3_sp
  have hs4_sp' : s4.sp = s0.sp - 96#64 := hs4_sp
  have hs5_sp' : s5.sp = s0.sp - 96#64 := hs5_sp
  have hs6_sp' : s6.sp = s0.sp - 96#64 := hs6_sp
  have hs7_sp' : s7.sp = s0.sp - 96#64 := hs7_sp
  have hs3_gpr' : ∀ k : BitVec 5, s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := hs3_gpr
  have hs4_gpr' : ∀ k : BitVec 5, s4.readReg64 (.gpr k) = s3.readReg64 (.gpr k) := hs4_gpr
  have hs5_gpr' : ∀ k : BitVec 5, s5.readReg64 (.gpr k) = s4.readReg64 (.gpr k) := hs5_gpr
  have hs6_gpr' : ∀ k : BitVec 5, s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := hs6_gpr
  have hs7_gpr' : ∀ k : BitVec 5, s7.readReg64 (.gpr k) = s6.readReg64 (.gpr k) := hs7_gpr
  have hs3_80' : s3.mem.read64 (s0.sp - BitVec.ofNat 64 80) = s2.readReg64 (.gpr 19#5) := hs3_80
  have hs3_72' : s3.mem.read64 (s0.sp - BitVec.ofNat 64 72) = s2.readReg64 (.gpr 20#5) := hs3_72
  have hs4_64' : s4.mem.read64 (s0.sp - BitVec.ofNat 64 64) = s3.readReg64 (.gpr 21#5) := hs4_64
  have hs4_56' : s4.mem.read64 (s0.sp - BitVec.ofNat 64 56) = s3.readReg64 (.gpr 22#5) := hs4_56
  have hs5_48' : s5.mem.read64 (s0.sp - BitVec.ofNat 64 48) = s4.readReg64 (.gpr 23#5) := hs5_48
  have hs5_40' : s5.mem.read64 (s0.sp - BitVec.ofNat 64 40) = s4.readReg64 (.gpr 24#5) := hs5_40
  have hs6_32' : s6.mem.read64 (s0.sp - BitVec.ofNat 64 32) = s5.readReg64 (.gpr 25#5) := hs6_32
  have hs6_24' : s6.mem.read64 (s0.sp - BitVec.ofNat 64 24) = s5.readReg64 (.gpr 26#5) := hs6_24
  have hs7_16' : s7.mem.read64 (s0.sp - BitVec.ofNat 64 16) = s6.readReg64 (.gpr 27#5) := hs7_16
  have hs7_8'  : s7.mem.read64 (s0.sp - BitVec.ofNat 64 8)  = s6.readReg64 (.gpr 28#5) := hs7_8
  have hs3_keep' : ∀ m, 8 ≤ m → m ≤ 96 → 80 + 8 ≤ m → s3.mem.read64 (s0.sp - BitVec.ofNat 64 m) = s2.mem.read64 (s0.sp - BitVec.ofNat 64 m) := hs3_keep
  have hs4_keep' : ∀ m, 8 ≤ m → m ≤ 96 → 64 + 8 ≤ m → s4.mem.read64 (s0.sp - BitVec.ofNat 64 m) = s3.mem.read64 (s0.sp - BitVec.ofNat 64 m) := hs4_keep
  have hs5_keep' : ∀ m, 8 ≤ m → m ≤ 96 → 48 + 8 ≤ m → s5.mem.read64 (s0.sp - BitVec.ofNat 64 m) = s4.mem.read64 (s0.sp - BitVec.ofNat 64 m) := hs5_keep
  have hs6_keep' : ∀ m, 8 ≤ m → m ≤ 96 → 32 + 8 ≤ m → s6.mem.read64 (s0.sp - BitVec.ofNat 64 m) = s5.mem.read64 (s0.sp - BitVec.ofNat 64 m) := hs6_keep
  have hs7_keep' : ∀ m, 8 ≤ m → m ≤ 96 → 16 + 8 ≤ m → s7.mem.read64 (s0.sp - BitVec.ofNat 64 m) = s6.mem.read64 (s0.sp - BitVec.ofNat 64 m) := hs7_keep
  have hs7_all_gpr : ∀ k : BitVec 5, k ≠ 29#5 → s7.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := fun k hk => by
    rw [hs7_gpr', hs6_gpr', hs5_gpr', hs4_gpr', hs3_gpr', hs2_gpr k hk]
  have hs7_r29 : s7.mem.read64 (s0.sp - 96#64) = s0.readReg64 (argReg 29) := by
    change s7.mem.read64 (s0.sp - BitVec.ofNat 64 96) = _
    rw [hs7_keep' 96 (by omega) (by omega) (by omega), hs6_keep' 96 (by omega) (by omega) (by omega),
      hs5_keep' 96 (by omega) (by omega) (by omega), hs4_keep' 96 (by omega) (by omega) (by omega),
      hs3_keep' 96 (by omega) (by omega) (by omega), hs2_mem, hs1_r29]
  have hs7_r30 : s7.mem.read64 (s0.sp - 88#64) = s0.readReg64 (argReg 30) := by
    change s7.mem.read64 (s0.sp - BitVec.ofNat 64 88) = _
    rw [hs7_keep' 88 (by omega) (by omega) (by omega), hs6_keep' 88 (by omega) (by omega) (by omega),
      hs5_keep' 88 (by omega) (by omega) (by omega), hs4_keep' 88 (by omega) (by omega) (by omega),
      hs3_keep' 88 (by omega) (by omega) (by omega), hs2_mem, hs1_r30]
  have hs7_r19 : s7.mem.read64 (s0.sp - 80#64) = s0.readReg64 (argReg 19) := by
    change s7.mem.read64 (s0.sp - BitVec.ofNat 64 80) = _
    rw [hs7_keep' 80 (by omega) (by omega) (by omega), hs6_keep' 80 (by omega) (by omega) (by omega),
      hs5_keep' 80 (by omega) (by omega) (by omega), hs4_keep' 80 (by omega) (by omega) (by omega),
      hs3_80', hs2_gpr 19#5 (by decide)]; rfl
  have hs7_r20 : s7.mem.read64 (s0.sp - 72#64) = s0.readReg64 (argReg 20) := by
    change s7.mem.read64 (s0.sp - BitVec.ofNat 64 72) = _
    rw [hs7_keep' 72 (by omega) (by omega) (by omega), hs6_keep' 72 (by omega) (by omega) (by omega),
      hs5_keep' 72 (by omega) (by omega) (by omega), hs4_keep' 72 (by omega) (by omega) (by omega),
      hs3_72', hs2_gpr 20#5 (by decide)]; rfl
  have hs7_r21 : s7.mem.read64 (s0.sp - 64#64) = s0.readReg64 (argReg 21) := by
    change s7.mem.read64 (s0.sp - BitVec.ofNat 64 64) = _
    rw [hs7_keep' 64 (by omega) (by omega) (by omega), hs6_keep' 64 (by omega) (by omega) (by omega),
      hs5_keep' 64 (by omega) (by omega) (by omega), hs4_64', hs3_gpr', hs2_gpr 21#5 (by decide)]; rfl
  have hs7_r22 : s7.mem.read64 (s0.sp - 56#64) = s0.readReg64 (argReg 22) := by
    change s7.mem.read64 (s0.sp - BitVec.ofNat 64 56) = _
    rw [hs7_keep' 56 (by omega) (by omega) (by omega), hs6_keep' 56 (by omega) (by omega) (by omega),
      hs5_keep' 56 (by omega) (by omega) (by omega), hs4_56', hs3_gpr', hs2_gpr 22#5 (by decide)]; rfl
  have hs7_r23 : s7.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 23) := by
    change s7.mem.read64 (s0.sp - BitVec.ofNat 64 48) = _
    rw [hs7_keep' 48 (by omega) (by omega) (by omega), hs6_keep' 48 (by omega) (by omega) (by omega),
      hs5_48', hs4_gpr', hs3_gpr', hs2_gpr 23#5 (by decide)]; rfl
  have hs7_r24 : s7.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 24) := by
    change s7.mem.read64 (s0.sp - BitVec.ofNat 64 40) = _
    rw [hs7_keep' 40 (by omega) (by omega) (by omega), hs6_keep' 40 (by omega) (by omega) (by omega),
      hs5_40', hs4_gpr', hs3_gpr', hs2_gpr 24#5 (by decide)]; rfl
  have hs7_r25 : s7.mem.read64 (s0.sp - 32#64) = s0.readReg64 (argReg 25) := by
    change s7.mem.read64 (s0.sp - BitVec.ofNat 64 32) = _
    rw [hs7_keep' 32 (by omega) (by omega) (by omega), hs6_32', hs5_gpr', hs4_gpr', hs3_gpr', hs2_gpr 25#5 (by decide)]; rfl
  have hs7_r26 : s7.mem.read64 (s0.sp - 24#64) = s0.readReg64 (argReg 26) := by
    change s7.mem.read64 (s0.sp - BitVec.ofNat 64 24) = _
    rw [hs7_keep' 24 (by omega) (by omega) (by omega), hs6_24', hs5_gpr', hs4_gpr', hs3_gpr', hs2_gpr 26#5 (by decide)]; rfl
  have hs7_r27 : s7.mem.read64 (s0.sp - 16#64) = s0.readReg64 (argReg 27) := by
    change s7.mem.read64 (s0.sp - BitVec.ofNat 64 16) = _
    rw [hs7_16', hs6_gpr', hs5_gpr', hs4_gpr', hs3_gpr', hs2_gpr 27#5 (by decide)]; rfl
  have hs7_r28 : s7.mem.read64 (s0.sp - 8#64) = s0.readReg64 (argReg 28) := by
    change s7.mem.read64 (s0.sp - BitVec.ofNat 64 8) = _
    rw [hs7_8', hs6_gpr', hs5_gpr', hs4_gpr', hs3_gpr', hs2_gpr 28#5 (by decide)]; rfl
  let evs7 := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
    e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6]
  have hseg7 : DSeg e.prog e.mkEvent s0 s7 evs7 :=
    .step hadm.running hf0 rfl rfl rfl (.step hs1_run hf1 rfl rfl rfl (.step hs2_run hf2 rfl rfl rfl
      (.step hs3_run hf3 rfl rfl rfl (.step hs4_run hf4 rfl rfl rfl (.step hs5_run hf5 rfl rfl rfl
        (.step hs6_run hf6 rfl rfl rfl (.nil s7)))))))
  have hstp_acc : ∀ (k : Nat) (st : Arm64.State) (ins : Arm64.Instr) (rt1 rt2 : BitVec 5) (off : BitVec 64)
      (hins : ins = .stp .W64 (.gpr rt1) (.gpr rt2) (.Offset .sp off))
      (hsp : st.sp = s0.sp - 96#64) (hk1 : k = 96 - off.toNat) (hk2 : 8 ≤ 88 - off.toNat) (hk1_le : k ≤ 96)
      (hoff_add1 : st.sp + off = s0.sp - BitVec.ofNat 64 k)
      (hoff_add2 : st.sp + off + 8#64 = s0.sp - BitVec.ofNat 64 (88 - off.toNat)),
      ∀ acc ∈ dataAccesses ins st, ∀ p ∈ acc.addresses, Contract.stack e p := by
    intro k st ins rt1 rt2 off hins hsp hk1 hk2 hk1_le ha1 ha2 acc hacc p hp
    subst hins
    simp only [dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · change p ∈ ({ write := true, address := st.sp + off, bytes := 8 } : DataAccess).addresses at hp
      rw [ha1] at hp; obtain ⟨j, hj, rfl⟩ := dataAccess_addresses_within_8 _ p hp; exact hstackIn k (by omega) hk1_le j hj
    · change p ∈ ({ write := true, address := st.sp + off + 8#64, bytes := 8 } : DataAccess).addresses at hp
      rw [ha2] at hp; obtain ⟨j, hj, rfl⟩ := dataAccess_addresses_within_8 _ p hp; exact hstackIn (88 - off.toNat) hk2 (by omega) j hj
  have hacc_stk : ∀ ev ∈ evs7, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, Contract.stack e p := by
    intro ev hev acc hacc p hp
    simp only [evs7, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hMk] at hacc
    · have hacc' : acc ∈ [⟨true, s0.sp - 96#64, 8⟩, ⟨true, s0.sp - 88#64, 8⟩] := by
        simpa [mkEvent, i0, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
          show s0.readReg64 .sp = s0.sp from rfl, hs0_sub96, hs0_sub88] using hacc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc'
      rcases hacc' with rfl | rfl
      · obtain ⟨j, hj, rfl⟩ := dataAccess_addresses_within_8 (s0.sp - 96#64) p hp; exact hstackIn 96 (by omega) (by omega) j hj
      · obtain ⟨j, hj, rfl⟩ := dataAccess_addresses_within_8 (s0.sp - 88#64) p hp; exact hstackIn 88 (by omega) (by omega) j hj
    · simp [mkEvent, i1, dataAccesses] at hacc
    · exact hstp_acc 80 s2 i2 19#5 20#5 0x10#64 rfl hs2_sp rfl (by decide) (by omega)
        (by rw [hs2_sp]; exact bv_sub_add_eq s0.sp 96 16 hsp96 (by omega))
        (by rw [hs2_sp]; change s0.sp - 96#64 + 16#64 + 8#64 = s0.sp - 72#64
            rw [bv_sub_add_eq s0.sp 96 16 hsp96 (by omega)]; exact bv_sub_add_eq s0.sp 80 8 (by omega) (by omega))
        acc hacc p hp
    · exact hstp_acc 64 s3 i3 21#5 22#5 0x20#64 rfl hs3_sp' rfl (by decide) (by omega)
        (by rw [hs3_sp']; exact bv_sub_add_eq s0.sp 96 32 hsp96 (by omega))
        (by rw [hs3_sp']; change s0.sp - 96#64 + 32#64 + 8#64 = s0.sp - 56#64
            rw [bv_sub_add_eq s0.sp 96 32 hsp96 (by omega)]; exact bv_sub_add_eq s0.sp 64 8 (by omega) (by omega))
        acc hacc p hp
    · exact hstp_acc 48 s4 i4 23#5 24#5 0x30#64 rfl hs4_sp' rfl (by decide) (by omega)
        (by rw [hs4_sp']; exact bv_sub_add_eq s0.sp 96 48 hsp96 (by omega))
        (by rw [hs4_sp']; change s0.sp - 96#64 + 48#64 + 8#64 = s0.sp - 40#64
            rw [bv_sub_add_eq s0.sp 96 48 hsp96 (by omega)]; exact bv_sub_add_eq s0.sp 48 8 (by omega) (by omega))
        acc hacc p hp
    · exact hstp_acc 32 s5 i5 25#5 26#5 0x40#64 rfl hs5_sp' rfl (by decide) (by omega)
        (by rw [hs5_sp']; exact bv_sub_add_eq s0.sp 96 64 hsp96 (by omega))
        (by rw [hs5_sp']; change s0.sp - 96#64 + 64#64 + 8#64 = s0.sp - 24#64
            rw [bv_sub_add_eq s0.sp 96 64 hsp96 (by omega)]; exact bv_sub_add_eq s0.sp 32 8 (by omega) (by omega))
        acc hacc p hp
    · exact hstp_acc 16 s6 i6 27#5 28#5 0x50#64 rfl hs6_sp' rfl (by decide) (by omega)
        (by rw [hs6_sp']; exact bv_sub_add_eq s0.sp 96 80 hsp96 (by omega))
        (by rw [hs6_sp']; change s0.sp - 96#64 + 80#64 + 8#64 = s0.sp - 8#64
            rw [bv_sub_add_eq s0.sp 96 80 hsp96 (by omega)]; exact bv_sub_add_eq s0.sp 16 8 (by omega) (by omega))
        acc hacc p hp
  refine ⟨s7, evs7, hseg7, hs7_run, hs7_pc, hs7_sp', hs7_out, hs7_perm, hs7_lazy, hs7_all_gpr,
    hs7_r29, hs7_r30, hs7_r19, hs7_r20, hs7_r21, hs7_r22, hs7_r23, hs7_r24, hs7_r25, hs7_r26, hs7_r27, hs7_r28,
    rfl, stack_dataBytes_nil e false evs7 hacc_stk, stack_dataBytes_nil e true evs7 hacc_stk, ?_⟩
  intro ev hev; simp only [evs7, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hMk]
  · exact ⟨by dsimp only [mkEvent]; simp [s0], rfl⟩
  · exact ⟨by dsimp only [mkEvent]; rw [hs1_sp]; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
  · exact ⟨by dsimp only [mkEvent]; rw [hs2_sp]; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
  · exact ⟨by dsimp only [mkEvent]; rw [hs3_sp']; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
  · exact ⟨by dsimp only [mkEvent]; rw [hs4_sp']; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
  · exact ⟨by dsimp only [mkEvent]; rw [hs5_sp']; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
  · exact ⟨by dsimp only [mkEvent]; rw [hs6_sp']; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩

private theorem caller_prologue
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (c1Base : BitVec 64)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hText : e.textBytes = bytes0.size)
    (hMk : e.mkEvent = mkEvent)
    (hOff : e.entryOffset = 0)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base c1Base))
    (hc1Load : (Arm64.Program.ofWords c1Base c1Words.toList).CodeLoaded e.state.mem)
    (hc1NoStk : ∀ p, Within c1Base.toNat 136 p → ¬Contract.stack e p) :
    ∃ s10 evsPro,
      DSeg e.prog e.mkEvent e.state s10 evsPro ∧
      s10.status = .Running ∧
      s10.pc = e.base + BitVec.ofNat 64 (4 * 10) ∧
      s10.sp = e.state.sp - 96#64 ∧
      (∀ q, ¬Contract.stack e q → s10.mem.read8 q = e.state.mem.read8 q) ∧
      (∀ q, s10.mem.perm q = e.state.mem.perm q) ∧
      (∀ q, e.state.mem.isLazyFree q = false → s10.mem.isLazyFree q = false) ∧
      e.prog.CodeLoaded s10.mem ∧
      (Arm64.Program.ofWords c1Base c1Words.toList).CodeLoaded s10.mem ∧
      s10.readReg64 (.gpr 0#5) = addr a.store ∧
      s10.readReg64 (.gpr 19#5) = addr a.store ∧
      s10.readReg64 (.gpr 20#5) = addr a.epoch ∧
      s10.readReg64 (.gpr 21#5) = addr a.current_time_ms ∧
      s10.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18) ∧
      s10.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 29) ∧
      s10.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 30) ∧
      s10.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 19) ∧
      s10.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 20) ∧
      s10.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 21) ∧
      s10.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 22) ∧
      s10.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 23) ∧
      s10.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 24) ∧
      s10.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 25) ∧
      s10.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 26) ∧
      s10.mem.read64 (e.state.sp - 16#64) = e.state.readReg64 (argReg 27) ∧
      s10.mem.read64 (e.state.sp - 8#64) = e.state.readReg64 (argReg 28) ∧
      evsPro.length = 10 ∧
      dataBytes e false evsPro = [] ∧
      dataBytes e true evsPro = [] ∧
      (∀ ev ∈ evsPro, (e.state.sp - ev.low).toNat ≤ 96 ∧ ev.target = none) := by
  let s0 := e.state
  have hsp96 : 96 ≤ s0.sp.toNat := hadm.stackRoom
  have hload := hadm.loaded
  have hdec := dec_common a.preset e.base c1Base
  have hfetch_k : ∀ (u : Arm64.State) (k : Fin 35),
      e.prog.CodeLoaded u.mem → u.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem u.mem u.pc = Arm64.decode ((linkedArr a.preset e.base c1Base)[k.val]'(by rw [linkedArr_size]; exact k.isLt)) := by
    intro u k hcl hpc; rw [hProg, hpc]
    exact fetch_word_at e.base (linkedArr a.preset e.base c1Base) u.mem (hProg ▸ hcl) ⟨k.val, by rw [linkedArr_size]; exact k.isLt⟩
  have hnot_stk_caller : ∀ (mem : Arm64.Memory),
      (∀ q, ¬Contract.stack e q → mem.read8 q = s0.mem.read8 q) →
      (∀ q, mem.perm q = s0.mem.perm q) →
      (∀ q, s0.mem.isLazyFree q = false → mem.isLazyFree q = false) →
      (Arm64.Program.ofWords e.base (linkedWords a.preset e.base c1Base)).CodeLoaded mem := by
    intro mem hout hpm hlf
    apply codeLoaded_of_mem_outside (hProg ▸ hload) hpm hlf
    intro i hi; apply hout
    intro hst; apply (hadm.stackApart _ hst).1
    unfold image Within; rw [hText]; rw [linkedWords_length] at hi
    have hsz : bytes0.size = 140 := by decide
    have hpl := hadm.placed; rw [hText, hsz] at hpl
    have hi2 : i < 2 ^ 64 := by omega
    have hadd : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt (by omega)]
    rw [hadd]; rw [hsz]; exact ⟨Nat.le_add_right _ _, by omega⟩
  have hnot_stk_c1 : ∀ (mem : Arm64.Memory),
      (∀ q, ¬Contract.stack e q → mem.read8 q = s0.mem.read8 q) →
      (∀ q, mem.perm q = s0.mem.perm q) →
      (∀ q, s0.mem.isLazyFree q = false → mem.isLazyFree q = false) →
      (Arm64.Program.ofWords c1Base c1Words.toList).CodeLoaded mem := by
    intro mem hout hpm hlf
    apply codeLoaded_of_mem_outside hc1Load hpm hlf
    intro i hi; apply hout; apply hc1NoStk
    have hcl := hc1Load; rw [Arm64.Program.CodeLoaded] at hcl
    have hbase_c1 : (Arm64.Program.ofWords c1Base c1Words.toList).base = c1Base := rfl
    have hpl := hcl.2.1
    rw [hbase_c1] at hpl
    have hlen : (Arm64.Program.ofWords c1Base c1Words.toList).code.length = 136 := by
      rw [ofWords_code_length]; simp [c1Words_size]
    rw [hlen] at hpl
    have hi136 : i < 136 := by simpa [c1Words_size] using hi
    have hi2 : i < 2 ^ 64 := by omega
    have hadd : (c1Base + BitVec.ofNat 64 i).toNat = c1Base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt (by omega)]
    unfold Within; rw [hadd]; omega
  obtain ⟨s7, evs7, hseg7, hs7_run, hs7_pc, hs7_sp, hs7_out, hs7_perm, hs7_lazy, hs7_all_gpr,
      hs7_r29, hs7_r30, hs7_r19, hs7_r20, hs7_r21, hs7_r22, hs7_r23, hs7_r24, hs7_r25, hs7_r26, hs7_r27, hs7_r28,
      hlen7, hr7, hw7, hev7⟩ :=
    caller_prologue_stores e m a c1Base hadm hText hMk hOff hProg
  -- Steps 7, 8, 9: mov x19,x0; mov x20,x1; mov x21,x2
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [← hdec.2.2.2.2.2.2.2.1]; exact hfetch_k s7 ⟨7, by omega⟩ (hProg ▸ hnot_stk_caller _ hs7_out hs7_perm hs7_lazy) hs7_pc
  let s8 := e.prog.evalInst i7 s7
  have hs8_eq : s8 = (s7.writeReg64 (.gpr 19#5) (s7.readReg64 (.gpr 0#5))).advancePC := by
    dsimp only [s8, Arm64.Program.evalInst, i7]; rw [step_orr_mov]
  have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hs7_run
  have hs8_sp : s8.sp = s0.sp - 96#64 := by rw [hs8_eq]; exact hs7_sp
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
    rw [hs8_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [show s7.pc = e.base + BitVec.ofNat 64 (4 * 7) from hs7_pc, BitVec.add_assoc]; rfl
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq]; rfl
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [← hdec.2.2.2.2.2.2.2.2.1]; exact hfetch_k s8 ⟨8, by omega⟩ (hProg ▸ hnot_stk_caller _ (hs8_mem ▸ hs7_out) (hs8_mem ▸ hs7_perm) (hs8_mem ▸ hs7_lazy)) hs8_pc
  let s9 := e.prog.evalInst i8 s8
  have hs9_eq : s9 = (s8.writeReg64 (.gpr 20#5) (s8.readReg64 (.gpr 1#5))).advancePC := by
    dsimp only [s9, Arm64.Program.evalInst, i8]; rw [step_orr_mov]
  have hs9_run : s9.status = .Running := by rw [hs9_eq]; exact hs8_run
  have hs9_sp : s9.sp = s0.sp - 96#64 := by rw [hs9_eq]; exact hs8_sp
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
    rw [hs9_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs8_pc, BitVec.add_assoc]; rfl
  have hs9_mem : s9.mem = s7.mem := by rw [hs9_eq]; exact hs8_mem
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [← hdec.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s9 ⟨9, by omega⟩ (hProg ▸ hnot_stk_caller _ (hs9_mem ▸ hs7_out) (hs9_mem ▸ hs7_perm) (hs9_mem ▸ hs7_lazy)) hs9_pc
  let s10 := e.prog.evalInst i9 s9
  have hs10_eq : s10 = (s9.writeReg64 (.gpr 21#5) (s9.readReg64 (.gpr 2#5))).advancePC := by
    dsimp only [s10, Arm64.Program.evalInst, i9]; rw [step_orr_mov]
  have hs10_run : s10.status = .Running := by rw [hs10_eq]; exact hs9_run
  have hs10_sp : s10.sp = s0.sp - 96#64 := by rw [hs10_eq]; exact hs9_sp
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
    rw [hs10_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs9_pc, BitVec.add_assoc]; rfl
  have hs10_mem : s10.mem = s7.mem := by rw [hs10_eq]; exact hs9_mem
  have hx0_arg : s0.readReg64 (.gpr 0#5) = addr a.store := by
    simpa [argsList, IsCurrentOrPreviousEpoch.argsList, argReg] using hadm.argRegs 0 (by simp [argsList, IsCurrentOrPreviousEpoch.argsList])
  have hx1_arg : s0.readReg64 (.gpr 1#5) = addr a.epoch := by
    simpa [argsList, IsCurrentOrPreviousEpoch.argsList, argReg] using hadm.argRegs 1 (by simp [argsList, IsCurrentOrPreviousEpoch.argsList])
  have hx2_arg : s0.readReg64 (.gpr 2#5) = addr a.current_time_ms := by
    simpa [argsList, IsCurrentOrPreviousEpoch.argsList, argReg] using hadm.argRegs 2 (by simp [argsList, IsCurrentOrPreviousEpoch.argsList])
  have hs10_x0 : s10.readReg64 (.gpr 0#5) = addr a.store := by
    rw [hs10_eq, advancePC_readReg64, writeReg64_readReg64_diff s9 21#5 0#5 _ (by decide), hs9_eq,
      advancePC_readReg64, writeReg64_readReg64_diff s8 20#5 0#5 _ (by decide), hs8_eq,
      advancePC_readReg64, writeReg64_readReg64_diff s7 19#5 0#5 _ (by decide), hs7_all_gpr 0#5 (by decide), hx0_arg]
  have hs10_x19 : s10.readReg64 (.gpr 19#5) = addr a.store := by
    rw [hs10_eq]; change (s9.writeReg64 (.gpr 21#5) (s9.readReg64 (.gpr 2#5))).readReg64 (.gpr 19#5) = _
    rw [writeReg64_readReg64_diff s9 21#5 19#5 _ (by decide), hs9_eq]
    change (s8.writeReg64 (.gpr 20#5) (s8.readReg64 (.gpr 1#5))).readReg64 (.gpr 19#5) = _
    rw [writeReg64_readReg64_diff s8 20#5 19#5 _ (by decide), hs8_eq]
    change (s7.writeReg64 (.gpr 19#5) (s7.readReg64 (.gpr 0#5))).readReg64 (.gpr 19#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), hs7_all_gpr 0#5 (by decide), hx0_arg]
  have hs10_x20 : s10.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [hs10_eq]; change (s9.writeReg64 (.gpr 21#5) (s9.readReg64 (.gpr 2#5))).readReg64 (.gpr 20#5) = _
    rw [writeReg64_readReg64_diff s9 21#5 20#5 _ (by decide), hs9_eq]
    change (s8.writeReg64 (.gpr 20#5) (s8.readReg64 (.gpr 1#5))).readReg64 (.gpr 20#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), hs8_eq]
    change (s7.writeReg64 (.gpr 19#5) (s7.readReg64 (.gpr 0#5))).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_diff s7 19#5 1#5 _ (by decide), hs7_all_gpr 1#5 (by decide), hx1_arg]
  have hs10_x21 : s10.readReg64 (.gpr 21#5) = addr a.current_time_ms := by
    rw [hs10_eq]; change (s9.writeReg64 (.gpr 21#5) (s9.readReg64 (.gpr 2#5))).readReg64 (.gpr 21#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), hs9_eq]
    change (s8.writeReg64 (.gpr 20#5) (s8.readReg64 (.gpr 1#5))).readReg64 (.gpr 2#5) = _
    rw [writeReg64_readReg64_diff s8 20#5 2#5 _ (by decide), hs8_eq]
    change (s7.writeReg64 (.gpr 19#5) (s7.readReg64 (.gpr 0#5))).readReg64 (.gpr 2#5) = _
    rw [writeReg64_readReg64_diff s7 19#5 2#5 _ (by decide), hs7_all_gpr 2#5 (by decide), hx2_arg]
  have hs10_x18 : s10.readReg64 (.gpr 18#5) = s0.readReg64 (argReg 18) := by
    rw [hs10_eq]; change (s9.writeReg64 (.gpr 21#5) (s9.readReg64 (.gpr 2#5))).readReg64 (.gpr 18#5) = _
    rw [writeReg64_readReg64_diff s9 21#5 18#5 _ (by decide), hs9_eq]
    change (s8.writeReg64 (.gpr 20#5) (s8.readReg64 (.gpr 1#5))).readReg64 (.gpr 18#5) = _
    rw [writeReg64_readReg64_diff s8 20#5 18#5 _ (by decide), hs8_eq]
    change (s7.writeReg64 (.gpr 19#5) (s7.readReg64 (.gpr 0#5))).readReg64 (.gpr 18#5) = _
    rw [writeReg64_readReg64_diff s7 19#5 18#5 _ (by decide), hs7_all_gpr 18#5 (by decide)]; rfl
  let evsTail := [e.mkEvent i7 s7, e.mkEvent i8 s8, e.mkEvent i9 s9]
  have hsegTail : DSeg e.prog e.mkEvent s7 s10 evsTail :=
    .step hs7_run hf7 rfl rfl rfl (.step hs8_run hf8 rfl rfl rfl (.step hs9_run hf9 rfl rfl rfl (.nil s10)))
  have hevTail : ∀ ev ∈ evsTail, ev.accesses = [] ∧ (s0.sp - ev.low).toNat ≤ 96 ∧ ev.target = none := by
    intro ev hev; simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> rw [hMk]
    · exact ⟨rfl, by dsimp only [mkEvent]; rw [hs7_sp]; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
    · exact ⟨rfl, by dsimp only [mkEvent]; rw [hs8_sp]; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
    · exact ⟨rfl, by dsimp only [mkEvent]; rw [hs9_sp]; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
  have hdb_tail : ∀ w, dataBytes e w evsTail = [] := fun w =>
    dataBytes_eq_nil_of_all e w evsTail fun ev hev => (hevTail ev hev).1
  have hs10_out : ∀ q, ¬Contract.stack e q → s10.mem.read8 q = s0.mem.read8 q := fun q hq => by
    rw [hs10_mem]; exact hs7_out q hq
  have hs10_perm : ∀ q, s10.mem.perm q = s0.mem.perm q := fun q => by rw [hs10_mem]; exact hs7_perm q
  have hs10_lazy : ∀ q, s0.mem.isLazyFree q = false → s10.mem.isLazyFree q = false := fun q hq => by
    rw [hs10_mem]; exact hs7_lazy q hq
  refine ⟨s10, evs7 ++ evsTail, dseg_append hseg7 hsegTail, hs10_run, hs10_pc, hs10_sp, hs10_out, hs10_perm, hs10_lazy,
    hProg ▸ hnot_stk_caller _ hs10_out hs10_perm hs10_lazy,
    hnot_stk_c1 _ hs10_out hs10_perm hs10_lazy,
    hs10_x0, hs10_x19, hs10_x20, hs10_x21, hs10_x18,
    hs10_mem ▸ hs7_r29, hs10_mem ▸ hs7_r30, hs10_mem ▸ hs7_r19, hs10_mem ▸ hs7_r20,
    hs10_mem ▸ hs7_r21, hs10_mem ▸ hs7_r22, hs10_mem ▸ hs7_r23, hs10_mem ▸ hs7_r24,
    hs10_mem ▸ hs7_r25, hs10_mem ▸ hs7_r26, hs10_mem ▸ hs7_r27, hs10_mem ▸ hs7_r28,
    by simp [hlen7, evsTail],
    by rw [dataBytes_append, hr7, hdb_tail false]; rfl,
    by rw [dataBytes_append, hw7, hdb_tail true]; rfl,
    fun ev hev => by
      rw [List.mem_append] at hev; rcases hev with h | h
      · exact hev7 ev h
      · exact (hevTail ev h).2⟩

private theorem caller_epilogue
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (c1Base : BitVec 64)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hMk : e.mkEvent = mkEvent)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base c1Base))
    (st : Arm64.State)
    (hst_run : st.status = .Running)
    (hst_pc : st.pc = e.base + BitVec.ofNat 64 (4 * 28))
    (hst_sp : st.sp = e.state.sp - 96#64)
    (_hst_mem_out : ∀ q, ¬Contract.stack e q → st.mem.read8 q = e.state.mem.read8 q)
    (hst_perm : ∀ q, st.mem.perm q = e.state.mem.perm q)
    (hst_lazy : ∀ q, e.state.mem.isLazyFree q = false → st.mem.isLazyFree q = false)
    (hst_load : e.prog.CodeLoaded st.mem)
    (hst_x18 : st.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hs29 : st.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 29))
    (hs30 : st.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 30))
    (hs19 : st.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 19))
    (hs20 : st.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 20))
    (hs21 : st.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 21))
    (hs22 : st.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 22))
    (hs23 : st.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 23))
    (hs24 : st.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 24))
    (hs25 : st.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 25))
    (hs26 : st.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 26))
    (hs27 : st.mem.read64 (e.state.sp - 16#64) = e.state.readReg64 (argReg 27))
    (hs28 : st.mem.read64 (e.state.sp - 8#64) = e.state.readReg64 (argReg 28)) :
    ∃ f evsEp,
      DWalk e.prog e.mkEvent 0 st f evsEp ∧
      f.status = .Running ∧
      f.mem = st.mem ∧
      f.readReg64 (argReg 0) = st.readReg64 (argReg 0) ∧
      Returned e f ∧
      evsEp.length = 7 ∧
      dataBytes e false evsEp = [] ∧
      dataBytes e true evsEp = [] ∧
      (∀ ev ∈ evsEp, (e.state.sp - ev.low).toNat ≤ 96 ∧ ev.target = none) := by
  let s0 := e.state
  have hsp16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 96 := hadm.stackBytes
  have hsp96 : 96 ≤ s0.sp.toNat := hadm.stackRoom
  have hspSub96_aligned : ∀ u : Arm64.State, u.sp = s0.sp - 96#64 → u.spAligned = true := by
    intro u hu; unfold Arm64.State.spAligned; rw [hu]; apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    have hlt := s0.sp.isLt
    have htn : (s0.sp - 96#64).toNat = s0.sp.toNat - 96 := by
      rw [BitVec.toNat_sub, show (96#64 : BitVec 64).toNat = 96 from rfl]; omega
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, htn, show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
  have hstackIn : ∀ k, 8 ≤ k → k ≤ 96 → ∀ j < 8, Contract.stack e (s0.sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    intro k hk1 hk2 j hj; unfold Contract.stack; rw [hsb]; exact bv_sub_off_add_lt s0.sp k j ⟨hk1, hk2⟩ hj hsp96
  have hcr_at : ∀ k, 8 ≤ k → k ≤ 96 → st.mem.canRead (s0.sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk1 hk2
    apply canRead_of_perm_mono hst_perm hst_lazy
    exact canRead8_of_canRead1 s0.mem _ fun j hj => (hadm.stackPerm _ (hstackIn k hk1 hk2 j hj)).1
  have hfetch_k : ∀ (u : Arm64.State) (k : Fin 35),
      u.mem = st.mem → u.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem u.mem u.pc = Arm64.decode ((linkedArr a.preset e.base c1Base)[k.val]'(by rw [linkedArr_size]; exact k.isLt)) := by
    intro u k hm hpc; rw [hProg, hpc, hm]
    exact fetch_word_at e.base (linkedArr a.preset e.base c1Base) st.mem (hProg ▸ hst_load) ⟨k.val, by rw [linkedArr_size]; exact k.isLt⟩
  have hdec := dec_common a.preset e.base c1Base
  -- Helper for ldp rt1, rt2, [sp, #off]
  have hldp_off_step : ∀ (u : Arm64.State) (idx : Fin 35) (rt1 rt2 : BitVec 5) (off k1 k2 : Nat),
      u.status = .Running → u.mem = st.mem → u.sp = s0.sp - 96#64 →
      u.pc = e.base + BitVec.ofNat 64 (4 * idx.val) →
      Arm64.decode ((linkedArr a.preset e.base c1Base)[idx.val]'(by rw [linkedArr_size]; exact idx.isLt)) =
        some (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset .sp (BitVec.ofNat 64 off))) →
      off ≤ 88 → k1 = 96 - off → k2 = 88 - off → 8 ≤ k2 → k1 ≤ 96 →
      rt1 ≠ 31#5 → rt2 ≠ 31#5 → rt1 ≠ rt2 →
      let ins := .ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset .sp (BitVec.ofNat 64 off))
      let u' := e.prog.evalInst ins u
      e.prog.fetchMem u.mem u.pc = some ins ∧
      u'.status = .Running ∧ u'.mem = st.mem ∧ u'.sp = s0.sp - 96#64 ∧
      u'.pc = e.base + BitVec.ofNat 64 (4 * (idx.val + 1)) ∧
      u'.readReg64 (.gpr rt1) = st.mem.read64 (s0.sp - BitVec.ofNat 64 k1) ∧
      u'.readReg64 (.gpr rt2) = st.mem.read64 (s0.sp - BitVec.ofNat 64 k2) ∧
      (∀ g : BitVec 5, g ≠ rt1 → g ≠ rt2 → u'.readReg64 (.gpr g) = u.readReg64 (.gpr g)) := by
    intro u idx rt1 rt2 off k1 k2 hrun hm hsp hpc hdi hoff hk1 hk2 hk2_ge hk1_le hrt1 hrt2 hne
    have hf : e.prog.fetchMem u.mem u.pc = some (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset .sp (BitVec.ofNat 64 off))) := by
      rw [← hdi]; exact hfetch_k u idx hm hpc
    have ha1 : u.sp + BitVec.ofNat 64 off = s0.sp - BitVec.ofNat 64 k1 := by
      rw [hsp, hk1]; exact bv_sub_add_eq s0.sp 96 off hsp96 (by omega)
    have ha2 : u.sp + BitVec.ofNat 64 off + 8#64 = s0.sp - BitVec.ofNat 64 k2 := by
      rw [ha1, hk1, hk2, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
      have h96 : 96 - off ≤ s0.sp.toNat := by omega
      rw [bv_sub_add_eq s0.sp (96 - off) 8 h96 (by omega), show 96 - off - 8 = 88 - off by omega]
    have heq : e.prog.evalInst (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset .sp (BitVec.ofNat 64 off))) u =
        (((u.writeReg64 (.gpr rt1) (st.mem.read64 (s0.sp - BitVec.ofNat 64 k1))).writeReg64
          (.gpr rt2) (st.mem.read64 (s0.sp - BitVec.ofNat 64 k2))).advancePC) := by
      dsimp only [Arm64.Program.evalInst]
      rw [step_ldp_sp_off rt1 rt2 (BitVec.ofNat 64 off) u (hspSub96_aligned u hsp)
        (by rw [hm, ha1]; exact hcr_at k1 (by omega) hk1_le)
        (by rw [hm, ha2]; exact hcr_at k2 hk2_ge (by omega)), hm, ha2, ha1]
    refine ⟨hf, by rw [heq]; exact hrun, by rw [heq]; exact hm, by rw [heq]; exact hsp, ?_, ?_, ?_, ?_⟩
    · rw [heq]; dsimp only [State.advancePC, State.writeReg64]
      rw [hpc, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
        ← BitVec.ofNat_add, show (4 * idx.val + 4 : Nat) = 4 * (idx.val + 1) by omega]
    · rw [heq]; change ((u.writeReg64 (.gpr rt1) (st.mem.read64 (s0.sp - BitVec.ofNat 64 k1))).writeReg64
          (.gpr rt2) (st.mem.read64 (s0.sp - BitVec.ofNat 64 k2))).readReg64 (.gpr rt1) = _
      rw [writeReg64_readReg64_diff _ _ _ _ hne, writeReg64_readReg64_same _ _ hrt1]
    · rw [heq]; change ((u.writeReg64 (.gpr rt1) (st.mem.read64 (s0.sp - BitVec.ofNat 64 k1))).writeReg64
          (.gpr rt2) (st.mem.read64 (s0.sp - BitVec.ofNat 64 k2))).readReg64 (.gpr rt2) = _
      rw [writeReg64_readReg64_same _ _ hrt2]
    · intro g hg1 hg2; rw [heq]
      change ((u.writeReg64 (.gpr rt1) (st.mem.read64 (s0.sp - BitVec.ofNat 64 k1))).writeReg64
          (.gpr rt2) (st.mem.read64 (s0.sp - BitVec.ofNat 64 k2))).readReg64 (.gpr g) = _
      rw [writeReg64_readReg64_diff _ _ _ _ hg2, writeReg64_readReg64_diff _ _ _ _ hg1]
  -- Step 28..32: ldp x27..x19
  obtain ⟨hf28, he29_run, he29_mem, he29_sp, he29_pc, he29_27, he29_28, he29_gpr⟩ :=
    hldp_off_step st ⟨28, by omega⟩ 27#5 28#5 80 16 8 hst_run rfl hst_sp hst_pc
      hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) rfl rfl (by omega) (by omega) (by decide) (by decide) (by decide)
  let e29 := e.prog.evalInst i28 st
  obtain ⟨hf29, he30_run, he30_mem, he30_sp, he30_pc, he30_25, he30_26, he30_gpr⟩ :=
    hldp_off_step e29 ⟨29, by omega⟩ 25#5 26#5 64 32 24 he29_run he29_mem he29_sp he29_pc
      hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) rfl rfl (by omega) (by omega) (by decide) (by decide) (by decide)
  let e30 := e.prog.evalInst i29 e29
  obtain ⟨hf30, he31_run, he31_mem, he31_sp, he31_pc, he31_23, he31_24, he31_gpr⟩ :=
    hldp_off_step e30 ⟨30, by omega⟩ 23#5 24#5 48 48 40 he30_run he30_mem he30_sp he30_pc
      hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) rfl rfl (by omega) (by omega) (by decide) (by decide) (by decide)
  let e31 := e.prog.evalInst i30 e30
  obtain ⟨hf31, he32_run, he32_mem, he32_sp, he32_pc, he32_21, he32_22, he32_gpr⟩ :=
    hldp_off_step e31 ⟨31, by omega⟩ 21#5 22#5 32 64 56 he31_run he31_mem he31_sp he31_pc
      hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) rfl rfl (by omega) (by omega) (by decide) (by decide) (by decide)
  let e32 := e.prog.evalInst i31 e31
  obtain ⟨hf32, he33_run, he33_mem, he33_sp, he33_pc, he33_19, he33_20, he33_gpr⟩ :=
    hldp_off_step e32 ⟨32, by omega⟩ 19#5 20#5 16 80 72 he32_run he32_mem he32_sp he32_pc
      hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) rfl rfl (by omega) (by omega) (by decide) (by decide) (by decide)
  let e33 := e.prog.evalInst i32 e32
  have he29_sp' : e29.sp = s0.sp - 96#64 := he29_sp
  have he30_sp' : e30.sp = s0.sp - 96#64 := he30_sp
  have he31_sp' : e31.sp = s0.sp - 96#64 := he31_sp
  have he32_sp' : e32.sp = s0.sp - 96#64 := he32_sp
  have he33_run' : e33.status = .Running := he33_run
  have he33_mem' : e33.mem = st.mem := he33_mem
  have he33_sp' : e33.sp = s0.sp - 96#64 := he33_sp
  have he33_pc' : e33.pc = e.base + BitVec.ofNat 64 (4 * 33) := he33_pc
  have he29_27' : e29.readReg64 (.gpr 27#5) = st.mem.read64 (s0.sp - 16#64) := he29_27
  have he29_28' : e29.readReg64 (.gpr 28#5) = st.mem.read64 (s0.sp - 8#64) := he29_28
  have he29_gpr' : ∀ g : BitVec 5, g ≠ 27#5 → g ≠ 28#5 → e29.readReg64 (.gpr g) = st.readReg64 (.gpr g) := he29_gpr
  have he30_25' : e30.readReg64 (.gpr 25#5) = st.mem.read64 (s0.sp - 32#64) := he30_25
  have he30_26' : e30.readReg64 (.gpr 26#5) = st.mem.read64 (s0.sp - 24#64) := he30_26
  have he30_gpr' : ∀ g : BitVec 5, g ≠ 25#5 → g ≠ 26#5 → e30.readReg64 (.gpr g) = e29.readReg64 (.gpr g) := he30_gpr
  have he31_23' : e31.readReg64 (.gpr 23#5) = st.mem.read64 (s0.sp - 48#64) := he31_23
  have he31_24' : e31.readReg64 (.gpr 24#5) = st.mem.read64 (s0.sp - 40#64) := he31_24
  have he31_gpr' : ∀ g : BitVec 5, g ≠ 23#5 → g ≠ 24#5 → e31.readReg64 (.gpr g) = e30.readReg64 (.gpr g) := he31_gpr
  have he32_21' : e32.readReg64 (.gpr 21#5) = st.mem.read64 (s0.sp - 64#64) := he32_21
  have he32_22' : e32.readReg64 (.gpr 22#5) = st.mem.read64 (s0.sp - 56#64) := he32_22
  have he32_gpr' : ∀ g : BitVec 5, g ≠ 21#5 → g ≠ 22#5 → e32.readReg64 (.gpr g) = e31.readReg64 (.gpr g) := he32_gpr
  have he33_19' : e33.readReg64 (.gpr 19#5) = st.mem.read64 (s0.sp - 80#64) := he33_19
  have he33_20' : e33.readReg64 (.gpr 20#5) = st.mem.read64 (s0.sp - 72#64) := he33_20
  have he33_gpr' : ∀ g : BitVec 5, g ≠ 19#5 → g ≠ 20#5 → e33.readReg64 (.gpr g) = e32.readReg64 (.gpr g) := he33_gpr
  -- Step 33: ldp x29, x30, [sp], #0x60
  have hf33 : e.prog.fetchMem e33.mem e33.pc = some i33 := by
    rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact hfetch_k e33 ⟨33, by omega⟩ he33_mem he33_pc
  let e34 := e.prog.evalInst i33 e33
  have he33_sp_add96 : e33.sp + 0x60#64 = s0.sp := by
    rw [he33_sp', show (0x60#64 : BitVec 64) = 96#64 from rfl, BitVec.sub_add_cancel]
  have he33_sp_add8 : e33.sp + 8#64 = s0.sp - 88#64 := by
    rw [he33_sp']; exact bv_sub_add_eq s0.sp 96 8 hsp96 (by omega)
  have he34_eq : e34 = ((((e33.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (st.mem.read64 (s0.sp - 96#64))).writeReg64
      (.gpr 30#5) (st.mem.read64 (s0.sp - 88#64))).advancePC) := by
    dsimp only [e34, Arm64.Program.evalInst, i33]
    rw [step_ldp_sp_post 29#5 30#5 0x60#64 e33 (hspSub96_aligned e33 he33_sp')
      (by rw [he33_mem', he33_sp']; exact hcr_at 96 (by omega) (by omega))
      (by rw [he33_mem', he33_sp_add8]; exact hcr_at 88 (by omega) (by omega)),
      he33_mem', he33_sp_add96, he33_sp_add8, he33_sp']
  have he34_run : e34.status = .Running := by rw [he34_eq]; exact he33_run'
  have he34_mem : e34.mem = st.mem := by rw [he34_eq]; exact he33_mem'
  have he34_sp : e34.sp = s0.sp := by rw [he34_eq]; rfl
  have he34_pc : e34.pc = e.base + BitVec.ofNat 64 (4 * 34) := by
    rw [he34_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [he33_pc', BitVec.add_assoc]; rfl
  have he34_gpr : ∀ k : BitVec 5, k ≠ 29#5 → k ≠ 30#5 → e34.readReg64 (.gpr k) = e33.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [he34_eq]
    change (((e33.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (st.mem.read64 (s0.sp - 96#64))).writeReg64
      (.gpr 30#5) (st.mem.read64 (s0.sp - 88#64))).readReg64 (.gpr k) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hk2, writeReg64_readReg64_diff _ _ _ _ hk1]; rfl
  have he34_29 : e34.readReg64 (.gpr 29#5) = s0.readReg64 (argReg 29) := by
    rw [he34_eq]
    change (((e33.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (st.mem.read64 (s0.sp - 96#64))).writeReg64
      (.gpr 30#5) (st.mem.read64 (s0.sp - 88#64))).readReg64 (.gpr 29#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide), hs29]
  have he34_30 : e34.readReg64 (.gpr 30#5) = s0.readReg64 (argReg 30) := by
    rw [he34_eq]
    change (((e33.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (st.mem.read64 (s0.sp - 96#64))).writeReg64
      (.gpr 30#5) (st.mem.read64 (s0.sp - 88#64))).readReg64 (.gpr 30#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), hs30]
  -- Step 34: ret
  have hf34 : e.prog.fetchMem e34.mem e34.pc = some i34 := by
    rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact hfetch_k e34 ⟨34, by omega⟩ he34_mem he34_pc
  let f := e.prog.evalInst i34 e34
  have hst34 := step_ret e.prog e34
  dsimp only [i34] at hst34
  obtain ⟨hf_pc, hf_mem, hf_run0, hf_sp, hf_regs⟩ := hst34
  have hf_run : (e.prog.evalInst i34 e34).status = .Running := by change (e.prog.evalInst (.ret (.gpr 30#5)) e34).status = .Running; rw [hf_run0, he34_run]
  let evsEp := [e.mkEvent i28 st, e.mkEvent i29 e29, e.mkEvent i30 e30,
    e.mkEvent i31 e31, e.mkEvent i32 e32, e.mkEvent i33 e33, e.mkEvent i34 e34]
  have hdw : DWalk e.prog e.mkEvent 0 st f evsEp := by
    refine dwalk_flat_step_eq hst_run hf28 rfl rfl rfl ?_
    refine dwalk_flat_step_eq he29_run hf29 rfl rfl rfl ?_
    refine dwalk_flat_step_eq he30_run hf30 rfl rfl rfl ?_
    refine dwalk_flat_step_eq he31_run hf31 rfl rfl rfl ?_
    refine dwalk_flat_step_eq he32_run hf32 rfl rfl rfl ?_
    refine dwalk_flat_step_eq he33_run hf33 rfl rfl rfl ?_
    exact .last he34_run hf34 rfl hf_run
  have hldp_acc : ∀ (u : Arm64.State) (ins : Arm64.Instr) (rt1 rt2 : BitVec 5) (off : BitVec 64)
      (hins : ins = .ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset .sp off))
      (k1 k2 : Nat) (hk1 : 8 ≤ k1 ∧ k1 ≤ 96) (hk2 : 8 ≤ k2 ∧ k2 ≤ 96)
      (ha1 : u.sp + off = s0.sp - BitVec.ofNat 64 k1) (ha2 : u.sp + off + 8#64 = s0.sp - BitVec.ofNat 64 k2),
      ∀ acc ∈ dataAccesses ins u, ∀ p ∈ acc.addresses, Contract.stack e p := by
    intro u ins rt1 rt2 off hins k1 k2 hk1 hk2 ha1 ha2 acc hacc p hp
    subst hins; simp only [dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · change p ∈ ({ write := false, address := u.sp + off, bytes := 8 } : DataAccess).addresses at hp
      rw [ha1] at hp; obtain ⟨j, hj, rfl⟩ := dataAccess_addresses_within_8 _ p hp; exact hstackIn k1 hk1.1 hk1.2 j hj
    · change p ∈ ({ write := false, address := u.sp + off + 8#64, bytes := 8 } : DataAccess).addresses at hp
      rw [ha2] at hp; obtain ⟨j, hj, rfl⟩ := dataAccess_addresses_within_8 _ p hp; exact hstackIn k2 hk2.1 hk2.2 j hj
  have hacc_stk : ∀ ev ∈ evsEp, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, Contract.stack e p := by
    intro ev hev acc hacc p hp
    simp only [evsEp, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hMk] at hacc
    · exact hldp_acc st i28 27#5 28#5 0x50#64 rfl 16 8 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by rw [hst_sp]; exact bv_sub_add_eq s0.sp 96 80 hsp96 (by omega))
        (by rw [hst_sp, bv_sub_add_eq s0.sp 96 80 hsp96 (by omega)]; exact bv_sub_add_eq s0.sp 16 8 (by omega) (by omega))
        acc hacc p hp
    · exact hldp_acc e29 i29 25#5 26#5 0x40#64 rfl 32 24 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by rw [he29_sp']; exact bv_sub_add_eq s0.sp 96 64 hsp96 (by omega))
        (by rw [he29_sp', bv_sub_add_eq s0.sp 96 64 hsp96 (by omega)]; exact bv_sub_add_eq s0.sp 32 8 (by omega) (by omega))
        acc hacc p hp
    · exact hldp_acc e30 i30 23#5 24#5 0x30#64 rfl 48 40 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by rw [he30_sp']; exact bv_sub_add_eq s0.sp 96 48 hsp96 (by omega))
        (by rw [he30_sp', bv_sub_add_eq s0.sp 96 48 hsp96 (by omega)]; exact bv_sub_add_eq s0.sp 48 8 (by omega) (by omega))
        acc hacc p hp
    · exact hldp_acc e31 i31 21#5 22#5 0x20#64 rfl 64 56 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by rw [he31_sp']; exact bv_sub_add_eq s0.sp 96 32 hsp96 (by omega))
        (by rw [he31_sp', bv_sub_add_eq s0.sp 96 32 hsp96 (by omega)]; exact bv_sub_add_eq s0.sp 64 8 (by omega) (by omega))
        acc hacc p hp
    · exact hldp_acc e32 i32 19#5 20#5 0x10#64 rfl 80 72 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by rw [he32_sp']; exact bv_sub_add_eq s0.sp 96 16 hsp96 (by omega))
        (by rw [he32_sp', bv_sub_add_eq s0.sp 96 16 hsp96 (by omega)]; exact bv_sub_add_eq s0.sp 80 8 (by omega) (by omega))
        acc hacc p hp
    · have hacc' : acc ∈ [⟨false, s0.sp - 96#64, 8⟩, ⟨false, s0.sp - 88#64, 8⟩] := by
        simp only [mkEvent, i33, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
          show e33.readReg64 .sp = e33.sp from rfl, Bool.false_eq_true, ↓reduceIte] at hacc
        rw [he33_sp_add8, he33_sp'] at hacc
        exact hacc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc'
      rcases hacc' with rfl | rfl
      · obtain ⟨j, hj, rfl⟩ := dataAccess_addresses_within_8 (s0.sp - 96#64) p hp; exact hstackIn 96 (by omega) (by omega) j hj
      · obtain ⟨j, hj, rfl⟩ := dataAccess_addresses_within_8 (s0.sp - 88#64) p hp; exact hstackIn 88 (by omega) (by omega) j hj
    · simp [mkEvent, i34, dataAccesses] at hacc
  have hret_f : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [f, i34]; change (e.prog.evalInst (.ret (.gpr 30#5)) e34).pc = e.state.readReg64 (argReg 30); rw [hf_pc, he34_30]
    · dsimp only [f, i34]; change (e.prog.evalInst (.ret (.gpr 30#5)) e34).sp = s0.sp; rw [hf_sp, he34_sp]
    · intro k hk1 hk2
      dsimp only [f, i34]; change (e.prog.evalInst (.ret (.gpr 30#5)) e34).readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (argReg k)
      rw [hf_regs]
      rcases (by omega : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
          k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [he34_gpr _ (by decide) (by decide), he33_19', hs19]
      · rw [he34_gpr _ (by decide) (by decide), he33_20', hs20]
      · rw [he34_gpr _ (by decide) (by decide), he33_gpr' _ (by decide) (by decide), he32_21', hs21]
      · rw [he34_gpr _ (by decide) (by decide), he33_gpr' _ (by decide) (by decide), he32_22', hs22]
      · rw [he34_gpr _ (by decide) (by decide), he33_gpr' _ (by decide) (by decide), he32_gpr' _ (by decide) (by decide), he31_23', hs23]
      · rw [he34_gpr _ (by decide) (by decide), he33_gpr' _ (by decide) (by decide), he32_gpr' _ (by decide) (by decide), he31_24', hs24]
      · rw [he34_gpr _ (by decide) (by decide), he33_gpr' _ (by decide) (by decide), he32_gpr' _ (by decide) (by decide),
          he31_gpr' _ (by decide) (by decide), he30_25', hs25]
      · rw [he34_gpr _ (by decide) (by decide), he33_gpr' _ (by decide) (by decide), he32_gpr' _ (by decide) (by decide),
          he31_gpr' _ (by decide) (by decide), he30_26', hs26]
      · rw [he34_gpr _ (by decide) (by decide), he33_gpr' _ (by decide) (by decide), he32_gpr' _ (by decide) (by decide),
          he31_gpr' _ (by decide) (by decide), he30_gpr' _ (by decide) (by decide), he29_27', hs27]
      · rw [he34_gpr _ (by decide) (by decide), he33_gpr' _ (by decide) (by decide), he32_gpr' _ (by decide) (by decide),
          he31_gpr' _ (by decide) (by decide), he30_gpr' _ (by decide) (by decide), he29_28', hs28]
      · exact he34_29
    · dsimp only [f, i34]; change (e.prog.evalInst (.ret (.gpr 30#5)) e34).readReg64 (.gpr 18#5) = s0.readReg64 (argReg 18)
      rw [hf_regs, he34_gpr _ (by decide) (by decide), he33_gpr' _ (by decide) (by decide),
        he32_gpr' _ (by decide) (by decide), he31_gpr' _ (by decide) (by decide),
        he30_gpr' _ (by decide) (by decide), he29_gpr' _ (by decide) (by decide)]
      exact hst_x18
  have hx0_f : f.readReg64 (argReg 0) = st.readReg64 (argReg 0) := by
    dsimp only [f, i34]; change (e.prog.evalInst (.ret (.gpr 30#5)) e34).readReg64 (.gpr 0#5) = st.readReg64 (.gpr 0#5)
    rw [hf_regs, he34_gpr _ (by decide) (by decide), he33_gpr' _ (by decide) (by decide),
      he32_gpr' _ (by decide) (by decide), he31_gpr' _ (by decide) (by decide),
      he30_gpr' _ (by decide) (by decide), he29_gpr' _ (by decide) (by decide)]
  refine ⟨f, evsEp, hdw, hf_run, by dsimp only [f, i34]; rw [hf_mem, he34_mem], hx0_f, hret_f, rfl,
    stack_dataBytes_nil e false evsEp hacc_stk, stack_dataBytes_nil e true evsEp hacc_stk, ?_⟩
  intro ev hev; simp only [evsEp, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hMk]
  · exact ⟨by dsimp only [mkEvent]; rw [hst_sp]; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
  · exact ⟨by dsimp only [mkEvent]; rw [he29_sp']; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
  · exact ⟨by dsimp only [mkEvent]; rw [he30_sp']; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
  · exact ⟨by dsimp only [mkEvent]; rw [he31_sp']; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
  · exact ⟨by dsimp only [mkEvent]; rw [he32_sp']; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
  · exact ⟨by dsimp only [mkEvent]; rw [he33_sp']; exact bv_sub_off_le_96 s0.sp 96 hsp96 (by omega), rfl⟩
  · exact ⟨by dsimp only [mkEvent]; rw [he34_sp]; simp [s0], rfl⟩

private theorem shift_lsr_zero_iff (x : Nat) (p : Preset) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x >>> (64 - log2SlotsPerEpoch p) = 0#64) ↔ x * slotsPerEpoch p < 2 ^ 64 := by
  have hpow : slotsPerEpoch p = 2 ^ log2SlotsPerEpoch p := slotsPerEpoch_eq_pow p
  have hsh : 64 - log2SlotsPerEpoch p < 64 := by cases p <;> decide
  have hmul_pow : 2 ^ (64 - log2SlotsPerEpoch p) * 2 ^ log2SlotsPerEpoch p = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by cases p <;> decide)]
  rw [hpow]
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.shiftRight_eq_div_pow, show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
    have hlt : x < 2 ^ (64 - log2SlotsPerEpoch p) := (Nat.div_eq_zero_iff.mp ht).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))
    calc x * 2 ^ log2SlotsPerEpoch p < 2 ^ (64 - log2SlotsPerEpoch p) * 2 ^ log2SlotsPerEpoch p :=
          Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      _ = 2 ^ 64 := hmul_pow
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow]
    have hlt : x < 2 ^ (64 - log2SlotsPerEpoch p) := by
      apply Nat.lt_of_not_le; intro h1
      have h2 := Nat.mul_le_mul_right (2 ^ log2SlotsPerEpoch p) h1
      rw [hmul_pow] at h2; omega
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl]
    exact Nat.div_eq_of_lt hlt

private theorem shift_lsl_eq (x : Nat) (p : Preset) (hx : x * slotsPerEpoch p < 2 ^ 64) :
    BitVec.ofNat 64 x <<< log2SlotsPerEpoch p = BitVec.ofNat 64 (x * slotsPerEpoch p) := by
  apply BitVec.eq_of_toNat_eq
  have hx64 : x < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right x (slotsPerEpoch_pos p)) hx
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hx, Nat.shiftLeft_eq, ← slotsPerEpoch_eq_pow]
  exact Nat.mod_eq_of_lt hx

private theorem check2_and_epilogue
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (c1Base : BitVec 64)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hMk : e.mkEvent = mkEvent)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base c1Base))
    (hReach2 : CallReach (e.base + 100#64) c1Base)
    (hc1Name : e.calleeName c1Base = "lantern_is_within_slot_range")
    (hc1NoStk : ∀ p, Within c1Base.toNat 136 p → ¬Contract.stack e p)
    (hstore_align : a.store % 8 = 0)
    (hstore_fit : Fits a.store STORE_FIXED)
    (hdur_nz : 0 < slotDurationMs m a.store)
    (hclk : a.current_time_ms + disparity m a.store < 2 ^ 64 - 1)
    (hep : a.epoch < 2 ^ 64)
    (hcur : a.current_time_ms < 2 ^ 64)
    (s : Arm64.State)
    (hs_run : s.status = .Running)
    (hs_pc : s.pc = e.base + BitVec.ofNat 64 (4 * 17))
    (hs_sp : s.sp = e.state.sp - 96#64)
    (hs_mem_out : ∀ q, ¬Contract.stack e q → s.mem.read8 q = e.state.mem.read8 q)
    (hs_perm : ∀ q, s.mem.perm q = e.state.mem.perm q)
    (hs_lazy : ∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false)
    (hs_load : e.prog.CodeLoaded s.mem)
    (hc1Load : (Arm64.Program.ofWords c1Base c1Words.toList).CodeLoaded s.mem)
    (hs_x18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hs_x19 : s.readReg64 (.gpr 19#5) = addr a.store)
    (hs_x20 : s.readReg64 (.gpr 20#5) = addr a.epoch)
    (hs_x21 : s.readReg64 (.gpr 21#5) = addr a.current_time_ms)
    (hs29 : s.mem.read64 (e.state.sp - 96#64) = e.state.readReg64 (argReg 29))
    (hs30 : s.mem.read64 (e.state.sp - 88#64) = e.state.readReg64 (argReg 30))
    (hs19 : s.mem.read64 (e.state.sp - 80#64) = e.state.readReg64 (argReg 19))
    (hs20 : s.mem.read64 (e.state.sp - 72#64) = e.state.readReg64 (argReg 20))
    (hs21 : s.mem.read64 (e.state.sp - 64#64) = e.state.readReg64 (argReg 21))
    (hs22 : s.mem.read64 (e.state.sp - 56#64) = e.state.readReg64 (argReg 22))
    (hs23 : s.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 23))
    (hs24 : s.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 24))
    (hs25 : s.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 25))
    (hs26 : s.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 26))
    (hs27 : s.mem.read64 (e.state.sp - 16#64) = e.state.readReg64 (argReg 27))
    (hs28 : s.mem.read64 (e.state.sp - 8#64) = e.state.readReg64 (argReg 28)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      f.status = .Running ∧
      (f.readReg64 (argReg 0)).toNat =
        (if a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 then
          IsWithinSlotRange.expectedFlag m
            ⟨a.store, (a.epoch + 1) * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩
         else 0) ∧
      (∀ q, ¬Contract.stack e q → f.mem.read8 q = e.state.mem.read8 q) ∧
      Returned e f ∧
      dataBytes e false evs =
        (((if 2 ^ 64 ≤ a.epoch + 1 then []
           else if 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset then []
           else iwsrReads (addr a.store) m a.store ((a.epoch + 1) * slotsPerEpoch a.preset)
             (slotsPerEpoch a.preset - 1) a.current_time_ms).flatMap DataAccess.addresses).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      dataBytes e true evs = [] ∧
      calls e evs =
        (if 2 ^ 64 ≤ a.epoch + 1 then []
         else if 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset then []
         else ["lantern_is_within_slot_range"]) ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 96) ∧
      evs.length =
        (if 2 ^ 64 ≤ a.epoch + 1 then 10
         else if 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset then 12
         else 17 + iwsrSteps m a.store ((a.epoch + 1) * slotsPerEpoch a.preset)
           (slotsPerEpoch a.preset - 1) a.current_time_ms) := by
  have hsp96 : 96 ≤ e.state.sp.toNat := hadm.stackRoom
  have hdec := dec_common a.preset e.base c1Base
  have hfetch_k : ∀ (u : Arm64.State) (k : Fin 35),
      u.mem = s.mem → u.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem u.mem u.pc = Arm64.decode ((linkedArr a.preset e.base c1Base)[k.val]'(by rw [linkedArr_size]; exact k.isLt)) := by
    intro u k hm hpc; rw [hProg, hpc, hm]
    exact fetch_word_at e.base (linkedArr a.preset e.base c1Base) s.mem (hProg ▸ hs_load) ⟨k.val, by rw [linkedArr_size]; exact k.isLt⟩
  -- Helper for tail mov x0, #0 -> epilogue
  have hret_zero : ∀ (st : Arm64.State) (evsPre : List Event),
      DSeg e.prog e.mkEvent s st evsPre →
      st.status = .Running → st.mem = s.mem → st.pc = e.base + BitVec.ofNat 64 (4 * 27) → st.sp = e.state.sp - 96#64 →
      st.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      (∀ ev ∈ evsPre, ev.accesses = [] ∧ (e.state.sp - ev.low).toNat ≤ 96 ∧ ev.target = none) →
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 s f evs ∧ f.status = .Running ∧
        (f.readReg64 (argReg 0)).toNat = 0 ∧
        (∀ q, ¬Contract.stack e q → f.mem.read8 q = e.state.mem.read8 q) ∧ Returned e f ∧
        dataBytes e false evs = [] ∧ dataBytes e true evs = [] ∧ calls e evs = [] ∧
        (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 96) ∧ evs.length = evsPre.length + 8 := by
    intro st evsPre hseg hrun hm hpc hsp hx18 hpre
    have hf27 : e.prog.fetchMem st.mem st.pc = some i27 := by
      rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact hfetch_k st ⟨27, by omega⟩ hm hpc
    let st1 := e.prog.evalInst i27 st
    have hst27 := step_movz e.prog 0#5 (by decide) 0#16 st
    have hst1_run : st1.status = .Running := by dsimp only [st1, i27]; rw [hst27.2.2.1]; exact hrun
    have hst1_mem : st1.mem = s.mem := by dsimp only [st1, i27]; rw [hst27.2.1, hm]
    have hst1_pc : st1.pc = e.base + BitVec.ofNat 64 (4 * 28) := by dsimp only [st1, i27]; rw [hst27.1, hpc, BitVec.add_assoc]; rfl
    have hst1_sp : st1.sp = e.state.sp - 96#64 := by dsimp only [st1, i27]; rw [hst27.2.2.2.1]; exact hsp
    have hst1_x0 : st1.readReg64 (argReg 0) = 0#64 := by
      dsimp only [st1, i27]; change (e.prog.evalInst (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) st).readReg64 (.gpr 0#5) = 0#64
      rw [hst27.2.2.2.2.1]; rfl
    have hst1_x18 : st1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      dsimp only [st1, i27]; change (e.prog.evalInst (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) st).readReg64 (.gpr 18#5) = _
      rw [hst27.2.2.2.2.2 _ (by decide)]; exact hx18
    obtain ⟨f, evsEp, hdwEp, hf_run, hf_mem, hf_x0, hret_f, hlenEp, hf_r, hf_w, hev_ep⟩ :=
      caller_epilogue e m a c1Base hadm hMk hProg st1 hst1_run hst1_pc hst1_sp
        (hst1_mem ▸ hs_mem_out) (hst1_mem ▸ hs_perm) (hst1_mem ▸ hs_lazy) (hst1_mem ▸ hs_load) hst1_x18
        (hst1_mem ▸ hs29) (hst1_mem ▸ hs30) (hst1_mem ▸ hs19) (hst1_mem ▸ hs20) (hst1_mem ▸ hs21) (hst1_mem ▸ hs22)
        (hst1_mem ▸ hs23) (hst1_mem ▸ hs24) (hst1_mem ▸ hs25) (hst1_mem ▸ hs26) (hst1_mem ▸ hs27) (hst1_mem ▸ hs28)
    have hseg1 := dseg_append hseg (.step hrun hf27 rfl rfl rfl (.nil st1))
    have hpre1 : ∀ ev ∈ evsPre ++ [e.mkEvent i27 st],
        ev.accesses = [] ∧ (e.state.sp - ev.low).toNat ≤ 96 ∧ ev.target = none := by
      intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h
      · exact hpre ev h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; rw [hMk]
        refine ⟨rfl, ?_, rfl⟩; rw [show (mkEvent i27 st).low = st.sp from rfl, hsp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega)
    have hdb_pre : ∀ w, dataBytes e w (evsPre ++ [e.mkEvent i27 st]) = [] := fun w =>
      dataBytes_eq_nil_of_all e w _ fun ev hev => (hpre1 ev hev).1
    refine ⟨f, (evsPre ++ [e.mkEvent i27 st]) ++ evsEp, dwalk_dseg_append hseg1 hdwEp, hf_run,
      by rw [hf_x0, hst1_x0]; rfl,
      fun q hq => by rw [hf_mem, hst1_mem]; exact hs_mem_out q hq,
      hret_f,
      by rw [dataBytes_append, hdb_pre false, hf_r]; rfl,
      by rw [dataBytes_append, hdb_pre true, hf_w]; rfl,
      calls_eq_nil_of_all e _ (fun ev hev => by
        rw [List.mem_append] at hev; rcases hev with h | h; exact (hpre1 ev h).2.2; exact (hev_ep ev h).2),
      fun ev hev => by rw [List.mem_append] at hev; rcases hev with h | h; exact (hpre1 ev h).2.1; exact (hev_ep ev h).1,
      by simp [List.length_append, hlenEp]⟩
  -- Step 17: adds x9, x20, #1
  have hf17 : e.prog.fetchMem s.mem s.pc = some i17 := by
    rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s ⟨17, by omega⟩ rfl hs_pc
  let s1 := e.prog.evalInst i17 s
  have hst17 : s1.pc = s.pc + 4#64 ∧ s1.mem = s.mem ∧ s1.status = s.status ∧ s1.sp = s.sp ∧
      s1.readReg64 (.gpr 9#5) = s.readReg64 (.gpr 20#5) + 1#64 ∧
      s1.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr 20#5)).toNat + 1) ∧
      (∀ k : BitVec 5, k ≠ 9#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k)) :=
    step_adds_imm1_gen e.prog 9#5 20#5 (by decide) s
  have hs1_run : s1.status = .Running := by rw [hst17.2.2.1]; exact hs_run
  have hs1_mem : s1.mem = s.mem := hst17.2.1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 18) := by rw [hst17.1, hs_pc, BitVec.add_assoc]; rfl
  have hs1_sp : s1.sp = e.state.sp - 96#64 := by rw [hst17.2.2.2.1]; exact hs_sp
  have hs1_x9 : s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (a.epoch + 1) := by
    rw [hst17.2.2.2.2.1, hs_x20]; unfold addr; rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have hs1_c : s1.pstate.c = decide (2 ^ 64 ≤ a.epoch + 1) := by
    rw [hst17.2.2.2.2.2.1, hs_x20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep]
  have hs1_x18 : s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    change s1.readReg64 (.gpr 18#5) = _; rw [hst17.2.2.2.2.2.2 _ (by decide)]; exact hs_x18
  have hs1_x19 : s1.readReg64 (.gpr 19#5) = addr a.store := by rw [hst17.2.2.2.2.2.2 _ (by decide), hs_x19]
  have hs1_x21 : s1.readReg64 (.gpr 21#5) = addr a.current_time_ms := by rw [hst17.2.2.2.2.2.2 _ (by decide), hs_x21]
  -- Step 18: b.hs +0x24 (to 27)
  have hf18 : e.prog.fetchMem s1.mem s1.pc = some i18 := by
    rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s1 ⟨18, by omega⟩ hs1_mem hs1_pc
  let s2 := e.prog.evalInst i18 s1
  have hst18 : s2.pc = (if s1.pstate.c then s1.pc + 0x24#64 else s1.pc + 4#64) ∧
      s2.mem = s1.mem ∧ s2.status = s1.status ∧ s2.sp = s1.sp ∧
      (∀ k : BitVec 5, s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k)) :=
    step_bCond_cs e.prog 0x24#64 s1
  have hs2_run : s2.status = .Running := by rw [hst18.2.2.1]; exact hs1_run
  have hs2_mem : s2.mem = s.mem := by rw [hst18.2.1, hs1_mem]
  have hs2_sp : s2.sp = e.state.sp - 96#64 := by rw [hst18.2.2.2.1]; exact hs1_sp
  have hs2_x9 : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (a.epoch + 1) := by rw [hst18.2.2.2.2, hs1_x9]
  have hs2_x18 : s2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    change s2.readReg64 (.gpr 18#5) = _; rw [hst18.2.2.2.2]; exact hs1_x18
  have hs2_x19 : s2.readReg64 (.gpr 19#5) = addr a.store := by rw [hst18.2.2.2.2, hs1_x19]
  have hs2_x21 : s2.readReg64 (.gpr 21#5) = addr a.current_time_ms := by rw [hst18.2.2.2.2, hs1_x21]
  have hseg2 : DSeg e.prog e.mkEvent s s2 [e.mkEvent i17 s, e.mkEvent i18 s1] :=
    .step hs_run hf17 rfl rfl rfl (.step hs1_run hf18 rfl rfl rfl (.nil s2))
  have hev2_ok : ∀ ev ∈ [e.mkEvent i17 s, e.mkEvent i18 s1],
      ev.accesses = [] ∧ (e.state.sp - ev.low).toNat ≤ 96 ∧ ev.target = none := by
    intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> rw [hMk]
    · exact ⟨rfl, by simp [mkEvent, hs_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
    · exact ⟨rfl, by simp [mkEvent, hs1_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
  by_cases hov_add : 2 ^ 64 ≤ a.epoch + 1
  · have hc_t : s1.pstate.c = true := by rw [hs1_c, decide_eq_true_iff]; exact hov_add
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 27) := by
      simp only [hst18.1, hc_t, ↓reduceIte, hs1_pc, BitVec.add_assoc]; rfl
    obtain ⟨f, evs, hdw, hf_run, hf_x0, hf_mem, hret_f, hf_r, hf_w, hf_c, hf_stk, hf_len⟩ :=
      hret_zero s2 _ hseg2 hs2_run hs2_mem hs2_pc hs2_sp hs2_x18 hev2_ok
    have hnc : ¬(a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64) := by omega
    refine ⟨f, evs, hdw, hf_run, by rw [hf_x0]; simp [hnc], hf_mem, hret_f,
      by rw [hf_r]; simp [hov_add], hf_w, by rw [hf_c]; simp [hov_add], hf_stk,
      by rw [hf_len]; simp [hov_add]⟩
  · have hep1_lt : a.epoch + 1 < 2 ^ 64 := Nat.lt_of_not_le hov_add
    have hc_f : s1.pstate.c = false := by rw [hs1_c, decide_eq_false_iff_not]; exact hov_add
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 19) := by
      simp only [hst18.1, hc_f, Bool.false_eq_true, ↓reduceIte, hs1_pc, BitVec.add_assoc]; rfl
    -- Step 19: lsr x10, x9, #(64 - S)
    have hf19 : e.prog.fetchMem s2.mem s2.pc = some (i19 a.preset) := by
      rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s2 ⟨19, by omega⟩ hs2_mem hs2_pc
    let s3 := e.prog.evalInst (i19 a.preset) s2
    have hst19 : s3.pc = s2.pc + 4#64 ∧ s3.mem = s2.mem ∧ s3.status = s2.status ∧ s3.sp = s2.sp ∧
        s3.readReg64 (.gpr 10#5) = s2.readReg64 (.gpr 9#5) >>> (64 - log2SlotsPerEpoch a.preset) ∧
        (∀ k : BitVec 5, k ≠ 10#5 → s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k)) :=
      step_ubfm_lsr e.prog 10#5 9#5 (by decide) (64 - log2SlotsPerEpoch a.preset) (by cases a.preset <;> first | left; decide | right; decide) s2
    have hs3_run : s3.status = .Running := by rw [hst19.2.2.1]; exact hs2_run
    have hs3_mem : s3.mem = s.mem := by rw [hst19.2.1, hs2_mem]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 20) := by rw [hst19.1, hs2_pc, BitVec.add_assoc]; rfl
    have hs3_sp : s3.sp = e.state.sp - 96#64 := by rw [hst19.2.2.2.1]; exact hs2_sp
    have hs3_x10 : s3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (a.epoch + 1) >>> (64 - log2SlotsPerEpoch a.preset) := by
      rw [hst19.2.2.2.2.1, hs2_x9]
    have hs3_x9 : s3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (a.epoch + 1) := by rw [hst19.2.2.2.2.2 _ (by decide), hs2_x9]
    have hs3_x18 : s3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      change s3.readReg64 (.gpr 18#5) = _; rw [hst19.2.2.2.2.2 _ (by decide)]; exact hs2_x18
    have hs3_x19 : s3.readReg64 (.gpr 19#5) = addr a.store := by rw [hst19.2.2.2.2.2 _ (by decide), hs2_x19]
    have hs3_x21 : s3.readReg64 (.gpr 21#5) = addr a.current_time_ms := by rw [hst19.2.2.2.2.2 _ (by decide), hs2_x21]
    -- Step 20: cbnz x10, +0x1c (to 27)
    have hf20 : e.prog.fetchMem s3.mem s3.pc = some i20 := by
      rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s3 ⟨20, by omega⟩ hs3_mem hs3_pc
    let s4 := e.prog.evalInst i20 s3
    have hst20 : s4.pc = (if s3.readReg64 (.gpr 10#5) ≠ 0#64 then s3.pc + 0x1c#64 else s3.pc + 4#64) ∧
        s4.mem = s3.mem ∧ s4.status = s3.status ∧ s4.sp = s3.sp ∧
        (∀ k : BitVec 5, s4.readReg64 (.gpr k) = s3.readReg64 (.gpr k)) :=
      step_cbnz e.prog 10#5 0x1c#64 s3
    have hs4_run : s4.status = .Running := by rw [hst20.2.2.1]; exact hs3_run
    have hs4_mem : s4.mem = s.mem := by rw [hst20.2.1, hs3_mem]
    have hs4_sp : s4.sp = e.state.sp - 96#64 := by rw [hst20.2.2.2.1]; exact hs3_sp
    have hs4_x9 : s4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (a.epoch + 1) := by rw [hst20.2.2.2.2, hs3_x9]
    have hs4_x18 : s4.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      change s4.readReg64 (.gpr 18#5) = _; rw [hst20.2.2.2.2]; exact hs3_x18
    have hs4_x19 : s4.readReg64 (.gpr 19#5) = addr a.store := by rw [hst20.2.2.2.2, hs3_x19]
    have hs4_x21 : s4.readReg64 (.gpr 21#5) = addr a.current_time_ms := by rw [hst20.2.2.2.2, hs3_x21]
    have hseg4 : DSeg e.prog e.mkEvent s s4 [e.mkEvent i17 s, e.mkEvent i18 s1, e.mkEvent (i19 a.preset) s2, e.mkEvent i20 s3] :=
      dseg_append hseg2 (.step hs2_run hf19 rfl rfl rfl (.step hs3_run hf20 rfl rfl rfl (.nil s4)))
    have hev4_ok : ∀ ev ∈ [e.mkEvent i17 s, e.mkEvent i18 s1, e.mkEvent (i19 a.preset) s2, e.mkEvent i20 s3],
        ev.accesses = [] ∧ (e.state.sp - ev.low).toNat ≤ 96 ∧ ev.target = none := by
      intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl <;> rw [hMk]
      · exact ⟨rfl, by simp [mkEvent, hs_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
      · exact ⟨rfl, by simp [mkEvent, hs1_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
      · exact ⟨rfl, by simp [mkEvent, hs2_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
      · exact ⟨rfl, by simp [mkEvent, hs3_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
    by_cases hov_mul : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset
    · have hx10_ne : s3.readReg64 (.gpr 10#5) ≠ 0#64 := by
        rw [hs3_x10]; intro h; rw [shift_lsr_zero_iff (a.epoch + 1) a.preset hep1_lt] at h; omega
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 27) := by
        simp only [hst20.1, hx10_ne, ne_eq, not_false_eq_true, ↓reduceIte, hs3_pc, BitVec.add_assoc]; rfl
      obtain ⟨f, evs, hdw, hf_run, hf_x0, hf_mem, hret_f, hf_r, hf_w, hf_c, hf_stk, hf_len⟩ :=
        hret_zero s4 _ hseg4 hs4_run hs4_mem hs4_pc hs4_sp hs4_x18 hev4_ok
      have hnc : ¬(a.epoch + 1 < 2 ^ 64 ∧ (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64) := by omega
      refine ⟨f, evs, hdw, hf_run, by rw [hf_x0]; simp [hnc], hf_mem, hret_f,
        by rw [hf_r]; simp [hov_add, hov_mul], hf_w, by rw [hf_c]; simp [hov_add, hov_mul], hf_stk,
        by rw [hf_len]; simp [hov_add, hov_mul]⟩
    · have hmul_lt : (a.epoch + 1) * slotsPerEpoch a.preset < 2 ^ 64 := Nat.lt_of_not_le hov_mul
      have hx10_z : s3.readReg64 (.gpr 10#5) = 0#64 := by
        rw [hs3_x10, shift_lsr_zero_iff (a.epoch + 1) a.preset hep1_lt]; exact hmul_lt
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
        simp only [hst20.1, hx10_z, ne_eq, not_true_eq_false, ↓reduceIte, hs3_pc, BitVec.add_assoc]; rfl
      -- Steps 21..24: mov x0,x19; lsl x1,x9,S; mov x2,R; mov x3,x21
      have hf21 : e.prog.fetchMem s4.mem s4.pc = some i21 := by
        rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s4 ⟨21, by omega⟩ hs4_mem hs4_pc
      let s5 := e.prog.evalInst i21 s4
      have hs5_eq : s5 = (s4.writeReg64 (.gpr 0#5) (s4.readReg64 (.gpr 19#5))).advancePC := by
        dsimp only [s5, Arm64.Program.evalInst, i21]; rw [step_orr_mov]
      have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
      have hs5_mem : s5.mem = s.mem := by rw [hs5_eq]; exact hs4_mem
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 22) := by rw [hs5_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs4_pc, BitVec.add_assoc]; rfl
      have hs5_sp : s5.sp = e.state.sp - 96#64 := by rw [hs5_eq]; exact hs4_sp
      have hf22 : e.prog.fetchMem s5.mem s5.pc = some (i22 a.preset) := by
        rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s5 ⟨22, by omega⟩ hs5_mem hs5_pc
      let s6 := e.prog.evalInst (i22 a.preset) s5
      have hst22 : s6.pc = s5.pc + 4#64 ∧ s6.mem = s5.mem ∧ s6.status = s5.status ∧ s6.sp = s5.sp ∧
          s6.readReg64 (.gpr 1#5) = s5.readReg64 (.gpr 9#5) <<< log2SlotsPerEpoch a.preset ∧
          (∀ k : BitVec 5, k ≠ 1#5 → s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k)) :=
        step_ubfm_lsl e.prog 1#5 9#5 (by decide) (log2SlotsPerEpoch a.preset) (by cases a.preset <;> first | left; decide | right; decide) s5
      have hs6_run : s6.status = .Running := by rw [hst22.2.2.1]; exact hs5_run
      have hs6_mem : s6.mem = s.mem := by rw [hst22.2.1, hs5_mem]
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 23) := by rw [hst22.1, hs5_pc, BitVec.add_assoc]; rfl
      have hs6_sp : s6.sp = e.state.sp - 96#64 := by rw [hst22.2.2.2.1]; exact hs5_sp
      have hf23 : e.prog.fetchMem s6.mem s6.pc = some (i23 a.preset) := by
        rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s6 ⟨23, by omega⟩ hs6_mem hs6_pc
      let s7 := e.prog.evalInst (i23 a.preset) s6
      have hst23 : s7.pc = s6.pc + 4#64 ∧ s7.mem = s6.mem ∧ s7.status = s6.status ∧ s7.sp = s6.sp ∧
          s7.readReg64 (.gpr 2#5) = (BitVec.ofNat 16 (slotsPerEpoch a.preset - 1)).zeroExtend 64 ∧
          (∀ k : BitVec 5, k ≠ 2#5 → s7.readReg64 (.gpr k) = s6.readReg64 (.gpr k)) :=
        step_movz e.prog 2#5 (by decide) (BitVec.ofNat 16 (slotsPerEpoch a.preset - 1)) s6
      have hs7_run : s7.status = .Running := by rw [hst23.2.2.1]; exact hs6_run
      have hs7_mem : s7.mem = s.mem := by rw [hst23.2.1, hs6_mem]
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 24) := by rw [hst23.1, hs6_pc, BitVec.add_assoc]; rfl
      have hs7_sp : s7.sp = e.state.sp - 96#64 := by rw [hst23.2.2.2.1]; exact hs6_sp
      have hf24 : e.prog.fetchMem s7.mem s7.pc = some i24 := by
        rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s7 ⟨24, by omega⟩ hs7_mem hs7_pc
      let s8 := e.prog.evalInst i24 s7
      have hs8_eq : s8 = (s7.writeReg64 (.gpr 3#5) (s7.readReg64 (.gpr 21#5))).advancePC := by
        dsimp only [s8, Arm64.Program.evalInst, i24]; rw [step_orr_mov]
      have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hs7_run
      have hs8_mem : s8.mem = s.mem := by rw [hs8_eq]; exact hs7_mem
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 25) := by rw [hs8_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs7_pc, BitVec.add_assoc]; rfl
      have hs8_sp : s8.sp = e.state.sp - 96#64 := by rw [hs8_eq]; exact hs7_sp
      -- Step 25: bl c1Base
      let blIns25 : Arm64.Instr := .bl (((callImm (e.base + 100#64) c1Base).signExtend 64) <<< 2)
      have hf25 : e.prog.fetchMem s8.mem s8.pc = some blIns25 := by
        rw [← dec_bl25 a.preset e.base c1Base]; exact hfetch_k s8 ⟨25, by omega⟩ hs8_mem hs8_pc
      let sCall := e.prog.evalInst blIns25 s8
      have hst25 : sCall.pc = s8.pc + (((callImm (e.base + 100#64) c1Base).signExtend 64) <<< 2) ∧
          sCall.mem = s8.mem ∧ sCall.status = s8.status ∧ sCall.sp = s8.sp ∧
          sCall.readReg64 (.gpr 30#5) = s8.pc + 4#64 ∧
          (∀ k : BitVec 5, k ≠ 30#5 → sCall.readReg64 (.gpr k) = s8.readReg64 (.gpr k)) :=
        step_bl e.prog (((callImm (e.base + 100#64) c1Base).signExtend 64) <<< 2) s8
      have hs8_pc100 : s8.pc = e.base + 100#64 := hs8_pc
      have hsC_run : sCall.status = .Running := by rw [hst25.2.2.1]; exact hs8_run
      have hsC_mem : sCall.mem = s.mem := by rw [hst25.2.1, hs8_mem]
      have hsC_pc : sCall.pc = c1Base := by
        rw [hst25.1, hs8_pc100, hReach2, BitVec.add_comm, BitVec.sub_add_cancel]
      have hsC_sp : sCall.sp = e.state.sp - 96#64 := by rw [hst25.2.2.2.1]; exact hs8_sp
      have hsC_lr : sCall.readReg64 (.gpr 30#5) = e.base + BitVec.ofNat 64 (4 * 26) := by
        rw [hst25.2.2.2.2.1, hs8_pc, BitVec.add_assoc]; rfl
      have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.store := by
        rw [hs5_eq]; rw [advancePC_readReg64, writeReg64_readReg64_same _ _ (by decide), hs4_x19]
      have hs5_x9 : s5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (a.epoch + 1) := by
        rw [hs5_eq]; rw [advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 9#5 _ (by decide), hs4_x9]
      have hs5_x21 : s5.readReg64 (.gpr 21#5) = addr a.current_time_ms := by
        rw [hs5_eq]; rw [advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 21#5 _ (by decide), hs4_x21]
      have hs5_x18 : s5.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18) := by
        rw [hs5_eq]; rw [advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 18#5 _ (by decide)]; exact hs4_x18
      have hsC_x0 : sCall.readReg64 (.gpr 0#5) = addr a.store := by
        rw [hst25.2.2.2.2.2 _ (by decide), hs8_eq]; rw [advancePC_readReg64, writeReg64_readReg64_diff _ 3#5 0#5 _ (by decide), hst23.2.2.2.2.2 _ (by decide),
          hst22.2.2.2.2.2 _ (by decide), hs5_x0]
      have hsC_x1 : sCall.readReg64 (.gpr 1#5) = addr ((a.epoch + 1) * slotsPerEpoch a.preset) := by
        rw [hst25.2.2.2.2.2 _ (by decide), hs8_eq]; rw [advancePC_readReg64, writeReg64_readReg64_diff _ 3#5 1#5 _ (by decide), hst23.2.2.2.2.2 _ (by decide),
          hst22.2.2.2.2.1, hs5_x9]
        exact shift_lsl_eq (a.epoch + 1) a.preset hmul_lt
      have hsC_x2 : sCall.readReg64 (.gpr 2#5) = addr (slotsPerEpoch a.preset - 1) := by
        rw [hst25.2.2.2.2.2 _ (by decide), hs8_eq]; rw [advancePC_readReg64, writeReg64_readReg64_diff _ 3#5 2#5 _ (by decide), hst23.2.2.2.2.1]; cases a.preset <;> decide
      have hsC_x3 : sCall.readReg64 (.gpr 3#5) = addr a.current_time_ms := by
        rw [hst25.2.2.2.2.2 _ (by decide), hs8_eq]; rw [advancePC_readReg64, writeReg64_readReg64_same _ _ (by decide), hst23.2.2.2.2.2 _ (by decide),
          hst22.2.2.2.2.2 _ (by decide), hs5_x21]
      have hsC_x18 : sCall.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        change sCall.readReg64 (.gpr 18#5) = _
        rw [hst25.2.2.2.2.2 _ (by decide), hs8_eq]; rw [advancePC_readReg64, writeReg64_readReg64_diff _ 3#5 18#5 _ (by decide), hst23.2.2.2.2.2 _ (by decide),
          hst22.2.2.2.2.2 _ (by decide), hs5_x18]
      obtain ⟨fc, evsC, hwC, hfc_run, hfc_mem, hfc_pc, hfc_sp, hfc_x0, _, hfc_x18, hevsC_acc, hevsC_len, hevsC_ev⟩ :=
        call_iwsr e m a c1Base ((a.epoch + 1) * slotsPerEpoch a.preset) (e.base + BitVec.ofNat 64 (4 * 26))
          hadm hc1Name hc1NoStk hstore_align hstore_fit hdur_nz hclk hmul_lt hcur sCall hsC_run hsC_pc hsC_sp
          (fun q hq => by rw [hsC_mem]; exact hs_mem_out q hq)
          (fun q => by rw [hsC_mem]; exact hs_perm q)
          (fun q hq => by rw [hsC_mem]; exact hs_lazy q hq)
          (hsC_mem ▸ hc1Load)
          hsC_x0 hsC_x1 hsC_x2 hsC_x3 hsC_lr
      -- Step 26: b +8 (to 28)
      have hf26 : e.prog.fetchMem fc.mem fc.pc = some i26 := by
        rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hfetch_k fc ⟨26, by omega⟩ (hfc_mem.trans hsC_mem) hfc_pc
      let stEp := e.prog.evalInst i26 fc
      have hst26 : stEp.pc = fc.pc + 8#64 ∧ stEp.mem = fc.mem ∧ stEp.status = fc.status ∧ stEp.sp = fc.sp ∧
          (∀ k : BitVec 5, stEp.readReg64 (.gpr k) = fc.readReg64 (.gpr k)) :=
        step_b e.prog 8#64 fc
      have hstEp_run : stEp.status = .Running := by rw [hst26.2.2.1]; exact hfc_run
      have hstEp_mem : stEp.mem = s.mem := by rw [hst26.2.1, hfc_mem, hsC_mem]
      have hstEp_pc : stEp.pc = e.base + BitVec.ofNat 64 (4 * 28) := by rw [hst26.1, hfc_pc, BitVec.add_assoc]; rfl
      have hstEp_sp : stEp.sp = e.state.sp - 96#64 := by rw [hst26.2.2.2.1]; exact hfc_sp.trans hsC_sp
      have hstEp_x0 : stEp.readReg64 (argReg 0) = fc.readReg64 (argReg 0) := by
        change stEp.readReg64 (.gpr 0#5) = fc.readReg64 (.gpr 0#5); rw [hst26.2.2.2.2]
      have hstEp_x18 : stEp.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        change stEp.readReg64 (.gpr 18#5) = _; rw [hst26.2.2.2.2]; exact hfc_x18.trans hsC_x18
      obtain ⟨f, evsEp, hdwEp, hf_run, hf_mem, hf_x0, hret_f, hlenEp, hf_r, hf_w, hev_ep⟩ :=
        caller_epilogue e m a c1Base hadm hMk hProg stEp hstEp_run hstEp_pc hstEp_sp
          (hstEp_mem ▸ hs_mem_out) (hstEp_mem ▸ hs_perm) (hstEp_mem ▸ hs_lazy) (hstEp_mem ▸ hs_load) hstEp_x18
          (hstEp_mem ▸ hs29) (hstEp_mem ▸ hs30) (hstEp_mem ▸ hs19) (hstEp_mem ▸ hs20) (hstEp_mem ▸ hs21) (hstEp_mem ▸ hs22)
          (hstEp_mem ▸ hs23) (hstEp_mem ▸ hs24) (hstEp_mem ▸ hs25) (hstEp_mem ▸ hs26) (hstEp_mem ▸ hs27) (hstEp_mem ▸ hs28)
      have hdwAfter : DWalk e.prog e.mkEvent 0 fc f (e.mkEvent i26 fc :: evsEp) :=
        dwalk_flat_step_eq hfc_run hf26 rfl rfl rfl hdwEp
      obtain ⟨evsC_mk, hwCLift0, hlenC_eq, haccC_eq, hTgtC, hLowC_eq⟩ :=
        ncwalk_compose_call_rel
          (base1 := c1Base) (base2 := e.base) (w1 := c1Words.toList) (w2 := linkedWords a.preset e.base c1Base)
          (mk1 := iwsrMkEv) (mk2 := e.mkEvent)
          (fun i u => by rw [hMk]; rfl) (fun i u => by rw [hMk]; rfl)
          (fun i u hnc _ => by rw [hMk]; exact mkEvent_target_none_of_not_isCall i u hnc)
          (k := 1) (by omega) hwC (fun ev hev => (hevsC_ev ev hev).2) (by simpa [← hProg] using hdwAfter)
      have hwCLift : DWalk e.prog e.mkEvent 1 sCall f (evsC_mk ++ (e.mkEvent i26 fc :: evsEp)) := by
        simpa [← hProg] using hwCLift0
      let evsMid := [e.mkEvent i21 s4, e.mkEvent (i22 a.preset) s5, e.mkEvent (i23 a.preset) s6, e.mkEvent i24 s7]
      have hseg8 : DSeg e.prog e.mkEvent s s8 ([e.mkEvent i17 s, e.mkEvent i18 s1, e.mkEvent (i19 a.preset) s2, e.mkEvent i20 s3] ++ evsMid) :=
        dseg_append hseg4 (.step hs4_run hf21 rfl rfl rfl (.step hs5_run hf22 rfl rfl rfl
          (.step hs6_run hf23 rfl rfl rfl (.step hs7_run hf24 rfl rfl rfl (.nil s8)))))
      have hdwFull := dseg_to_dwalk_call hseg8 hs8_run hf25 rfl rfl rfl hwCLift
      have hevs_mid_ok : ∀ ev ∈ [e.mkEvent i17 s, e.mkEvent i18 s1, e.mkEvent (i19 a.preset) s2, e.mkEvent i20 s3] ++ evsMid,
          ev.accesses = [] ∧ (e.state.sp - ev.low).toNat ≤ 96 ∧ ev.target = none := by
        intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h
        · exact hev4_ok ev h
        · simp only [evsMid, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl <;> rw [hMk]
          · exact ⟨rfl, by simp [mkEvent, hs4_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
          · exact ⟨rfl, by simp [mkEvent, hs5_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
          · exact ⟨rfl, by simp [mkEvent, hs6_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
          · exact ⟨rfl, by simp [mkEvent, hs7_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
      have hdb_pre : ∀ w, dataBytes e w ([e.mkEvent i17 s, e.mkEvent i18 s1, e.mkEvent (i19 a.preset) s2, e.mkEvent i20 s3] ++ evsMid) = [] := fun w =>
        dataBytes_eq_nil_of_all e w _ fun ev hev => (hevs_mid_ok ev hev).1
      have hdb_bl : ∀ w, dataBytes e w [e.mkEvent blIns25 s8] = [] := fun w =>
        dataBytes_eq_nil_of_all e w _ fun ev hev => by
          simp only [List.mem_singleton] at hev; subst hev; rw [hMk]; rfl
      have hdb_26 : ∀ w, dataBytes e w [e.mkEvent i26 fc] = [] := fun w =>
        dataBytes_eq_nil_of_all e w _ fun ev hev => by
          simp only [List.mem_singleton] at hev; subst hev; rw [hMk]; rfl
      have hf_all : ∀ da ∈ iwsrReads (addr a.store) m a.store ((a.epoch + 1) * slotsPerEpoch a.preset)
          (slotsPerEpoch a.preset - 1) a.current_time_ms, da.write = false :=
        iwsrReads_write_false (addr a.store) m a.store ((a.epoch + 1) * slotsPerEpoch a.preset)
          (slotsPerEpoch a.preset - 1) a.current_time_ms
      have hdb_C_r : dataBytes e false evsC_mk =
          (((iwsrReads (addr a.store) m a.store ((a.epoch + 1) * slotsPerEpoch a.preset)
              (slotsPerEpoch a.preset - 1) a.current_time_ms).flatMap DataAccess.addresses).filter
            fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
        unfold dataBytes; rw [haccC_eq, hevsC_acc]
        have hfilt_r : (iwsrReads (addr a.store) m a.store ((a.epoch + 1) * slotsPerEpoch a.preset)
            (slotsPerEpoch a.preset - 1) a.current_time_ms).filter (fun da => da.write == false) =
            iwsrReads (addr a.store) m a.store ((a.epoch + 1) * slotsPerEpoch a.preset)
              (slotsPerEpoch a.preset - 1) a.current_time_ms :=
          List.filter_eq_self.mpr (fun da hda => by simp [hf_all da hda])
        rw [hfilt_r]
      have hdb_C_w : dataBytes e true evsC_mk = [] := by
        unfold dataBytes; rw [haccC_eq, hevsC_acc]
        have hnil : (iwsrReads (addr a.store) m a.store ((a.epoch + 1) * slotsPerEpoch a.preset)
            (slotsPerEpoch a.preset - 1) a.current_time_ms).filter (fun da => da.write == true) = [] :=
          List.filter_eq_nil_iff.mpr fun da hda => by simp [hf_all da hda]
        rw [hnil]; rfl
      have hcalls_bl : calls e [e.mkEvent blIns25 s8] = ["lantern_is_within_slot_range"] := by
        have htgt : (e.mkEvent blIns25 s8).target = some c1Base := by
          rw [hMk]; simp only [mkEvent, blIns25]; rw [hs8_pc100, hReach2, BitVec.add_comm, BitVec.sub_add_cancel]
        simp [calls, htgt, hc1Name]
      have hcalls_26 : calls e [e.mkEvent i26 fc] = [] := by
        rw [calls, List.filterMap_cons, show (e.mkEvent i26 fc).target = none by rw [hMk]; rfl]; rfl
      have hcalls_pre := calls_eq_nil_of_all e _ (fun ev hev => (hevs_mid_ok ev hev).2.2)
      have hcalls_C := calls_eq_nil_of_all e evsC_mk hTgtC
      have hcalls_ep := calls_eq_nil_of_all e evsEp (fun ev hev => (hev_ep ev hev).2)
      have hlow_C : ∀ ev ∈ evsC_mk, (e.state.sp - ev.low).toNat ≤ 96 := by
        intro ev hev
        have hm : ev.low ∈ evsC_mk.map Event.low := List.mem_map_of_mem hev
        rw [hLowC_eq, List.mem_map] at hm
        obtain ⟨ev0, hev0, hlow0⟩ := hm
        rw [← hlow0, (hevsC_ev ev0 hev0).1, hsC_sp]
        exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega)
      refine ⟨f, _, hdwFull, hf_run, ?_, fun q hq => by rw [hf_mem, hstEp_mem]; exact hs_mem_out q hq, hret_f,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hf_x0, hstEp_x0, hfc_x0]; simp [hep1_lt, hmul_lt]
      · simp only [hov_add, hov_mul, ↓reduceIte]
        have hdb_rest : dataBytes e false (e.mkEvent blIns25 s8 :: (evsC_mk ++ e.mkEvent i26 fc :: evsEp)) =
            dataBytes e false evsC_mk ++ dataBytes e false evsEp := by
          rw [show (e.mkEvent blIns25 s8 :: (evsC_mk ++ e.mkEvent i26 fc :: evsEp)) =
              [e.mkEvent blIns25 s8] ++ (evsC_mk ++ ([e.mkEvent i26 fc] ++ evsEp)) by rfl]
          rw [dataBytes_append, hdb_bl false, List.nil_append, dataBytes_append, dataBytes_append, hdb_26 false, List.nil_append]
        rw [dataBytes_append, hdb_pre false, List.nil_append, hdb_rest, hdb_C_r, hf_r]
        simp
      · have hdb_restw : dataBytes e true (e.mkEvent blIns25 s8 :: (evsC_mk ++ e.mkEvent i26 fc :: evsEp)) =
            dataBytes e true evsC_mk ++ dataBytes e true evsEp := by
          rw [show (e.mkEvent blIns25 s8 :: (evsC_mk ++ e.mkEvent i26 fc :: evsEp)) =
              [e.mkEvent blIns25 s8] ++ (evsC_mk ++ ([e.mkEvent i26 fc] ++ evsEp)) by rfl]
          rw [dataBytes_append, hdb_bl true, List.nil_append, dataBytes_append, dataBytes_append, hdb_26 true, List.nil_append]
        rw [dataBytes_append, hdb_pre true, List.nil_append, hdb_restw, hdb_C_w, hf_w]; rfl
      · simp only [hov_add, hov_mul, ↓reduceIte]
        have hcalls_rest : calls e (e.mkEvent blIns25 s8 :: (evsC_mk ++ e.mkEvent i26 fc :: evsEp)) =
            ["lantern_is_within_slot_range"] ++ (calls e evsC_mk ++ calls e evsEp) := by
          rw [show (e.mkEvent blIns25 s8 :: (evsC_mk ++ e.mkEvent i26 fc :: evsEp)) =
              [e.mkEvent blIns25 s8] ++ (evsC_mk ++ ([e.mkEvent i26 fc] ++ evsEp)) by rfl]
          rw [calls_append, hcalls_bl, calls_append, calls_append, hcalls_26, List.nil_append]
        rw [calls_append, hcalls_pre, List.nil_append, hcalls_rest, hcalls_C, hcalls_ep]
        simp
      · intro ev hev
        rw [List.mem_append] at hev
        rcases hev with h | h
        · exact (hevs_mid_ok ev h).2.1
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · rw [hMk]; simp only [mkEvent]; rw [hs8_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega)
          · simp only [List.mem_append, List.mem_cons] at h
            rcases h with h | rfl | h
            · exact hlow_C ev h
            · rw [hMk]; simp only [mkEvent]; rw [hfc_sp, hsC_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega)
            · exact (hev_ep ev h).1
      · simp only [hov_add, hov_mul, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
          evsMid, hlenC_eq, hevsC_len, hlenEp]
        omega

set_option maxHeartbeats 1600000 in
private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hBaseAdm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hCalleePreset : HasCalleePreset e a.preset)
    (hentry : spec.entry m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      f.status = .Running ∧
      (f.readReg64 (argReg 0)).toNat = expectedFlag m a ∧
      (∀ q, ¬Contract.stack e q → f.mem.read8 q = e.state.mem.read8 q) ∧
      Returned e f ∧
      dataBytes e false evs =
        (((expectedReads (addr a.store) m a).flatMap DataAccess.addresses).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      dataBytes e true evs = [] ∧
      calls e evs = expectedCalls m a ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 96) ∧
      evs.length = expectedSteps m a := by
  have hsp96 : 96 ≤ e.state.sp.toNat := hBaseAdm.stackRoom
  obtain ⟨hText, hOff, hMk, c1Base, hProg, hReach1, hReach2, hc1Name, hc1Load, hc1NoStk⟩ := hCalleePreset
  obtain ⟨hstore_align, hstore_fit, hep, hcur, hdur_nz, hclk⟩ := hentry
  obtain ⟨s10, evsPro, hsegPro, hs10_run, hs10_pc, hs10_sp, hs10_out, hs10_perm, hs10_lazy,
      hs10_load, hc1Load10, hs10_x0, hs10_x19, hs10_x20, hs10_x21, hs10_x18,
      hs10_29, hs10_30, hs10_19, hs10_20, hs10_21, hs10_22, hs10_23, hs10_24, hs10_25, hs10_26, hs10_27, hs10_28,
      hlenPro, hreadsPro, hwritesPro, hevPro⟩ :=
    caller_prologue e m a c1Base hBaseAdm hText hMk hOff hProg hc1Load hc1NoStk
  have hdec := dec_common a.preset e.base c1Base
  have hfetch_k : ∀ (u : Arm64.State) (k : Fin 35),
      u.mem = s10.mem → u.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem u.mem u.pc = Arm64.decode ((linkedArr a.preset e.base c1Base)[k.val]'(by rw [linkedArr_size]; exact k.isLt)) := by
    intro u k hm hpc; rw [hProg, hpc, hm]
    exact fetch_word_at e.base (linkedArr a.preset e.base c1Base) s10.mem (hProg ▸ hs10_load) ⟨k.val, by rw [linkedArr_size]; exact k.isLt⟩
  -- Step 10: lsr x9, x20, #(64 - S)
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some (i10 a.preset) := by
    rw [← hdec.2.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s10 ⟨10, by omega⟩ rfl hs10_pc
  let s11 := e.prog.evalInst (i10 a.preset) s10
  have hst10 : s11.pc = s10.pc + 4#64 ∧ s11.mem = s10.mem ∧ s11.status = s10.status ∧ s11.sp = s10.sp ∧
      s11.readReg64 (.gpr 9#5) = s10.readReg64 (.gpr 20#5) >>> (64 - log2SlotsPerEpoch a.preset) ∧
      (∀ k : BitVec 5, k ≠ 9#5 → s11.readReg64 (.gpr k) = s10.readReg64 (.gpr k)) :=
    step_ubfm_lsr e.prog 9#5 20#5 (by decide) (64 - log2SlotsPerEpoch a.preset) (by cases a.preset <;> first | left; decide | right; decide) s10
  have hs11_run : s11.status = .Running := by rw [hst10.2.2.1]; exact hs10_run
  have hs11_mem : s11.mem = s10.mem := hst10.2.1
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by rw [hst10.1, hs10_pc, BitVec.add_assoc]; rfl
  have hs11_sp : s11.sp = e.state.sp - 96#64 := by rw [hst10.2.2.2.1]; exact hs10_sp
  have hs11_x9 : s11.readReg64 (.gpr 9#5) = BitVec.ofNat 64 a.epoch >>> (64 - log2SlotsPerEpoch a.preset) := by
    rw [hst10.2.2.2.2.1, hs10_x20]
  have hs11_x18 : s11.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    change s11.readReg64 (.gpr 18#5) = _; rw [hst10.2.2.2.2.2 _ (by decide)]; exact hs10_x18
  have hs11_x0 : s11.readReg64 (.gpr 0#5) = addr a.store := by rw [hst10.2.2.2.2.2 _ (by decide), hs10_x0]
  have hs11_x19 : s11.readReg64 (.gpr 19#5) = addr a.store := by rw [hst10.2.2.2.2.2 _ (by decide), hs10_x19]
  have hs11_x20 : s11.readReg64 (.gpr 20#5) = addr a.epoch := by rw [hst10.2.2.2.2.2 _ (by decide), hs10_x20]
  have hs11_x21 : s11.readReg64 (.gpr 21#5) = addr a.current_time_ms := by rw [hst10.2.2.2.2.2 _ (by decide), hs10_x21]
  -- Step 11: cbnz x9, +0x18 (to 17)
  have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
    rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s11 ⟨11, by omega⟩ hs11_mem hs11_pc
  let s12 := e.prog.evalInst i11 s11
  have hst11 : s12.pc = (if s11.readReg64 (.gpr 9#5) ≠ 0#64 then s11.pc + 0x18#64 else s11.pc + 4#64) ∧
      s12.mem = s11.mem ∧ s12.status = s11.status ∧ s12.sp = s11.sp ∧
      (∀ k : BitVec 5, s12.readReg64 (.gpr k) = s11.readReg64 (.gpr k)) :=
    step_cbnz e.prog 9#5 0x18#64 s11
  have hs12_run : s12.status = .Running := by rw [hst11.2.2.1]; exact hs11_run
  have hs12_mem : s12.mem = s10.mem := by rw [hst11.2.1, hs11_mem]
  have hs12_sp : s12.sp = e.state.sp - 96#64 := by rw [hst11.2.2.2.1]; exact hs11_sp
  have hs12_x18 : s12.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    change s12.readReg64 (.gpr 18#5) = _; rw [hst11.2.2.2.2]; exact hs11_x18
  have hs12_x0 : s12.readReg64 (.gpr 0#5) = addr a.store := by rw [hst11.2.2.2.2, hs11_x0]
  have hs12_x19 : s12.readReg64 (.gpr 19#5) = addr a.store := by rw [hst11.2.2.2.2, hs11_x19]
  have hs12_x20 : s12.readReg64 (.gpr 20#5) = addr a.epoch := by rw [hst11.2.2.2.2, hs11_x20]
  have hs12_x21 : s12.readReg64 (.gpr 21#5) = addr a.current_time_ms := by rw [hst11.2.2.2.2, hs11_x21]
  have hexp_eq := @expectedFlag_eq_shortCircuit m a hep hcur hdur_nz (by omega)
  by_cases hov1 : 2 ^ 64 ≤ a.epoch * slotsPerEpoch a.preset
  · have hx9_ne : s11.readReg64 (.gpr 9#5) ≠ 0#64 := by
      rw [hs11_x9]; intro h; rw [shift_lsr_zero_iff a.epoch a.preset hep] at h; omega
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
      simp only [hst11.1, hx9_ne, ne_eq, not_false_eq_true, ↓reduceIte, hs11_pc, BitVec.add_assoc]; rfl
    obtain ⟨f, evs2, hdw2, hf_run, hf_x0, hf_mem, hret_f, hf2_r, hf2_w, hf2_c, hf2_stk, hf2_len⟩ :=
      check2_and_epilogue e m a c1Base hBaseAdm hMk hProg hReach2 hc1Name hc1NoStk
        hstore_align hstore_fit hdur_nz hclk hep hcur s12 hs12_run hs12_pc hs12_sp
        (hs12_mem ▸ hs10_out) (hs12_mem ▸ hs10_perm) (hs12_mem ▸ hs10_lazy) (hs12_mem ▸ hs10_load)
        (hs12_mem ▸ hc1Load10) hs12_x18 hs12_x19 hs12_x20 hs12_x21
        (hs12_mem ▸ hs10_29) (hs12_mem ▸ hs10_30) (hs12_mem ▸ hs10_19) (hs12_mem ▸ hs10_20)
        (hs12_mem ▸ hs10_21) (hs12_mem ▸ hs10_22) (hs12_mem ▸ hs10_23) (hs12_mem ▸ hs10_24)
        (hs12_mem ▸ hs10_25) (hs12_mem ▸ hs10_26) (hs12_mem ▸ hs10_27) (hs12_mem ▸ hs10_28)
    have hseg := dseg_append hsegPro (.step hs10_run hf10 rfl rfl rfl (.step hs11_run hf11 rfl rfl rfl (.nil s12)))
    have hdb10 : ∀ w, dataBytes e w [e.mkEvent (i10 a.preset) s10, e.mkEvent i11 s11] = [] := fun w =>
      dataBytes_eq_nil_of_all e w _ fun ev hev => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> rw [hMk] <;> rfl
    have hcalls_pro := calls_eq_nil_of_all e evsPro (fun ev hev => (hevPro ev hev).2)
    have hcalls10 : calls e [e.mkEvent (i10 a.preset) s10, e.mkEvent i11 s11] = [] :=
      calls_eq_nil_of_all e _ fun ev hev => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> rw [hMk] <;> rfl
    have hpre_stk : ∀ ev ∈ evsPro ++ [e.mkEvent (i10 a.preset) s10, e.mkEvent i11 s11], (e.state.sp - ev.low).toNat ≤ 96 := by
      intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h
      · exact (hevPro ev h).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rw [hMk]
        · dsimp only [mkEvent]; rw [hs10_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega)
        · dsimp only [mkEvent]; rw [hs11_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega)
    have hlt_false : ¬(a.epoch * slotsPerEpoch a.preset < 2 ^ 64) := Nat.not_lt.mpr hov1
    refine ⟨f, _, dwalk_dseg_append hseg hdw2, hf_run, ?_, hf_mem, hret_f, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf_x0, hexp_eq]; simp [hlt_false]
    · simp only [expectedReads, hov1, ↓reduceIte]
      rw [dataBytes_append, dataBytes_append, hreadsPro, hdb10 false, hf2_r]
      simp
    · rw [dataBytes_append, dataBytes_append, hwritesPro, hdb10 true, hf2_w]; rfl
    · simp only [expectedCalls, hov1, ↓reduceIte]
      rw [calls_append, calls_append, hcalls_pro, hcalls10, hf2_c]
      simp
    · intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h; exact hpre_stk ev h; exact hf2_stk ev h
    · simp only [expectedSteps, hov1, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
        hlenPro, hf2_len]
      by_cases h1 : 2 ^ 64 ≤ a.epoch + 1
      · simp [h1]
      · by_cases h2 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;> simp [h1, h2] <;> omega
  · have hmul1_lt : a.epoch * slotsPerEpoch a.preset < 2 ^ 64 := Nat.lt_of_not_le hov1
    have hx9_z : s11.readReg64 (.gpr 9#5) = 0#64 := by
      rw [hs11_x9, shift_lsr_zero_iff a.epoch a.preset hep]; exact hmul1_lt
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
      simp only [hst11.1, hx9_z, ne_eq, not_true_eq_false, ↓reduceIte, hs11_pc, BitVec.add_assoc]; rfl
    -- Steps 12..14: lsl x1,x20,S; mov x2,R; mov x3,x21
    have hf12 : e.prog.fetchMem s12.mem s12.pc = some (i12 a.preset) := by
      rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s12 ⟨12, by omega⟩ hs12_mem hs12_pc
    let s13 := e.prog.evalInst (i12 a.preset) s12
    have hst12 : s13.pc = s12.pc + 4#64 ∧ s13.mem = s12.mem ∧ s13.status = s12.status ∧ s13.sp = s12.sp ∧
        s13.readReg64 (.gpr 1#5) = s12.readReg64 (.gpr 20#5) <<< log2SlotsPerEpoch a.preset ∧
        (∀ k : BitVec 5, k ≠ 1#5 → s13.readReg64 (.gpr k) = s12.readReg64 (.gpr k)) :=
      step_ubfm_lsl e.prog 1#5 20#5 (by decide) (log2SlotsPerEpoch a.preset) (by cases a.preset <;> first | left; decide | right; decide) s12
    have hs13_run : s13.status = .Running := by rw [hst12.2.2.1]; exact hs12_run
    have hs13_mem : s13.mem = s10.mem := by rw [hst12.2.1, hs12_mem]
    have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 13) := by rw [hst12.1, hs12_pc, BitVec.add_assoc]; rfl
    have hs13_sp : s13.sp = e.state.sp - 96#64 := by rw [hst12.2.2.2.1]; exact hs12_sp
    have hf13 : e.prog.fetchMem s13.mem s13.pc = some (i13 a.preset) := by
      rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s13 ⟨13, by omega⟩ hs13_mem hs13_pc
    let s14 := e.prog.evalInst (i13 a.preset) s13
    have hst13 : s14.pc = s13.pc + 4#64 ∧ s14.mem = s13.mem ∧ s14.status = s13.status ∧ s14.sp = s13.sp ∧
        s14.readReg64 (.gpr 2#5) = (BitVec.ofNat 16 (slotsPerEpoch a.preset - 1)).zeroExtend 64 ∧
        (∀ k : BitVec 5, k ≠ 2#5 → s14.readReg64 (.gpr k) = s13.readReg64 (.gpr k)) :=
      step_movz e.prog 2#5 (by decide) (BitVec.ofNat 16 (slotsPerEpoch a.preset - 1)) s13
    have hs14_run : s14.status = .Running := by rw [hst13.2.2.1]; exact hs13_run
    have hs14_mem : s14.mem = s10.mem := by rw [hst13.2.1, hs13_mem]
    have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (4 * 14) := by rw [hst13.1, hs13_pc, BitVec.add_assoc]; rfl
    have hs14_sp : s14.sp = e.state.sp - 96#64 := by rw [hst13.2.2.2.1]; exact hs13_sp
    have hf14 : e.prog.fetchMem s14.mem s14.pc = some i14 := by
      rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfetch_k s14 ⟨14, by omega⟩ hs14_mem hs14_pc
    let s15 := e.prog.evalInst i14 s14
    have hs15_eq : s15 = (s14.writeReg64 (.gpr 3#5) (s14.readReg64 (.gpr 21#5))).advancePC := by
      dsimp only [s15, Arm64.Program.evalInst, i14]; rw [step_orr_mov]
    have hs15_run : s15.status = .Running := by rw [hs15_eq]; exact hs14_run
    have hs15_mem : s15.mem = s10.mem := by rw [hs15_eq]; exact hs14_mem
    have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 (4 * 15) := by rw [hs15_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs14_pc, BitVec.add_assoc]; rfl
    have hs15_sp : s15.sp = e.state.sp - 96#64 := by rw [hs15_eq]; exact hs14_sp
    -- Step 15: bl c1Base
    let blIns15 : Arm64.Instr := .bl (((callImm (e.base + 60#64) c1Base).signExtend 64) <<< 2)
    have hf15 : e.prog.fetchMem s15.mem s15.pc = some blIns15 := by
      rw [← dec_bl15 a.preset e.base c1Base]; exact hfetch_k s15 ⟨15, by omega⟩ hs15_mem hs15_pc
    let sCall1 := e.prog.evalInst blIns15 s15
    have hst15 : sCall1.pc = s15.pc + (((callImm (e.base + 60#64) c1Base).signExtend 64) <<< 2) ∧
        sCall1.mem = s15.mem ∧ sCall1.status = s15.status ∧ sCall1.sp = s15.sp ∧
        sCall1.readReg64 (.gpr 30#5) = s15.pc + 4#64 ∧
        (∀ k : BitVec 5, k ≠ 30#5 → sCall1.readReg64 (.gpr k) = s15.readReg64 (.gpr k)) :=
      step_bl e.prog (((callImm (e.base + 60#64) c1Base).signExtend 64) <<< 2) s15
    have hs15_pc60 : s15.pc = e.base + 60#64 := hs15_pc
    have hsC1_run : sCall1.status = .Running := by rw [hst15.2.2.1]; exact hs15_run
    have hsC1_mem : sCall1.mem = s10.mem := by rw [hst15.2.1, hs15_mem]
    have hsC1_pc : sCall1.pc = c1Base := by
      rw [hst15.1, hs15_pc60, hReach1, BitVec.add_comm, BitVec.sub_add_cancel]
    have hsC1_sp : sCall1.sp = e.state.sp - 96#64 := by rw [hst15.2.2.2.1]; exact hs15_sp
    have hsC1_lr : sCall1.readReg64 (.gpr 30#5) = e.base + BitVec.ofNat 64 (4 * 16) := by
      rw [hst15.2.2.2.2.1, hs15_pc, BitVec.add_assoc]; rfl
    have hsC1_x0 : sCall1.readReg64 (.gpr 0#5) = addr a.store := by
      rw [hst15.2.2.2.2.2 _ (by decide), hs15_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 3#5 0#5 _ (by decide),
        hst13.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.2 _ (by decide), hs12_x0]
    have hsC1_x1 : sCall1.readReg64 (.gpr 1#5) = addr (a.epoch * slotsPerEpoch a.preset) := by
      rw [hst15.2.2.2.2.2 _ (by decide), hs15_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 3#5 1#5 _ (by decide),
        hst13.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.1, hs12_x20]
      exact shift_lsl_eq a.epoch a.preset hmul1_lt
    have hsC1_x2 : sCall1.readReg64 (.gpr 2#5) = addr (slotsPerEpoch a.preset - 1) := by
      rw [hst15.2.2.2.2.2 _ (by decide), hs15_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 3#5 2#5 _ (by decide),
        hst13.2.2.2.2.1]; cases a.preset <;> decide
    have hsC1_x3 : sCall1.readReg64 (.gpr 3#5) = addr a.current_time_ms := by
      rw [hst15.2.2.2.2.2 _ (by decide), hs15_eq, advancePC_readReg64,
        writeReg64_readReg64_same _ _ (by decide),
        hst13.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.2 _ (by decide), hs12_x21]
    have hsC1_x18 : sCall1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      change sCall1.readReg64 (.gpr 18#5) = _
      rw [hst15.2.2.2.2.2 _ (by decide), hs15_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 3#5 18#5 _ (by decide),
        hst13.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.2 _ (by decide)]
      exact hs12_x18
    have hsC1_x19 : sCall1.readReg64 (.gpr 19#5) = addr a.store := by
      rw [hst15.2.2.2.2.2 _ (by decide), hs15_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 3#5 19#5 _ (by decide),
        hst13.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.2 _ (by decide), hs12_x19]
    have hsC1_x20 : sCall1.readReg64 (.gpr 20#5) = addr a.epoch := by
      rw [hst15.2.2.2.2.2 _ (by decide), hs15_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 3#5 20#5 _ (by decide),
        hst13.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.2 _ (by decide), hs12_x20]
    have hsC1_x21 : sCall1.readReg64 (.gpr 21#5) = addr a.current_time_ms := by
      rw [hst15.2.2.2.2.2 _ (by decide), hs15_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 3#5 21#5 _ (by decide),
        hst13.2.2.2.2.2 _ (by decide), hst12.2.2.2.2.2 _ (by decide), hs12_x21]
    obtain ⟨fc1, evsC1, hwC1, hfc1_run, hfc1_mem, hfc1_pc, hfc1_sp, hfc1_x0, hfc1_cs, hfc1_x18,
        hevsC1_acc, hevsC1_len, hevsC1_ev⟩ :=
      call_iwsr e m a c1Base (a.epoch * slotsPerEpoch a.preset) (e.base + BitVec.ofNat 64 (4 * 16))
        hBaseAdm hc1Name hc1NoStk hstore_align hstore_fit hdur_nz hclk hmul1_lt hcur sCall1 hsC1_run hsC1_pc hsC1_sp
        (fun q hq => by rw [hsC1_mem]; exact hs10_out q hq)
        (fun q => by rw [hsC1_mem]; exact hs10_perm q)
        (fun q hq => by rw [hsC1_mem]; exact hs10_lazy q hq)
        (hsC1_mem ▸ hc1Load10)
        hsC1_x0 hsC1_x1 hsC1_x2 hsC1_x3 hsC1_lr
    -- Step 16: cbnz x0, +0x30 (to 28)
    have hf16 : e.prog.fetchMem fc1.mem fc1.pc = some i16 := by
      rw [← hdec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact hfetch_k fc1 ⟨16, by omega⟩ (hfc1_mem.trans hsC1_mem) hfc1_pc
    let s17 := e.prog.evalInst i16 fc1
    have hst16 : s17.pc = (if fc1.readReg64 (.gpr 0#5) ≠ 0#64 then fc1.pc + 0x30#64 else fc1.pc + 4#64) ∧
        s17.mem = fc1.mem ∧ s17.status = fc1.status ∧ s17.sp = fc1.sp ∧
        (∀ k : BitVec 5, s17.readReg64 (.gpr k) = fc1.readReg64 (.gpr k)) :=
      step_cbnz e.prog 0#5 0x30#64 fc1
    have hs17_run : s17.status = .Running := by rw [hst16.2.2.1]; exact hfc1_run
    have hs17_mem : s17.mem = s10.mem := by rw [hst16.2.1, hfc1_mem, hsC1_mem]
    have hs17_sp : s17.sp = e.state.sp - 96#64 := by rw [hst16.2.2.2.1]; exact hfc1_sp.trans hsC1_sp
    have hs17_x0 : s17.readReg64 (argReg 0) = fc1.readReg64 (argReg 0) := by
      change s17.readReg64 (.gpr 0#5) = fc1.readReg64 (.gpr 0#5); rw [hst16.2.2.2.2]
    have hs17_x18 : s17.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      change s17.readReg64 (.gpr 18#5) = _; rw [hst16.2.2.2.2]; exact hfc1_x18.trans hsC1_x18
    have hs17_x19 : s17.readReg64 (.gpr 19#5) = addr a.store := by
      change s17.readReg64 (.gpr 19#5) = _
      have h19 : fc1.readReg64 (argReg 19) = sCall1.readReg64 (argReg 19) := hfc1_cs 19 (by omega) (by omega)
      change fc1.readReg64 (.gpr 19#5) = sCall1.readReg64 (.gpr 19#5) at h19
      rw [hst16.2.2.2.2, h19, hsC1_x19]
    have hs17_x20 : s17.readReg64 (.gpr 20#5) = addr a.epoch := by
      have h20 : fc1.readReg64 (argReg 20) = sCall1.readReg64 (argReg 20) := hfc1_cs 20 (by omega) (by omega)
      change fc1.readReg64 (.gpr 20#5) = sCall1.readReg64 (.gpr 20#5) at h20
      rw [hst16.2.2.2.2, h20, hsC1_x20]
    have hs17_x21 : s17.readReg64 (.gpr 21#5) = addr a.current_time_ms := by
      have h21 : fc1.readReg64 (argReg 21) = sCall1.readReg64 (argReg 21) := hfc1_cs 21 (by omega) (by omega)
      change fc1.readReg64 (.gpr 21#5) = sCall1.readReg64 (.gpr 21#5) at h21
      rw [hst16.2.2.2.2, h21, hsC1_x21]
    have hseg15 : DSeg e.prog e.mkEvent e.state s15
        (evsPro ++ [e.mkEvent (i10 a.preset) s10, e.mkEvent i11 s11, e.mkEvent (i12 a.preset) s12,
          e.mkEvent (i13 a.preset) s13, e.mkEvent i14 s14]) :=
      dseg_append hsegPro (.step hs10_run hf10 rfl rfl rfl (.step hs11_run hf11 rfl rfl rfl
        (.step hs12_run hf12 rfl rfl rfl (.step hs13_run hf13 rfl rfl rfl (.step hs14_run hf14 rfl rfl rfl (.nil s15))))))
    have hev15_ok : ∀ ev ∈ [e.mkEvent (i10 a.preset) s10, e.mkEvent i11 s11, e.mkEvent (i12 a.preset) s12,
          e.mkEvent (i13 a.preset) s13, e.mkEvent i14 s14],
        ev.accesses = [] ∧ (e.state.sp - ev.low).toNat ≤ 96 ∧ ev.target = none := by
      intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> rw [hMk]
      · exact ⟨rfl, by simp [mkEvent, hs10_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
      · exact ⟨rfl, by simp [mkEvent, hs11_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
      · exact ⟨rfl, by simp [mkEvent, hs12_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
      · exact ⟨rfl, by simp [mkEvent, hs13_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
      · exact ⟨rfl, by simp [mkEvent, hs14_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega), rfl⟩
    have hdb_mid : ∀ w, dataBytes e w [e.mkEvent (i10 a.preset) s10, e.mkEvent i11 s11, e.mkEvent (i12 a.preset) s12,
          e.mkEvent (i13 a.preset) s13, e.mkEvent i14 s14] = [] := fun w =>
      dataBytes_eq_nil_of_all e w _ fun ev hev => (hev15_ok ev hev).1
    have hdb_bl1 : ∀ w, dataBytes e w [e.mkEvent blIns15 s15] = [] := fun w =>
      dataBytes_eq_nil_of_all e w _ fun ev hev => by
        simp only [List.mem_singleton] at hev; subst hev; rw [hMk]; rfl
    have hdb_16 : ∀ w, dataBytes e w [e.mkEvent i16 fc1] = [] := fun w =>
      dataBytes_eq_nil_of_all e w _ fun ev hev => by
        simp only [List.mem_singleton] at hev; subst hev; rw [hMk]; rfl
    have hcalls_pro := calls_eq_nil_of_all e evsPro (fun ev hev => (hevPro ev hev).2)
    have hcalls_mid := calls_eq_nil_of_all e _ (fun ev hev => (hev15_ok ev hev).2.2)
    have hcalls_bl1 : calls e [e.mkEvent blIns15 s15] = ["lantern_is_within_slot_range"] := by
      have htgt : (e.mkEvent blIns15 s15).target = some c1Base := by
        rw [hMk]; simp only [mkEvent, blIns15]; rw [hs15_pc60, hReach1, BitVec.add_comm, BitVec.sub_add_cancel]
      simp [calls, htgt, hc1Name]
    have hcalls_16 : calls e [e.mkEvent i16 fc1] = [] := by
      rw [calls, List.filterMap_cons, show (e.mkEvent i16 fc1).target = none by rw [hMk]; rfl]; rfl
    have hc1_acc_ok : ∀ da ∈ iwsrReads (addr a.store) m a.store (a.epoch * slotsPerEpoch a.preset)
        (slotsPerEpoch a.preset - 1) a.current_time_ms, da.write = false :=
      iwsrReads_write_false (addr a.store) m a.store (a.epoch * slotsPerEpoch a.preset)
        (slotsPerEpoch a.preset - 1) a.current_time_ms
    by_cases hr1 : IsWithinSlotRange.expectedFlag m
        ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ ≠ 0
    · have hx0_ne : fc1.readReg64 (.gpr 0#5) ≠ 0#64 := by
        intro h0
        have ht := congrArg BitVec.toNat h0
        change (fc1.readReg64 (argReg 0)).toNat = 0 at ht
        rw [hfc1_x0] at ht; exact hr1 ht
      have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 (4 * 28) := by
        simp only [hst16.1, hx0_ne, ne_eq, not_false_eq_true, ↓reduceIte, hfc1_pc, BitVec.add_assoc]; rfl
      obtain ⟨f, evsEp, hdwEp, hf_run, hf_mem, hf_x0, hret_f, hlenEp, hf_r, hf_w, hev_ep⟩ :=
        caller_epilogue e m a c1Base hBaseAdm hMk hProg s17 hs17_run hs17_pc hs17_sp
          (hs17_mem ▸ hs10_out) (hs17_mem ▸ hs10_perm) (hs17_mem ▸ hs10_lazy) (hs17_mem ▸ hs10_load) hs17_x18
          (hs17_mem ▸ hs10_29) (hs17_mem ▸ hs10_30) (hs17_mem ▸ hs10_19) (hs17_mem ▸ hs10_20)
          (hs17_mem ▸ hs10_21) (hs17_mem ▸ hs10_22) (hs17_mem ▸ hs10_23) (hs17_mem ▸ hs10_24)
          (hs17_mem ▸ hs10_25) (hs17_mem ▸ hs10_26) (hs17_mem ▸ hs10_27) (hs17_mem ▸ hs10_28)
      have hdwAfter : DWalk e.prog e.mkEvent 0 fc1 f (e.mkEvent i16 fc1 :: evsEp) :=
        dwalk_flat_step_eq hfc1_run hf16 rfl rfl rfl hdwEp
      obtain ⟨evsC1_mk, hwCLift0, hlenC1_eq, haccC1_eq, hTgtC1, hLowC1_eq⟩ :=
        ncwalk_compose_call_rel
          (base1 := c1Base) (base2 := e.base) (w1 := c1Words.toList) (w2 := linkedWords a.preset e.base c1Base)
          (mk1 := iwsrMkEv) (mk2 := e.mkEvent)
          (fun i u => by rw [hMk]; rfl) (fun i u => by rw [hMk]; rfl)
          (fun i u hnc _ => by rw [hMk]; exact mkEvent_target_none_of_not_isCall i u hnc)
          (k := 1) (by omega) hwC1 (fun ev hev => (hevsC1_ev ev hev).2) (by simpa [← hProg] using hdwAfter)
      have hwCLift : DWalk e.prog e.mkEvent 1 sCall1 f (evsC1_mk ++ (e.mkEvent i16 fc1 :: evsEp)) := by
        simpa [← hProg] using hwCLift0
      have hdwFull := dseg_to_dwalk_call hseg15 hs15_run hf15 rfl rfl rfl hwCLift
      have hdb_C1_r : dataBytes e false evsC1_mk =
          (((iwsrReads (addr a.store) m a.store (a.epoch * slotsPerEpoch a.preset)
              (slotsPerEpoch a.preset - 1) a.current_time_ms).flatMap DataAccess.addresses).filter
            fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
        unfold dataBytes; rw [haccC1_eq, hevsC1_acc]
        have hfilt_r : (iwsrReads (addr a.store) m a.store (a.epoch * slotsPerEpoch a.preset)
            (slotsPerEpoch a.preset - 1) a.current_time_ms).filter (fun da => da.write == false) =
            iwsrReads (addr a.store) m a.store (a.epoch * slotsPerEpoch a.preset)
              (slotsPerEpoch a.preset - 1) a.current_time_ms :=
          List.filter_eq_self.mpr (fun da hda => by simp [hc1_acc_ok da hda])
        rw [hfilt_r]
      have hdb_C1_w : dataBytes e true evsC1_mk = [] := by
        unfold dataBytes; rw [haccC1_eq, hevsC1_acc]
        have hnil : (iwsrReads (addr a.store) m a.store (a.epoch * slotsPerEpoch a.preset)
            (slotsPerEpoch a.preset - 1) a.current_time_ms).filter (fun da => da.write == true) = [] :=
          List.filter_eq_nil_iff.mpr (fun da hda => by simp [hc1_acc_ok da hda])
        rw [hnil]; rfl
      have hcalls_C1 := calls_eq_nil_of_all e evsC1_mk hTgtC1
      have hcalls_ep := calls_eq_nil_of_all e evsEp (fun ev hev => (hev_ep ev hev).2)
      have hlow_C1 : ∀ ev ∈ evsC1_mk, (e.state.sp - ev.low).toNat ≤ 96 := by
        intro ev hev
        have hm : ev.low ∈ evsC1_mk.map Event.low := List.mem_map_of_mem hev
        rw [hLowC1_eq, List.mem_map] at hm; obtain ⟨ev0, hev0, hlow0⟩ := hm
        rw [← hlow0, (hevsC1_ev ev0 hev0).1, hsC1_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega)
      refine ⟨f, _, hdwFull, hf_run, ?_, fun q hq => by rw [hf_mem, hs17_mem]; exact hs10_out q hq, hret_f, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hf_x0, hs17_x0, hfc1_x0, hexp_eq]; simp [hmul1_lt, hr1]
      · simp only [expectedReads, hov1, hr1, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [show (e.mkEvent blIns15 s15 :: (evsC1_mk ++ e.mkEvent i16 fc1 :: evsEp)) =
            [e.mkEvent blIns15 s15] ++ evsC1_mk ++ ([e.mkEvent i16 fc1] ++ evsEp) by rfl]
        rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hreadsPro, hdb_mid false, hdb_bl1 false, hdb_C1_r, hdb_16 false, hf_r]
        simp
      · rw [show (e.mkEvent blIns15 s15 :: (evsC1_mk ++ e.mkEvent i16 fc1 :: evsEp)) =
            [e.mkEvent blIns15 s15] ++ evsC1_mk ++ ([e.mkEvent i16 fc1] ++ evsEp) by rfl]
        rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hwritesPro, hdb_mid true, hdb_bl1 true, hdb_C1_w, hdb_16 true, hf_w]; rfl
      · simp only [expectedCalls, hov1, hr1, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [show (e.mkEvent blIns15 s15 :: (evsC1_mk ++ e.mkEvent i16 fc1 :: evsEp)) =
            [e.mkEvent blIns15 s15] ++ evsC1_mk ++ ([e.mkEvent i16 fc1] ++ evsEp) by rfl]
        rw [calls_append, calls_append, calls_append, calls_append, calls_append,
          hcalls_pro, hcalls_mid, hcalls_bl1, hcalls_C1, hcalls_16, hcalls_ep]
        simp
      · intro ev hev; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (h | h) | rfl | h | rfl | h
        · exact (hevPro ev h).1
        · exact (hev15_ok ev (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using h)).2.1
        · rw [hMk]; simp only [mkEvent]; rw [hs15_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega)
        · exact hlow_C1 ev h
        · rw [hMk]; simp only [mkEvent]; rw [hfc1_sp, hsC1_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega)
        · exact (hev_ep ev h).1
      · simp only [expectedSteps, hov1, hr1, ne_eq, not_false_eq_true, ↓reduceIte,
          List.length_append, List.length_cons, List.length_nil, hlenPro, hlenC1_eq, hevsC1_len, hlenEp]
        omega
    · have hr1_eq : IsWithinSlotRange.expectedFlag m
          ⟨a.store, a.epoch * slotsPerEpoch a.preset, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ = 0 :=
        Classical.byContradiction hr1
      have hx0_z : fc1.readReg64 (.gpr 0#5) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        change (fc1.readReg64 (argReg 0)).toNat = 0
        rw [hfc1_x0, hr1_eq]
      have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
        simp only [hst16.1, hx0_z, ne_eq, not_true_eq_false, ↓reduceIte, hfc1_pc, BitVec.add_assoc]; rfl
      obtain ⟨f, evs2, hdw2, hf_run, hf_x0, hf_mem, hret_f, hf2_r, hf2_w, hf2_c, hf2_stk, hf2_len⟩ :=
        check2_and_epilogue e m a c1Base hBaseAdm hMk hProg hReach2 hc1Name hc1NoStk
          hstore_align hstore_fit hdur_nz hclk hep hcur s17 hs17_run hs17_pc hs17_sp
          (hs17_mem ▸ hs10_out) (hs17_mem ▸ hs10_perm) (hs17_mem ▸ hs10_lazy) (hs17_mem ▸ hs10_load)
          (hs17_mem ▸ hc1Load10) hs17_x18 hs17_x19 hs17_x20 hs17_x21
          (hs17_mem ▸ hs10_29) (hs17_mem ▸ hs10_30) (hs17_mem ▸ hs10_19) (hs17_mem ▸ hs10_20)
          (hs17_mem ▸ hs10_21) (hs17_mem ▸ hs10_22) (hs17_mem ▸ hs10_23) (hs17_mem ▸ hs10_24)
          (hs17_mem ▸ hs10_25) (hs17_mem ▸ hs10_26) (hs17_mem ▸ hs10_27) (hs17_mem ▸ hs10_28)
      have hdwAfter : DWalk e.prog e.mkEvent 0 fc1 f (e.mkEvent i16 fc1 :: evs2) :=
        dwalk_flat_step_eq hfc1_run hf16 rfl rfl rfl hdw2
      obtain ⟨evsC1_mk, hwCLift0, hlenC1_eq, haccC1_eq, hTgtC1, hLowC1_eq⟩ :=
        ncwalk_compose_call_rel
          (base1 := c1Base) (base2 := e.base) (w1 := c1Words.toList) (w2 := linkedWords a.preset e.base c1Base)
          (mk1 := iwsrMkEv) (mk2 := e.mkEvent)
          (fun i u => by rw [hMk]; rfl) (fun i u => by rw [hMk]; rfl)
          (fun i u hnc _ => by rw [hMk]; exact mkEvent_target_none_of_not_isCall i u hnc)
          (k := 1) (by omega) hwC1 (fun ev hev => (hevsC1_ev ev hev).2) (by simpa [← hProg] using hdwAfter)
      have hwCLift : DWalk e.prog e.mkEvent 1 sCall1 f (evsC1_mk ++ (e.mkEvent i16 fc1 :: evs2)) := by
        simpa [← hProg] using hwCLift0
      have hdwFull := dseg_to_dwalk_call hseg15 hs15_run hf15 rfl rfl rfl hwCLift
      have hdb_C1_r : dataBytes e false evsC1_mk =
          (((iwsrReads (addr a.store) m a.store (a.epoch * slotsPerEpoch a.preset)
              (slotsPerEpoch a.preset - 1) a.current_time_ms).flatMap DataAccess.addresses).filter
            fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
        unfold dataBytes; rw [haccC1_eq, hevsC1_acc]
        have hfilt_r : (iwsrReads (addr a.store) m a.store (a.epoch * slotsPerEpoch a.preset)
            (slotsPerEpoch a.preset - 1) a.current_time_ms).filter (fun da => da.write == false) =
            iwsrReads (addr a.store) m a.store (a.epoch * slotsPerEpoch a.preset)
              (slotsPerEpoch a.preset - 1) a.current_time_ms :=
          List.filter_eq_self.mpr (fun da hda => by simp [hc1_acc_ok da hda])
        rw [hfilt_r]
      have hdb_C1_w : dataBytes e true evsC1_mk = [] := by
        unfold dataBytes; rw [haccC1_eq, hevsC1_acc]
        have hnil : (iwsrReads (addr a.store) m a.store (a.epoch * slotsPerEpoch a.preset)
            (slotsPerEpoch a.preset - 1) a.current_time_ms).filter (fun da => da.write == true) = [] :=
          List.filter_eq_nil_iff.mpr (fun da hda => by simp [hc1_acc_ok da hda])
        rw [hnil]; rfl
      have hcalls_C1 := calls_eq_nil_of_all e evsC1_mk hTgtC1
      have hlow_C1 : ∀ ev ∈ evsC1_mk, (e.state.sp - ev.low).toNat ≤ 96 := by
        intro ev hev
        have hm : ev.low ∈ evsC1_mk.map Event.low := List.mem_map_of_mem hev
        rw [hLowC1_eq, List.mem_map] at hm; obtain ⟨ev0, hev0, hlow0⟩ := hm
        rw [← hlow0, (hevsC1_ev ev0 hev0).1, hsC1_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega)
      refine ⟨f, _, hdwFull, hf_run, ?_, hf_mem, hret_f, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hf_x0, hexp_eq]; simp [hmul1_lt, hr1_eq]
      · simp only [expectedReads, hov1, hr1_eq, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [show (e.mkEvent blIns15 s15 :: (evsC1_mk ++ e.mkEvent i16 fc1 :: evs2)) =
            [e.mkEvent blIns15 s15] ++ evsC1_mk ++ ([e.mkEvent i16 fc1] ++ evs2) by rfl]
        rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hreadsPro, hdb_mid false, hdb_bl1 false, hdb_C1_r, hdb_16 false, hf2_r]
        by_cases h1 : 2 ^ 64 ≤ a.epoch + 1
        · simp [h1]
        · by_cases h2 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;>
            simp [h1, h2, List.flatMap_append, List.filter_append]
      · rw [show (e.mkEvent blIns15 s15 :: (evsC1_mk ++ e.mkEvent i16 fc1 :: evs2)) =
            [e.mkEvent blIns15 s15] ++ evsC1_mk ++ ([e.mkEvent i16 fc1] ++ evs2) by rfl]
        rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hwritesPro, hdb_mid true, hdb_bl1 true, hdb_C1_w, hdb_16 true, hf2_w]; rfl
      · simp only [expectedCalls, hov1, hr1_eq, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [show (e.mkEvent blIns15 s15 :: (evsC1_mk ++ e.mkEvent i16 fc1 :: evs2)) =
            [e.mkEvent blIns15 s15] ++ evsC1_mk ++ ([e.mkEvent i16 fc1] ++ evs2) by rfl]
        rw [calls_append, calls_append, calls_append, calls_append, calls_append,
          hcalls_pro, hcalls_mid, hcalls_bl1, hcalls_C1, hcalls_16, hf2_c]
        by_cases h1 : 2 ^ 64 ≤ a.epoch + 1
        · simp [h1]
        · by_cases h2 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;> simp [h1, h2]
      · intro ev hev; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (h | h) | rfl | h | rfl | h
        · exact (hevPro ev h).1
        · exact (hev15_ok ev (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using h)).2.1
        · rw [hMk]; simp only [mkEvent]; rw [hs15_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega)
        · exact hlow_C1 ev h
        · rw [hMk]; simp only [mkEvent]; rw [hfc1_sp, hsC1_sp]; exact bv_sub_off_le_96 e.state.sp 96 hsp96 (by omega)
        · exact hf2_stk ev h
      · simp only [expectedSteps, hov1, hr1_eq, ne_eq, not_true_eq_false, ↓reduceIte,
          List.length_append, List.length_cons, List.length_nil, hlenPro, hlenC1_eq, hevsC1_len, hf2_len]
        by_cases h1 : 2 ^ 64 ≤ a.epoch + 1
        · simp [h1]; omega
        · by_cases h2 : 2 ^ 64 ≤ (a.epoch + 1) * slotsPerEpoch a.preset <;> simp [h1, h2] <;> omega

/-! ### Exported Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hentry ⟨⟨_, hBaseAdm⟩, hCalleePreset⟩
  obtain ⟨f, evs, hdw, _, hX0, hUnch, hRet, hReads, hWrites, hCalls, hStk, hLen⟩ :=
    eval_fn e m a hBaseAdm hCalleePreset hentry
  refine ⟨⟨f, project e f evs, evs, hdw, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hdw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw hdw'
  rw [hproj]
  refine ⟨⟨hX0, ?_, ?_, fun p _ _ hnst => by change f.mem.read8 p = m p; rw [hUnch p hnst]; exact hBaseAdm.memory p,
    fun _ _ hp => False.elim hp, fun _ => rfl, ?_, ?_, ?_, rfl⟩, hRet⟩
  · intro p hp
    change p ∈ dataBytes e true evs at hp
    rw [hWrites] at hp; cases hp
  · intro p hp
    left
    change p ∈ dataBytes e false evs at hp
    rw [hReads, List.mem_filter] at hp
    obtain ⟨da, hda, hq⟩ := List.mem_flatMap.mp hp.1
    exact expectedReads_within m a hentry.2.1 da hda p hq
  · intro c hc
    change c ∈ calls e evs at hc
    rw [hCalls] at hc
    have hsub : ∀ x ∈ expectedCalls m a, x ∈ spec.callees := by
      intro x hx; unfold expectedCalls at hx
      repeat' (first | simp_all [spec, IsCurrentOrPreviousEpoch.spec] | split at hx | (simp only [List.mem_append] at hx; rcases hx with hx | hx))
    exact hsub c hc
  · change stackUse e evs ≤ spec.stackBound .arm64 m a
    exact stackUse_le_of_all e evs 96 hStk
  · change evs.length ≤ stepBound m a
    rw [hLen]; exact expectedSteps_le m a

private theorem u64At_eq_of_readable_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    {off : Nat} (hoff : off + 8 ≤ STORE_FIXED) (hfit : Fits a.store STORE_FIXED) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hstep : ∀ w k, k + w ≤ 8 → readLE m₁ (a.store + off + k) w = readLE m₂ (a.store + off + k) w := by
    intro w; induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro k hk; unfold readLE byteAt
      have hp : spec.readable m₁ a (addr (a.store + off + k)) := by
        change Within a.store STORE_FIXED (addr (a.store + off + k))
        unfold Within addr; change a.store + 2224 ≤ 2 ^ 64 at hfit
        change off + 8 ≤ 2224 at hoff; change a.store ≤ _ ∧ _ < a.store + 2224
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hb := hagree _ hp
      have htail := ih (k + 1) (by omega)
      rw [show a.store + off + (k + 1) = a.store + off + k + 1 by omega] at htail
      rw [hb, htail]
  exact hstep 8 0 (by omega)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨_, hBaseAdm1⟩, hCallee1⟩ ⟨⟨_, hBaseAdm2⟩, hCallee2⟩
    hpub hnonsec hex1 hex2
  change Lantern.Proofs.ARM64.Contract.Env at e₁ e₂
  rcases hpub with ⟨hbase_eq, htb_eq, _, hsb_eq, _, hsp_eq, _⟩
  have hfilt_eq :
      (fun p : BitVec 64 => !decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
      (fun p : BitVec 64 => !decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
    funext p
    have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) :=
      decide_eq_decide.mpr (by unfold Contract.stack; rw [hsp_eq, hsb_eq])
    have hi : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) :=
      decide_eq_decide.mpr (by unfold Contract.image; rw [hbase_eq, htb_eq])
    rw [hs, hi]
  obtain ⟨f₁', evs₁, hdw₁, _, _, _, _, hReads₁, hWrites₁, hCalls₁, _, hLen₁⟩ :=
    eval_fn e₁ m₁ a hBaseAdm1 hCallee1 hent1
  obtain ⟨f₂', evs₂, hdw₂, _, _, _, _, hReads₂, hWrites₂, hCalls₂, _, hLen₂⟩ :=
    eval_fn e₂ m₂ a hBaseAdm2 hCallee2 hent2
  obtain ⟨evs₁', hdw₁', hr₁⟩ := hex1
  obtain ⟨evs₂', hdw₂', hr₂⟩ := hex2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₁ hdw₁'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₂ hdw₂'
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp =>
    hnonsec p hp (fun hs => by cases hs)
  have hdur_eq : slotDurationMs m₁ a.store = slotDurationMs m₂ a.store :=
    u64At_eq_of_readable_eq hagree (by change 416 + 8 ≤ 2224; omega) hent1.2.1
  have hgen_eq : genesisTimeMs m₁ a.store = genesisTimeMs m₂ a.store :=
    u64At_eq_of_readable_eq hagree (by change 16 + 8 ≤ 2224; omega) hent1.2.1
  have hdisp_eq : disparity m₁ a.store = disparity m₂ a.store :=
    u64At_eq_of_readable_eq hagree (by change 640 + 8 ≤ 2224; omega) hent1.2.1
  have hflag_eq : ∀ slotVal,
      IsWithinSlotRange.expectedFlag m₁ ⟨a.store, slotVal, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ =
      IsWithinSlotRange.expectedFlag m₂ ⟨a.store, slotVal, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ := by
    intro slotVal
    have hdur' : u64At m₁ (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS) =
        u64At m₂ (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS) := hdur_eq
    have hgen' : u64At m₁ (a.store + IsWithinSlotRange.STORE_GENESIS_TIME_MS) =
        u64At m₂ (a.store + IsWithinSlotRange.STORE_GENESIS_TIME_MS) := hgen_eq
    have hdisp' : u64At m₁ (a.store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) =
        u64At m₂ (a.store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := hdisp_eq
    have hcfg_eq :
        IsWithinSlotRange.configAt m₁ ⟨a.store, slotVal, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ =
        IsWithinSlotRange.configAt m₂ ⟨a.store, slotVal, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ := by
      unfold IsWithinSlotRange.configAt IsWithinSlotRange.slotDurationMs IsWithinSlotRange.disparity
      simp only [hdur', hdisp']
    have hst_eq :
        IsWithinSlotRange.storeAt m₁ ⟨a.store, slotVal, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ =
        IsWithinSlotRange.storeAt m₂ ⟨a.store, slotVal, slotsPerEpoch a.preset - 1, a.current_time_ms⟩ := by
      unfold IsWithinSlotRange.storeAt IsWithinSlotRange.genesisTimeMs
      simp only [hgen']
    unfold IsWithinSlotRange.expectedFlag IsWithinSlotRange.ref
    rw [hcfg_eq, hst_eq]
    unfold IsWithinSlotRange.isWithinSlotRangeNat IsWithinSlotRange.slotDurationMs
      IsWithinSlotRange.genesisTimeMs IsWithinSlotRange.disparity
    simp only [hdur', hgen', hdisp']
  have hevs_reads : expectedReads (addr a.store) m₁ a = expectedReads (addr a.store) m₂ a := by
    unfold expectedReads iwsrReads; simp only [hdur_eq, hgen_eq, hdisp_eq, hflag_eq]
  have hevs_calls : expectedCalls m₁ a = expectedCalls m₂ a := by
    unfold expectedCalls; simp only [hflag_eq]
  have hevs_steps : expectedSteps m₁ a = expectedSteps m₂ a := by
    unfold expectedSteps iwsrSteps; simp only [hdur_eq, hgen_eq, hdisp_eq, hflag_eq]
  rw [hr₁, hr₂]
  dsimp only [project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hReads₁, hReads₂, hevs_reads, hfilt_eq]
  · rw [hWrites₁, hWrites₂]
  · rw [hCalls₁, hCalls₂, hevs_calls]
  · rw [hLen₁, hLen₂, hevs_steps]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x20000, 10, 200000⟩
  let base : BitVec 64 := 0x1000#64
  let c1Base : BitVec 64 := 0x2000#64
  let prog := Arm64.Program.ofWords base (linkedWords .minimal base c1Base)
  let c1Prog := Arm64.Program.ofWords c1Base c1Words.toList
  let codeMem0 := mkCodeMem base prog
  let codeMem1 := mkCodeMem c1Base c1Prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          codeMem0.cells p
        else if c1Base.toNat ≤ p.toNat ∧ p.toNat < c1Base.toNat + c1Prog.code.length then
          codeMem1.cells p
        else if p = addr (a.store + STORE_SLOT_DURATION_MS) then
          some (some Perm.ro, 1#8)
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED then
          some (some Perm.ro, 0#8)
        else if 0x100000 - 96 ≤ p.toNat ∧ p.toNat < 0x100000 then
          some (some Perm.rw, 0#8)
        else
          none }
  let regs0 := ((({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr a.store)).write 1#5
    (addr a.epoch)).write 2#5 (addr a.current_time_ms)
  let regs1 := regs0.write 30#5 0x4000#64
  let s : Arm64.State :=
    { regs := regs1
      pc := base
      sp := 0x100000#64
      pstate := {}
      mem := mem
      status := .Running }
  let e : Contract.Env :=
    { state := s
      prog := prog
      base := base
      textBytes := bytes0.size
      calleeName := fun addr => if addr = c1Base then "lantern_is_within_slot_range" else ""
      mkEvent := mkEvent
      stackBytes := 96
      entryOffset := 0 }
  have hlen0 : prog.code.length = 4 * 35 := by
    rw [ofWords_code_length, linkedWords_length]
  have hlen1 : c1Prog.code.length = 4 * 34 := by
    rw [ofWords_code_length, show c1Words.toList.length = 34 by decide]
  have hcm0 := mkCodeMem_codeLoaded base (linkedArr .minimal base c1Base) (by decide) (by rw [linkedArr_size]; decide)
  have hcm1 := mkCodeMem_codeLoaded c1Base c1Words (by decide) (by decide)
  have hloaded0 : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hcm0 ⊢
    refine ⟨hcm0.1, hcm0.2.1, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcm0.2.2 i hi
    have hi140 : i < 140 := by rw [hlen0] at hi; omega
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i
      rw [BitVec.toNat_add, show (0x1000#64 : BitVec 64).toNat = 0x1000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub, hlen0]; exact ⟨Nat.le_add_right _ _, by omega⟩
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) = codeMem0.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; simp only [hcond, and_self, ↓reduceIte]
    exact ⟨by change mem.read8 _ = _; simp only [Arm64.Memory.read8, hcell]; exact hr,
      by change mem.perm _ = _; simp only [Arm64.Memory.perm, hcell]; exact hp,
      by change mem.isLazyFree _ = _; simp only [Arm64.Memory.isLazyFree, hcell]; exact hl⟩
  have hloaded1 : c1Prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hcm1 ⊢
    refine ⟨hcm1.1, hcm1.2.1, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcm1.2.2 i hi
    have hi136 : i < 136 := by rw [hlen1] at hi; omega
    have hsub : (c1Prog.base + BitVec.ofNat 64 i).toNat = c1Base.toNat + i := by
      change (0x2000#64 + BitVec.ofNat 64 i).toNat = 0x2000 + i
      rw [BitVec.toNat_add, show (0x2000#64 : BitVec 64).toNat = 0x2000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hdisj : ¬(base.toNat ≤ (c1Prog.base + BitVec.ofNat 64 i).toNat ∧
        (c1Prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length) := by
      rw [hsub, hlen0]; change ¬(0x1000 ≤ 0x2000 + i ∧ 0x2000 + i < 0x1000 + 140); omega
    have hcond : c1Base.toNat ≤ (c1Prog.base + BitVec.ofNat 64 i).toNat ∧
        (c1Prog.base + BitVec.ofNat 64 i).toNat < c1Base.toNat + c1Prog.code.length := by
      rw [hsub, hlen1]; exact ⟨Nat.le_add_right _ _, by omega⟩
    have hcell : mem.cells (c1Prog.base + BitVec.ofNat 64 i) = codeMem1.cells (c1Prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; simp only [hdisj, ↓reduceIte, hcond, and_self]
    exact ⟨by change mem.read8 _ = _; simp only [Arm64.Memory.read8, hcell]; exact hr,
      by change mem.perm _ = _; simp only [Arm64.Memory.perm, hcell]; exact hp,
      by change mem.isLazyFree _ = _; simp only [Arm64.Memory.isLazyFree, hcell]; exact hl⟩
  have hdur_nz : 0 < slotDurationMs (fun p => mem.read8 p) a.store := by
    have hp_eq : addr (a.store + STORE_SLOT_DURATION_MS) = BitVec.ofNat 64 (0x20000 + 416) := rfl
    have hcell : mem.cells (addr (a.store + STORE_SLOT_DURATION_MS)) = some (some Perm.ro, 1#8) := by
      dsimp only [mem]; decide
    have h0 : mem.read8 (addr (a.store + STORE_SLOT_DURATION_MS)) = 1#8 := by
      simp [Arm64.Memory.read8, hcell]
    have hle : (byteAt (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS)).toNat +
        256 * readLE (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS + 1) 7 =
        readLE (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS) 8 := rfl
    change 0 < readLE (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS) 8
    rw [← hle]; have : (byteAt (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS)).toNat = 1 := by
      change (mem.read8 _).toNat = 1; rw [h0]; rfl
    rw [this]; omega
  have hdisp_zero : disparity (fun p => mem.read8 p) a.store = 0 := by
    unfold disparity u64At
    have hbyte : ∀ k < 8, (byteAt (fun p => mem.read8 p)
        (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat = 0 := by
      intro k hk
      change (mem.read8 (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k))).toNat = 0
      have h1 : 0x20000 ≤ (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat := by
        rw [BitVec.toNat_ofNat]; change 0x20000 ≤ (0x20000 + 640 + k) % 2 ^ 64; omega
      have h2 : (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat < 0x20000 + STORE_FIXED := by
        rw [BitVec.toNat_ofNat]; change (0x20000 + 640 + k) % 2 ^ 64 < 0x20000 + 2224; omega
      have hnc0 : ¬(base.toNat ≤ (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat ∧
          (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat < base.toNat + prog.code.length) := by
        rw [hlen0]; change ¬(0x1000 ≤ _ ∧ _ < 0x1000 + 140); omega
      have hnc1 : ¬(c1Base.toNat ≤ (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat ∧
          (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat < c1Base.toNat + c1Prog.code.length) := by
        rw [hlen1]; change ¬(0x2000 ≤ _ ∧ _ < 0x2000 + 136); omega
      have hne : addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) ≠
          addr (a.store + STORE_SLOT_DURATION_MS) := by
        intro heq; have ht := congrArg BitVec.toNat heq
        change (BitVec.ofNat 64 (0x20000 + 640 + k)).toNat = (BitVec.ofNat 64 (0x20000 + 416)).toNat at ht
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at ht; omega
      have hcell : mem.cells (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)) =
          some (some Perm.ro, 0#8) := by
        dsimp only [mem]; simp only [hnc0, hnc1, hne, ↓reduceIte, h1, h2, and_self]
      simp [Arm64.Memory.read8, hcell]
    have hstep : ∀ w k, k + w ≤ 8 →
        readLE (fun p => mem.read8 p) (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) w = 0 := by
      intro w; induction w with
      | zero => intro _ _; rfl
      | succ w ih =>
        intro k hk; unfold readLE; rw [hbyte k (by omega)]
        have htail := ih (k + 1) (by omega); rw [← Nat.add_assoc] at htail; rw [htail]
    exact hstep 8 0 (by omega)
  have hCallee : HasCalleePreset e .minimal :=
    ⟨rfl, rfl, rfl, c1Base, rfl, by unfold CallReach callImm; decide, by unfold CallReach callImm; decide, by decide, hloaded1, fun p hp => by
      unfold Within at hp; unfold Contract.stack; change 0x100000 - 96 ≤ p.toNat ∧ p.toNat < 0x100000 → False
      intro hst; change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 136 at hp; omega⟩
  refine ⟨e, (fun p => mem.read8 p), a, ⟨by decide, by unfold Fits; decide, by decide, by decide, hdur_nz, by rw [hdisp_zero]; decide⟩,
    ⟨⟨⟨.minimal, hCallee⟩, ?_⟩, hCallee⟩⟩
  refine
    { loaded := hloaded0
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by simp [argsList, IsCurrentOrPreviousEpoch.argsList]
      argRegs := fun i hi => by
        simp only [argsList, IsCurrentOrPreviousEpoch.argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> (simp [e, s, a, argReg, Arm64.State.readReg64, RegFile.read, IsCurrentOrPreviousEpoch.argsList]; rfl)
      argFit := fun x hx => by
        simp only [argsList, IsCurrentOrPreviousEpoch.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by
        unfold Contract.stack at hp; change 0x100000 - 96 ≤ p.toNat ∧ p.toNat < 0x100000 at hp
        refine ⟨?_, ?_, fun hw => by cases hw⟩
        · unfold image Within; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 140); omega
        · change ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 2224); omega
      dataApart := fun p hw => by cases hw
      stackPerm := fun p hp => by
        unfold Contract.stack at hp; change 0x100000 - 96 ≤ p.toNat ∧ p.toNat < 0x100000 at hp
        have hnc0 : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen0]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 140); omega
        have hnc1 : ¬(c1Base.toNat ≤ p.toNat ∧ p.toNat < c1Base.toNat + c1Prog.code.length) := by
          rw [hlen1]; change ¬(0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 136); omega
        have hne_dur : p ≠ addr (a.store + STORE_SLOT_DURATION_MS) := by
          intro h; have ht := congrArg BitVec.toNat h
          change p.toNat = (BitVec.ofNat 64 (0x20000 + 416)).toNat at ht
          rw [BitVec.toNat_ofNat] at ht; omega
        have hns : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED) := by
          change ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 2224); omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]; simp only [hnc0, hnc1, hne_dur, hns, ↓reduceIte, hp, and_self]
        exact ⟨by dsimp only [e, s]; simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]; decide,
          by dsimp only [e, s]; simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.perm, hcell]; decide⟩
      readPerm := fun p hr => by
        change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 2224 at hr
        have hnc0 : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen0]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 140); omega
        have hnc1 : ¬(c1Base.toNat ≤ p.toNat ∧ p.toNat < c1Base.toNat + c1Prog.code.length) := by
          rw [hlen1]; change ¬(0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 136); omega
        have hr' : 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED := hr
        by_cases hdur : p = addr (a.store + STORE_SLOT_DURATION_MS)
        · have hcell : mem.cells p = some (some Perm.ro, 1#8) := by
            dsimp only [mem]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnc0), ite_eq_right_iff.mpr (fun h => absurd h hnc1),
              ite_eq_left_iff.mpr (fun h => absurd hdur h)]
          dsimp only [e, s]
          simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
          decide
        · have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnc0), ite_eq_right_iff.mpr (fun h => absurd h hnc1),
              ite_eq_right_iff.mpr (fun h => absurd h hdur), ite_eq_left_iff.mpr (fun h => absurd hr' h)]
          dsimp only [e, s]
          simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
          decide
      writePerm := fun p hw => by cases hw }

end Lantern.Proofs.ARM64.lantern_is_current_or_previous_epoch

namespace Lantern.ARM64.lantern_is_current_or_previous_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsCurrentOrPreviousEpoch.Args :=
  Lantern.Proofs.ARM64.lantern_is_current_or_previous_epoch.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsCurrentOrPreviousEpoch.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_is_current_or_previous_epoch.stepBound

theorem equal : Lantern.Reference.IsCurrentOrPreviousEpoch.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_current_or_previous_epoch.equal

theorem publicTrace : Lantern.Reference.IsCurrentOrPreviousEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_current_or_previous_epoch.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsCurrentOrPreviousEpoch.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_current_or_previous_epoch.nonVacuity

end Lantern.ARM64.lantern_is_current_or_previous_epoch
