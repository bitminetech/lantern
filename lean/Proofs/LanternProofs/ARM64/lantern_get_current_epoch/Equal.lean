import LanternReference.ComputeEpochAtSlot
import LanternReference.GetCurrentEpoch
import LanternModels.ARM64.lantern_compute_epoch_at_slotImage
import LanternModels.ARM64.lantern_get_current_epochImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_compute_epoch_at_slot.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_get_current_epoch` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`),
composing `Lantern.ARM64.lantern_compute_epoch_at_slot.equal` across the
`bl lantern_compute_epoch_at_slot` call at `+0xc`.
-/
namespace Lantern.Proofs.ARM64.lantern_get_current_epoch

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_current_epoch
open Lantern.Reference
open Lantern.Reference.GetCurrentEpoch
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 11

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def linkedArr (base calleeBase : BitVec 64) : Array (BitVec 32) :=
  #[words0[0], words0[1], words0[2], blWord (callImm (base + 12#64) calleeBase), words0[4], words0[5]]

def linkedWords (base calleeBase : BitVec 64) : List (BitVec 32) :=
  (linkedArr base calleeBase).toList

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ calleeBase : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords e.base calleeBase) ∧
    CallReach (e.base + 12#64) calleeBase ∧
    e.calleeName calleeBase = "lantern_compute_epoch_at_slot" ∧
    (Arm64.Program.ofWords calleeBase
      (Lantern.ARM64.lantern_compute_epoch_at_slot.presetWords p).toList).CodeLoaded e.state.mem ∧
    (∀ q, Within calleeBase.toNat 20 q → ¬stack e q)

def fixEnv (e : Contract.Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

private def i0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64))
private def i1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 48#12 false
private def i4 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64)
private def i5 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : decode words0[0] = some i0 := by decide
private theorem dec1 : decode words0[1] = some i1 := by decide
private theorem dec2 : decode words0[2] = some i2 := by decide
private theorem dec4 : decode words0[4] = some i4 := by decide
private theorem dec5 : decode words0[5] = some i5 := by decide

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
  · have hf : (0xfc000000#32 : BitVec 32).getLsbD k = false := by revert hlt; revert k; decide
    have hf2 : (0x94000000#32 : BitVec 32).getLsbD k = false := by revert hlt; revert k; decide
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
    rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  have hextr : (blWord imm).extractLsb' 0 26 = imm := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [blWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hk]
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
    rw [h2] at h1; exact h1.trans (by decide)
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

private theorem dwalk_compose_call_rel {base1 base2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mk1 mk2 : Arm64.Instr → Arm64.State → Event}
    (hmk_acc : ∀ i s, (mk2 i s).accesses = (mk1 i s).accesses)
    (hmk_low : ∀ i s, (mk2 i s).low = (mk1 i s).low)
    (hmk_tgt : ∀ i s, (mk1 i s).target = none → (mk2 i s).target = none)
    {f_final : Arm64.State} {evs_after : List Event} :
    ∀ {d : Nat} {s t : Arm64.State} {evs : List Event} {k : Nat},
      1 ≤ k →
      DWalk (Arm64.Program.ofWords base1 w1) mk1 d s t evs →
      (∀ ev ∈ evs, ev.target = none) →
      DWalk (Arm64.Program.ofWords base2 w2) mk2 (k - 1) t f_final evs_after →
      ∃ evs',
        DWalk (Arm64.Program.ofWords base2 w2) mk2 (d + k) s f_final (evs' ++ evs_after) ∧
        evs'.length = evs.length ∧
        evs'.flatMap Event.accesses = evs.flatMap Event.accesses ∧
        (∀ ev ∈ evs', ev.target = none) ∧
        evs'.map Event.low = evs.map Event.low
  | _, s, _, _, k, hk, .last (i := inst) hrun hfetch hisret _, htgt, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    refine ⟨[mk2 inst s], ?_, rfl, ?_, ?_, ?_⟩
    · dsimp only [List.singleton_append]
      refine .step hrun hfetch2 (fun h => by omega) ?_
      rw [depthAfter_ret (0 + k) hisret, heval]
      simpa [Nat.zero_add] using hafter
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk_acc]
    · intro ev hev; simp only [List.mem_singleton] at hev; subst hev
      exact hmk_tgt _ _ (htgt _ (List.mem_singleton_self _))
    · simp only [List.map_cons, List.map_nil, hmk_low]
  | d, s, t, _, k, hk, .step (i := inst) hrun hfetch hinner hrest, htgt, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    have htgt_rest : ∀ ev : Event, ev ∈ _ → ev.target = none := fun ev hev => htgt ev (List.mem_cons_of_mem _ hev)
    obtain ⟨evs', hw', hlen', hacc', htgt', hlow'⟩ :=
      dwalk_compose_call_rel hmk_acc hmk_low hmk_tgt hk hrest htgt_rest hafter
    refine ⟨mk2 inst s :: evs', ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [List.cons_append]
      refine .step hrun hfetch2 (fun h => by omega) ?_
      rw [depthAfter_shift _ d k hinner, heval]
      exact hw'
    · simp only [List.length_cons, hlen']
    · simp only [List.flatMap_cons, hmk_acc, hacc']
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | hev'
      · exact hmk_tgt _ _ (htgt _ List.mem_cons_self)
      · exact htgt' ev hev'
    · simp only [List.map_cons, hmk_low, hlow']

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

private theorem read8_write64_ne_of_forall (m : Arm64.Memory) (a v p : BitVec 64)
    (h : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 p = m.read8 p := by
  have hb : ∀ (j : Nat), j < 8 → p ≠ a + BitVec.ofNat 64 j := h
  simp only [Arm64.Memory.write64, BitVec.add_zero]
  rw [read8_write8_ne _ _ (hb 7 (by omega)), read8_write8_ne _ _ (hb 6 (by omega)),
    read8_write8_ne _ _ (hb 5 (by omega)), read8_write8_ne _ _ (hb 4 (by omega)),
    read8_write8_ne _ _ (hb 3 (by omega)), read8_write8_ne _ _ (hb 2 (by omega)),
    read8_write8_ne _ _ (hb 1 (by omega)), read8_write8_ne _ _ (by simpa using hb 0 (by omega))]

private theorem pack_extractLsb8 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  have hi64 : i < 64 := by omega
  by_cases h0 : i < 8
  · simp [h0, BitVec.getLsbD_eq_getElem, hi64]
  · by_cases h1 : i - 8 < 8
    · simp [h0, h1, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
    · by_cases h2 : i - 8 - 8 < 8
      · simp [h0, h1, h2, show 16 + (i - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
      · by_cases h3 : i - 8 - 8 - 8 < 8
        · simp [h0, h1, h2, h3, show 24 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
        · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, h4, show 32 + (i - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
          · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, h5, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
            · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, h6, show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
              · simp [h0, h1, h2, h3, h4, h5, h6, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]

private theorem read64_write64 (m : Arm64.Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64; dsimp only
  have hb : ∀ (j : Nat), j < 8 →
      (m.write64 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
    intro j hj
    have hneq : ∀ k : Nat, k < 8 → k ≠ j → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k := by
      intro k hk hne heq
      have hsub : BitVec.ofNat 64 j = BitVec.ofNat 64 k := by
        rw [← BitVec.add_sub_cancel (BitVec.ofNat 64 j) a, BitVec.add_comm (BitVec.ofNat 64 j) a, heq,
          BitVec.add_comm a (BitVec.ofNat 64 k), BitVec.add_sub_cancel]
      have hnat := congrArg BitVec.toNat hsub
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hnat
      exact hne hnat.symm
    simp only [Arm64.Memory.write64, BitVec.add_zero]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [BitVec.add_zero,
        read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp),
        read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 3 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 2 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 3 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 4 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_eq]
  have h0 : (m.write64 a v).read8 (a + 0#64) = v.extractLsb' 0 8 := by
    simpa [BitVec.add_zero] using hb 0 (by omega)
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  exact pack_extractLsb8 v

private theorem sub_sub_16_toNat (sp : BitVec 64) : (sp - (sp - 16#64)).toNat = 16 := by bv_omega
private theorem sub_self_toNat (sp : BitVec 64) : (sp - sp).toNat = 0 := by bv_omega

private def presetVariant : Preset → Lantern.Models.ARM64.lantern_compute_epoch_at_slot.Variant
  | .mainnet => ⟨none, .mainnet, some .phase0, 0⟩
  | .minimal => ⟨none, .minimal, some .phase0, 1⟩

private theorem presetVariant_mem (p : Preset) :
    presetVariant p ∈ Lantern.Models.ARM64.lantern_compute_epoch_at_slot.variants := by
  cases p <;> decide

private theorem presetVariant_preset (p : Preset) : (presetVariant p).preset = p := by
  cases p <;> rfl

private theorem callee_code_len (p : Preset) :
    ((Lantern.ARM64.lantern_compute_epoch_at_slot.presetWords p).toList.flatMap
      Arm64.Program.wordToBytesLE).length = 20 := by
  cases p <;> decide

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a)
    (hBaseAdm : Lantern.Proofs.ARM64.Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hCalleePreset : HasCalleePreset e a.preset) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.length = 11 ∧
      HoldsU64 f.mem.read8 a.out (ref a.preset m a.state) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p) ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      Returned e f ∧
      (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := e.state.readReg64 (argReg 0) + 48#64, bytes := 8 },
         { write := false, address := e.state.sp - 16#64, bytes := 8 },
         { write := false, address := e.state.sp - 8#64, bytes := 8 }] ∧
      (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := e.state.sp - 16#64, bytes := 8 },
         { write := true, address := e.state.sp - 8#64, bytes := 8 },
         { write := true, address := e.state.readReg64 (argReg 1), bytes := 8 }] ∧
      calls e evs = ["lantern_compute_epoch_at_slot"] ∧
      stackUse e evs ≤ 16 := by
  rcases hCalleePreset with ⟨hText, hEo, hMkEv, calleeBase, hProg, hReach, hCalleeName, hcLoad, hcNotStack⟩
  let s0 := e.state
  have hsb16 : e.stackBytes = 16 := by simpa [spec, stackBytes] using hBaseAdm.stackBytes
  have hpc0 : s0.pc = e.base := by simpa [s0, hEo] using hBaseAdm.pc
  have hsp16 : 16 ≤ s0.sp.toNat := by
    simpa [spec, stackBytes, hsb16] using hBaseAdm.stackRoom
  have hspAligned : s0.spAligned = true := by
    unfold Arm64.State.spAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    have h16 : s0.sp.toNat % 16 = 0 := hBaseAdm.spAligned
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact h16
  have hstackIn : ∀ j < 16, stack e (s0.sp - 16#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack; rw [hsb16]
    have htoNat : (s0.sp - 16#64 + BitVec.ofNat 64 j).toNat = s0.sp.toNat - 16 + j := by
      have := s0.sp.isLt
      rw [BitVec.toNat_add, BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
      omega
    change s0.sp.toNat - 16 ≤ (s0.sp - 16#64 + BitVec.ofNat 64 j).toNat ∧
      (s0.sp - 16#64 + BitVec.ofNat 64 j).toNat < s0.sp.toNat
    rw [htoNat]; omega
  have hfetchAt : ∀ (idx : Fin 6) (mem : Arm64.Memory),
      (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx.val)) =
        decode ((linkedArr e.base calleeBase)[idx.val]'(by simp [linkedArr])) := by
    intro idx mem hcl
    rw [hProg]
    exact fetch_word_at e.base (linkedArr e.base calleeBase) mem hcl idx
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0]
    have hf := hfetchAt ⟨0, by omega⟩ s0.mem (hProg ▸ hBaseAdm.loaded)
    simpa [linkedArr, dec0] using hf
  have hcw0_a : s0.mem.canWrite (s0.sp - 16#64) 8 = true := by
    apply canWrite8_of_canWrite1; intro j hj
    exact (hBaseAdm.stackPerm _ (hstackIn j (by omega))).2
  have hcw0_b : s0.mem.canWrite (s0.sp - 8#64) 8 = true := by
    apply canWrite8_of_canWrite1; intro j hj
    have heq : s0.sp - 8#64 + BitVec.ofNat 64 j = s0.sp - 16#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
    rw [heq]; exact (hBaseAdm.stackPerm _ (hstackIn (8 + j) (by omega))).2
  let s1 := e.prog.evalInst i0 s0
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 8#64) (s0.readReg64 (argReg 30)))).writeReg64 .sp (s0.sp - 16#64)).advancePC) := by
    dsimp only [s1, Arm64.Program.evalInst, execInstWithSvc, i0, execStp]
    have hea : evalAddrMode s0 (.PreIndex .sp (-16#64)) = (s0.sp - 16#64, some (.sp, s0.sp - 16#64)) := by
      simp only [evalAddrMode, State.readReg64, s0]
      have hadd : e.state.sp + (-16#64 : BitVec 64) = e.state.sp - 16#64 := by bv_omega
      rw [hadd]
    have hspA : checkAddrSPAligned s0 (.PreIndex .sp (-16#64)) = true := hspAligned
    have hsub8 : s0.sp - 16#64 + 8#64 = s0.sp - 8#64 := by bv_omega
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub8, hcw0_a, hcw0_b, Arm64.Memory.writeSized, argReg]
    rfl
  have hs1_run : s1.status = .Running := by
    rw [hs1_eq]; simpa [State.advancePC, State.writeReg64, State.writeReg, State.setMem] using hBaseAdm.running
  have hs1_pc : s1.pc = e.base + 4#64 := by
    rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem, hpc0]
  have hs1_sp : s1.sp = s0.sp - 16#64 := by
    rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem]
  have hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 8#64) (s0.readReg64 (argReg 30)) := by
    rw [hs1_eq]; rfl
  have hs1_mem_outside : ∀ p, ¬stack e p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne1 : ∀ k < 8, p ≠ s0.sp - 16#64 + BitVec.ofNat 64 k := fun k hk heq => hp (heq ▸ hstackIn k (by omega))
    have hne2 : ∀ k < 8, p ≠ s0.sp - 8#64 + BitVec.ofNat 64 k := fun k hk heq => by
      have ha : s0.sp - 8#64 + BitVec.ofNat 64 k = s0.sp - 16#64 + BitVec.ofNat 64 (8 + k) := by bv_omega
      exact hp (heq ▸ ha ▸ hstackIn (8 + k) (by omega))
    rw [hs1_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne2, read8_write64_ne_of_forall _ _ _ _ hne1]
  have hload1 : e.prog.CodeLoaded s1.mem := by
    refine codeLoaded_of_mem_eq hBaseAdm.loaded ?_ ?_ ?_
    · intro i hi
      apply hs1_mem_outside
      have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
        have hb : e.prog.base = e.base := by rw [hProg]; rfl
        have hlen : e.prog.code.length = bytes0.size := by rw [hProg, linkedWords, ofWords_code_length]; rfl
        unfold image Within; rw [hb]
        have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          have hpl := hBaseAdm.placed
          rw [hText] at hpl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
        rw [htoNat, hText]; rw [hlen] at hi; omega
      exact fun hst => (hBaseAdm.stackApart _ hst).1 himg
    · intro p; rw [hs1_mem_eq, perm_write64, perm_write64]
    · intro p hp; rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc]
    have hf := hfetchAt ⟨1, by omega⟩ s1.mem (hProg ▸ hload1)
    simpa [linkedArr, dec1] using hf
  let s2 := e.prog.evalInst i1 s1
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
    dsimp only [s2, Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by
    rw [hs2_eq]; simp [State.advancePC, State.writeReg64, hs1_pc]; bv_omega
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_pc, hs2_mem]
    have hf := hfetchAt ⟨2, by omega⟩ s1.mem (hProg ▸ hload1)
    simpa [linkedArr, dec2] using hf
  let s3 := e.prog.evalInst i2 s2
  have hs3_eq : s3 = (s2.writeReg64 (.gpr 0#5) (s2.readReg64 (.gpr 0#5) + 48#64)).advancePC := by
    dsimp only [s3, Arm64.Program.evalInst, execInstWithSvc, i2, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + 12#64 := by
    rw [hs3_eq]; simp [State.advancePC, State.writeReg64, hs2_pc]; bv_omega
  have hs3_mem : s3.mem = s1.mem := by rw [hs3_eq]; exact hs2_mem
  let i3 := Arm64.Instr.bl ((callImm (e.base + 12#64) calleeBase).signExtend 64 <<< 2)
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc, hs3_mem]
    have hf := hfetchAt ⟨3, by omega⟩ s1.mem (hProg ▸ hload1)
    change e.prog.fetchMem s1.mem (e.base + 12#64) = decode (blWord (callImm (e.base + 12#64) calleeBase)) at hf
    rw [hf, decode_blWord]
  let s4 := e.prog.evalInst i3 s3
  have hs4_eq : s4 = (s3.writeReg64 Reg.lr (e.base + 16#64)).setPC calleeBase := by
    dsimp only [s4, Arm64.Program.evalInst, execInstWithSvc, i3]
    have hpc_off : e.base + 12#64 + ((callImm (e.base + 12#64) calleeBase).signExtend 64 <<< 2) = calleeBase := by
      rw [hReach]; bv_omega
    rw [hs3_pc, hpc_off]
    simp [show e.base + 12#64 + 4#64 = e.base + 16#64 by bv_omega]
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = calleeBase := by rw [hs4_eq]; rfl
  have hs4_mem : s4.mem = s1.mem := by rw [hs4_eq]; exact hs3_mem
  have hx0_0 : s0.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
    simpa [argsList] using hBaseAdm.argRegs 0 (by simp [argsList])
  have hx1_0 : s0.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
    simpa [argsList] using hBaseAdm.argRegs 1 (by simp [argsList])
  have hs4_x0 : s4.readReg64 (argReg 0) = addr (a.state + 48) := by
    have hx0_1 : s1.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
      rw [hs1_eq, readReg64_advancePC]
      simpa [State.setMem, State.readReg64, State.writeReg64, State.writeReg, argReg] using hx0_0
    have hx0_2 : s2.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
      rw [hs2_eq, readReg64_advancePC]
      exact (writeReg64_readReg64_diff s1 29#5 0#5 s1.sp (by decide)).trans hx0_1
    have hx0_3 : s3.readReg64 (argReg 0) = addr (a.state + 48) := by
      rw [hs3_eq, readReg64_advancePC]
      change (s2.writeReg64 (.gpr 0#5) (s2.readReg64 (.gpr 0#5) + 48#64)).readReg64 (.gpr 0#5) = _
      rw [writeReg64_readReg64_same s2 0#5 (by decide)]
      rw [show s2.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.state from hx0_2]
      apply BitVec.eq_of_toNat_eq
      have hfit := hEnt.2.1; unfold Fits at hfit
      have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
      have h1 : a.state < 2 ^ 64 := by omega
      have h2 : a.state + 48 < 2 ^ 64 := by omega
      have h3 : (48#64 : BitVec 64).toNat = 48 := rfl
      simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat, h3,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    rw [hs4_eq, readReg64_setPC]
    exact (writeReg64_readReg64_diff s3 30#5 0#5 (e.base + 16#64) (by decide)).trans hx0_3
  have hs4_x1 : s4.readReg64 (argReg 1) = addr a.out := by
    have hx1_1 : s1.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
      rw [hs1_eq, readReg64_advancePC]
      simpa [State.setMem, State.readReg64, State.writeReg64, State.writeReg, argReg] using hx1_0
    have hx1_2 : s2.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
      rw [hs2_eq, readReg64_advancePC]
      exact (writeReg64_readReg64_diff s1 29#5 1#5 s1.sp (by decide)).trans hx1_1
    have hx1_3 : s3.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
      rw [hs3_eq, readReg64_advancePC]
      exact (writeReg64_readReg64_diff s2 0#5 1#5 _ (by decide)).trans hx1_2
    rw [hs4_eq, readReg64_setPC]
    exact (writeReg64_readReg64_diff s3 30#5 1#5 _ (by decide)).trans hx1_3
  have hs4_sp : s4.sp = s0.sp - 16#64 := by
    rw [hs4_eq, hs3_eq, hs2_eq]; simp [State.setPC, State.advancePC, State.writeReg64, hs1_sp]
  have hs4_lr : s4.readReg64 (argReg 30) = e.base + 16#64 := by
    rw [hs4_eq, readReg64_setPC]
    exact writeReg64_readReg64_same s3 30#5 (by decide) _
  have hs4_saved : ∀ k, 18 ≤ k → k ≤ 28 → s4.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    have h1 : s1.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
      rw [hs1_eq, readReg64_advancePC]
      simp [State.setMem, State.writeReg64, State.readReg64, RegFile.read, argReg]
    have h2 : s2.readReg64 (argReg k) = s1.readReg64 (argReg k) := by
      rw [hs2_eq, readReg64_advancePC]
      exact writeReg64_readReg64_diff s1 29#5 (BitVec.ofNat 5 k) _ hne29
    have h3 : s3.readReg64 (argReg k) = s2.readReg64 (argReg k) := by
      rw [hs3_eq, readReg64_advancePC]
      exact writeReg64_readReg64_diff s2 0#5 (BitVec.ofNat 5 k) _ hne0
    rw [hs4_eq, readReg64_setPC]
    exact (writeReg64_readReg64_diff s3 30#5 (BitVec.ofNat 5 k) _ hne30).trans (h3.trans (h2.trans h1))
  -- Callee setup
  let cArgs : Lantern.Reference.ComputeEpochAtSlot.Args := ⟨a.preset, a.state + 48, a.out⟩
  have hcEnt : Lantern.Reference.ComputeEpochAtSlot.spec.entry s4.mem.read8 cArgs := by
    rcases hEnt with ⟨hs8, hsFit, ho8, hoFit, hApart⟩
    have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    unfold Fits at hsFit hoFit; unfold Apart at hApart
    dsimp only [Lantern.Reference.ComputeEpochAtSlot.spec, Fits, Apart, cArgs]
    refine ⟨by omega, ho8, by omega, hoFit, ?_⟩
    rcases hApart with h1 | h2
    · right; omega
    · left; omega
  let eC : Contract.Env :=
    { state := s4
      prog := Arm64.Program.ofWords calleeBase
        (Lantern.ARM64.lantern_compute_epoch_at_slot.presetWords a.preset).toList
      base := calleeBase
      textBytes := 20
      calleeName := e.calleeName
      mkEvent := Lantern.ARM64.lantern_compute_epoch_at_slot.mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hcLoad' : eC.prog.CodeLoaded s4.mem := by
    refine codeLoaded_of_mem_eq hcLoad ?_ ?_ ?_
    · intro i hi
      rw [hs4_mem]
      apply hs1_mem_outside
      apply hcNotStack
      have hlen : eC.prog.code.length = 20 := by
        simp [eC, ofWords_code_length]; cases a.preset <;> decide
      have hsub : (eC.prog.base + BitVec.ofNat 64 i).toNat = calleeBase.toNat + i := by
        have hcl0 := hcLoad
        rw [Arm64.Program.CodeLoaded] at hcl0
        have hpl : calleeBase.toNat + eC.prog.code.length ≤ 2 ^ 64 := hcl0.2.1
        rw [hlen] at hpl hi
        change (calleeBase + BitVec.ofNat 64 i).toNat = calleeBase.toNat + i
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
      unfold Within; rw [hsub]; rw [hlen] at hi; omega
    · intro p; rw [hs4_mem, hs1_mem_eq, perm_write64, perm_write64]
    · intro p hp; rw [hs4_mem, hs1_mem_eq]
      exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hCImg : Lantern.ARM64.lantern_compute_epoch_at_slot.HasImage eC (presetVariant a.preset) := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, rfl⟩
    · dsimp only [eC]; cases a.preset <;> rfl
    · intro off _
      unfold Arm64.Program.externAt? Arm64.Program.hookAtOff?
      dsimp only [eC, Arm64.Program.ofWords]
      rfl
  have hcAdm : Lantern.ARM64.lantern_compute_epoch_at_slot.machine.admissible eC s4.mem.read8 cArgs := by
    refine ⟨⟨⟨presetVariant a.preset, presetVariant_mem a.preset, hCImg⟩, ?_⟩,
      ⟨presetVariant a.preset, presetVariant_mem a.preset, presetVariant_preset a.preset, hCImg⟩⟩
    refine
      { loaded := hcLoad'
        placed := by
          have hcl' := hcLoad'
          rw [Arm64.Program.CodeLoaded] at hcl'
          have h1 : calleeBase.toNat + eC.prog.code.length ≤ 2 ^ 64 := hcl'.2.1
          have hlen : eC.prog.code.length = 20 := by simp [eC, ofWords_code_length]; cases a.preset <;> decide
          rw [hlen] at h1
          exact h1
        running := hs4_run
        pc := by simpa [eC] using hs4_pc
        memory := fun _ => rfl
        argCount := by simp [Lantern.Reference.ComputeEpochAtSlot.argList]
        argRegs := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · simpa [eC, cArgs, Lantern.Reference.ComputeEpochAtSlot.argList] using hs4_x0
          · simpa [eC, cArgs, Lantern.Reference.ComputeEpochAtSlot.argList] using hs4_x1
        argFit := fun x hx => by
          dsimp only [cArgs, Lantern.Reference.ComputeEpochAtSlot.argList] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
          rcases hx with rfl | rfl
          · have := hEnt.2.1; unfold Fits at this; omega
          · have := hEnt.2.2.2.1; unfold Fits at this; omega
        spAligned := by
          have htoNat : s4.sp.toNat = s0.sp.toNat - 16 := by
            rw [hs4_sp, BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]
            have := s0.sp.isLt; omega
          change s4.sp.toNat % 16 = 0
          rw [htoNat]; have h16 : s0.sp.toNat % 16 = 0 := hBaseAdm.spAligned; have := hsp16; omega
        stackBytes := rfl
        stackRoom := Nat.zero_le _
        stackApart := fun p hp => by
          unfold stack at hp; dsimp only [eC] at hp; rw [show (0 : Nat) = 0 from rfl] at hp; omega
        dataApart := fun p hp hc => by
          change Within a.out 8 p at hp
          change Within calleeBase.toNat 20 p at hc
          have hcw := (hBaseAdm.writePerm p hp).2
          simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hcw
          have hidx : (p - calleeBase).toNat < 20 := by
            unfold Within at hc
            have htoNat : (p - calleeBase).toNat = p.toNat - calleeBase.toNat := by
              rw [BitVec.toNat_sub]; have := p.isLt; have := calleeBase.isLt; omega
            rw [htoNat]; omega
          have hpeq : calleeBase + BitVec.ofNat 64 (p - calleeBase).toNat = p := by
            apply BitVec.eq_of_toNat_eq
            have := p.isLt; have := calleeBase.isLt
            unfold Within at hc
            simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
            omega
          have hlen : eC.prog.code.length = 20 := by simp [eC, ofWords_code_length]; cases a.preset <;> decide
          have hcl' := hcLoad'
          rw [Arm64.Program.CodeLoaded] at hcl'
          have hprx := (hcl'.2.2 (p - calleeBase).toNat (by rw [hlen]; exact hidx)).2.1
          change s4.mem.perm (calleeBase + BitVec.ofNat 64 (p - calleeBase).toNat) = some Perm.rx at hprx
          rw [hpeq, hs4_mem, hs1_mem_eq, perm_write64, perm_write64] at hprx
          rw [hprx] at hcw; simp [Perm.rx] at hcw
        stackPerm := fun p hp => by
          unfold stack at hp; dsimp only [eC] at hp; omega
        readPerm := fun p hp => by
          change Within (a.state + 48) 8 p at hp
          have hpv : spec.readable m a p := by
            change Within a.state (beaconStateMinBytes a.preset) p
            have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
            unfold Within at hp ⊢; omega
          have hcr := hBaseAdm.readPerm p hpv
          rw [hs4_mem, hs1_mem_eq]
          refine canRead_of_perm_mono (m1 := s0.mem) (fun q => by rw [perm_write64, perm_write64])
            (fun q hq => isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)) p 1 hcr
        writePerm := fun p hp => by
          change Within a.out 8 p at hp
          have hcw := hBaseAdm.writePerm p hp
          rw [hs4_mem, hs1_mem_eq]
          refine ⟨canRead_of_perm_mono (m1 := s0.mem) (fun q => by rw [perm_write64, perm_write64])
              (fun q hq => isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)) p 1 hcw.1, ?_⟩
          rw [canWrite_of_perm_eq (m1 := s0.mem) (fun q => by rw [perm_write64, perm_write64]) p 1]
          exact hcw.2 }
  obtain ⟨⟨fc, runC, evsC, hwC, rfl⟩, hForallC⟩ :=
    Lantern.ARM64.lantern_compute_epoch_at_slot.equal eC s4.mem.read8 cArgs hcEnt hcAdm
  obtain ⟨hGC, hRetC⟩ := hForallC fc (project eC fc evsC) ⟨evsC, hwC, rfl⟩
  obtain ⟨sc1, sc2, sc3, sc4, sc5, hsc1, hsc2, hsc3, hsc4, hsc5, hwC0, _, _, _,
    _, _, _, _, _, _, hsc5_mem, _, _, _, _⟩ :=
    Lantern.ARM64.lantern_compute_epoch_at_slot.exec_run hcEnt hcAdm
  obtain ⟨hfc_eq, hevsC_eq⟩ := DWalk.unique hwC hwC0
  have hfc_run : fc.status = .Running := hwC.alive
  have hfc_pc : fc.pc = e.base + 16#64 := by simpa [Contract.ret, eC, hs4_lr] using hRetC.1
  have hfc_sp : fc.sp = s0.sp - 16#64 := by simpa [eC, hs4_sp] using hRetC.2.1
  have hfc_x0 : (fc.readReg64 (argReg 0)).toNat = Status.OK := by
    simpa [project] using hGC.result.1
  have hPermC : ∀ p, fc.mem.perm p = s4.mem.perm p := by
    intro p; rw [hfc_eq, hsc5_mem]; exact perm_write64 _ _ _ _
  have hLazyC : ∀ p, s4.mem.isLazyFree p = false → fc.mem.isLazyFree p = false := by
    intro p hp; rw [hfc_eq, hsc5_mem]; exact isLazyFree_write64_false _ _ _ _ hp
  have hfc_mem_outside : ∀ p, ¬Within a.out 8 p → fc.mem.read8 p = s4.mem.read8 p := by
    intro p hp
    exact hGC.unchanged p hp (fun h => h) (fun hst => by
      change stack eC p at hst; unfold stack at hst; dsimp only [eC] at hst; omega)
  have hfc_load : e.prog.CodeLoaded fc.mem := by
    refine codeLoaded_of_mem_eq hload1 ?_ ?_ ?_
    · intro i hi
      rw [← hs4_mem]
      apply hfc_mem_outside
      have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
        have hb : e.prog.base = e.base := by rw [hProg]; rfl
        have hlen : e.prog.code.length = bytes0.size := by rw [hProg, linkedWords, ofWords_code_length]; rfl
        unfold image Within; rw [hb]
        have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          have hpl := hBaseAdm.placed
          rw [hText] at hpl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
        rw [htoNat, hText]; rw [hlen] at hi; omega
      exact fun hw => hBaseAdm.dataApart _ hw himg
    · intro p; rw [hPermC, hs4_mem]
    · intro p hp; exact hLazyC p (by rw [hs4_mem]; exact hp)
  -- Step 4: ldp x29, x30, [sp], #16
  have hf4 : e.prog.fetchMem fc.mem fc.pc = some i4 := by
    rw [hfc_pc]
    have hf := hfetchAt ⟨4, by omega⟩ fc.mem (hProg ▸ hfc_load)
    simpa [linkedArr, dec4] using hf
  have hfc_cr0 : fc.mem.canRead (s0.sp - 16#64) 8 = true := by
    have hcr := canRead8_of_canRead1 s0.mem (s0.sp - 16#64) fun j hj =>
      (hBaseAdm.stackPerm _ (hstackIn j (by omega))).1
    have hcr1 := canRead_of_perm_mono (m1 := s0.mem) (m2 := s1.mem)
      (fun q => by rw [hs1_mem_eq, perm_write64, perm_write64])
      (fun q hq => by rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq))
      (s0.sp - 16#64) 8 hcr
    exact canRead_of_perm_mono (m1 := s4.mem) (m2 := fc.mem) hPermC hLazyC (s0.sp - 16#64) 8 (hs4_mem ▸ hcr1)
  have hfc_cr1 : fc.mem.canRead (s0.sp - 8#64) 8 = true := by
    have hcr := canRead8_of_canRead1 s0.mem (s0.sp - 8#64) fun j hj => by
      have ha : s0.sp - 8#64 + BitVec.ofNat 64 j = s0.sp - 16#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
      rw [ha]; exact (hBaseAdm.stackPerm _ (hstackIn (8 + j) (by omega))).1
    have hcr1 := canRead_of_perm_mono (m1 := s0.mem) (m2 := s1.mem)
      (fun q => by rw [hs1_mem_eq, perm_write64, perm_write64])
      (fun q hq => by rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq))
      (s0.sp - 8#64) 8 hcr
    exact canRead_of_perm_mono (m1 := s4.mem) (m2 := fc.mem) hPermC hLazyC (s0.sp - 8#64) 8 (hs4_mem ▸ hcr1)
  have hfc_sp_aligned : checkAddrSPAligned fc (.PostIndex .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg
    change fc.spAligned = true
    unfold Arm64.State.spAligned
    rw [hfc_sp]
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    have h16 : s0.sp.toNat % 16 = 0 := hBaseAdm.spAligned
    have h16_le : 16 ≤ s0.sp.toNat := hsp16
    have htoNat : (s0.sp - 16#64).toNat = s0.sp.toNat - 16 := by
      have := s0.sp.isLt
      rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, htoNat]
    change (s0.sp.toNat - 16) % 16 = 0; omega
  have hfc_read_x29 : fc.mem.read64 (s0.sp - 16#64) = s0.readReg64 (argReg 29) := by
    have hsame : ∀ k < 8, fc.mem.read8 (s0.sp - 16#64 + BitVec.ofNat 64 k) =
        s1.mem.read8 (s0.sp - 16#64 + BitVec.ofNat 64 k) := by
      intro k hk
      rw [← hs4_mem]
      exact hfc_mem_outside _ fun hw => (hBaseAdm.stackApart _ (hstackIn k (by omega))).2.2 hw
    have hread_eq : fc.mem.read64 (s0.sp - 16#64) = s1.mem.read64 (s0.sp - 16#64) := by
      unfold Arm64.Memory.read64; dsimp only
      have h0 : fc.mem.read8 (s0.sp - 16#64 + 0#64) = s1.mem.read8 (s0.sp - 16#64 + 0#64) := hsame 0 (by omega)
      rw [h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
        hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
    have hne : ∀ k < 8, ∀ j < 8, s0.sp - 16#64 + BitVec.ofNat 64 k ≠ s0.sp - 8#64 + BitVec.ofNat 64 j := by
      intro k hk j hj heq; exfalso; bv_omega
    have hs1_r : s1.mem.read64 (s0.sp - 16#64) =
        (s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (argReg 29))).read64 (s0.sp - 16#64) := by
      rw [hs1_mem_eq]
      unfold Arm64.Memory.read64; dsimp only
      have hb (k : Nat) (hk : k < 8) :=
        read8_write64_ne_of_forall (s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (argReg 29)))
          (s0.sp - 8#64) (s0.readReg64 (argReg 30)) (s0.sp - 16#64 + BitVec.ofNat 64 k) (hne k hk)
      rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
        hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
    rw [hread_eq, hs1_r, read64_write64]
  have hfc_read_x30 : fc.mem.read64 (s0.sp - 8#64) = s0.readReg64 (argReg 30) := by
    have hsame : ∀ k < 8, fc.mem.read8 (s0.sp - 8#64 + BitVec.ofNat 64 k) =
        s1.mem.read8 (s0.sp - 8#64 + BitVec.ofNat 64 k) := by
      intro k hk
      rw [← hs4_mem]
      apply hfc_mem_outside
      have ha : s0.sp - 8#64 + BitVec.ofNat 64 k = s0.sp - 16#64 + BitVec.ofNat 64 (8 + k) := by bv_omega
      exact fun hw => (hBaseAdm.stackApart _ (ha ▸ hstackIn (8 + k) (by omega))).2.2 hw
    have hread_eq : fc.mem.read64 (s0.sp - 8#64) = s1.mem.read64 (s0.sp - 8#64) := by
      unfold Arm64.Memory.read64; dsimp only
      rw [hsame 0 (by omega), hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
        hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
    rw [hread_eq, hs1_mem_eq, read64_write64]
  let s5 := e.prog.evalInst i4 fc
  have hs5_eq : s5 = (((fc.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5)
      (s0.readReg64 (argReg 29))).writeReg64 (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC := by
    dsimp only [s5, Arm64.Program.evalInst, execInstWithSvc, i4, execLdp]
    have hea : evalAddrMode fc (.PostIndex .sp 16#64) = (s0.sp - 16#64, some (.sp, s0.sp)) := by
      simp only [evalAddrMode, State.readReg64, hfc_sp]
      have hadd : s0.sp - 16#64 + 16#64 = s0.sp := by bv_omega
      rw [hadd]
    have hsub8 : s0.sp - 16#64 + 8#64 = s0.sp - 8#64 := by bv_omega
    simp only [hfc_sp_aligned, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub8, hfc_cr0, hfc_cr1, Arm64.Memory.readSized]
    rw [hfc_read_x29, hfc_read_x30]
    rfl
  have hs5_run : s5.status = .Running := by
    rw [hs5_eq]; simpa [State.advancePC, State.writeReg64, State.writeReg] using hfc_run
  have hs5_pc : s5.pc = e.base + 20#64 := by
    rw [hs5_eq]; simp [State.advancePC, State.writeReg64, hfc_pc]; bv_omega
  have hs5_mem : s5.mem = fc.mem := by rw [hs5_eq]; rfl
  have hload5 : e.prog.CodeLoaded s5.mem := hs5_mem ▸ hfc_load
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hs5_pc]
    have hf := hfetchAt ⟨5, by omega⟩ s5.mem (hProg ▸ hload5)
    simp only [linkedArr] at hf
    rw [hf]
    exact dec5
  let s6 := e.prog.evalInst i5 s5
  have hs6_eq : s6 = s5.setPC (s0.readReg64 (argReg 30)) := by
    dsimp only [s6, Arm64.Program.evalInst, execInstWithSvc, i5]
    have hlr : s5.readReg64 (.gpr 30#5) = s0.readReg64 (argReg 30) := by
      rw [hs5_eq, readReg64_advancePC]
      exact writeReg64_readReg64_same _ 30#5 (by decide) _
    rw [hlr]
  -- Compose full DWalk via dwalk_compose_call_rel
  have hs6_run : (e.prog.evalInst i5 s5).status = .Running := by
    show s6.status = .Running
    rw [hs6_eq]
    exact hs5_run
  have hwAfter : DWalk e.prog e.mkEvent 0 fc s6 [e.mkEvent i4 fc, e.mkEvent i5 s5] := by
    refine .step hfc_run hf4 (fun h => by cases h.1) ?_
    exact .last hs5_run hf5 rfl hs6_run
  have hTargetC_orig : ∀ ev ∈ evsC, ev.target = none := by
    intro ev hev
    rw [hevsC_eq] at hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · rfl
    · cases a.preset <;> rfl
    · rfl
    · rfl
    · rfl
  have hLenC_orig : evsC.length = 5 := by rw [hevsC_eq]; rfl
  have hCompose :=
    dwalk_compose_call_rel
      (base1 := calleeBase)
      (base2 := e.base)
      (w1 := (Lantern.ARM64.lantern_compute_epoch_at_slot.presetWords a.preset).toList)
      (w2 := linkedWords e.base calleeBase)
      (mk1 := eC.mkEvent)
      (mk2 := e.mkEvent)
      (fun i s => by rw [hMkEv]; rfl)
      (fun i s => by rw [hMkEv]; rfl)
      (fun i s ht => by
        rw [hMkEv]
        cases i <;>
          simp [eC, Lantern.ARM64.lantern_compute_epoch_at_slot.mkEv,
            Lantern.ARM64.lantern_compute_epoch_at_slot.callTarget, mkEvent] at ht ⊢)
      (k := 1) (by omega)
      (by simpa [eC] using hwC)
      hTargetC_orig
      (by simpa [← hProg] using hwAfter)
  obtain ⟨evsC_mk, hwCalleeLifted0, hLenC_eq, hAccC_eq, hTargetC, hLowC_eq⟩ := hCompose
  have hwCalleeLifted :
      DWalk e.prog e.mkEvent 1 s4 s6 (evsC_mk ++ [e.mkEvent i4 fc, e.mkEvent i5 s5]) := by
    simpa [← hProg] using hwCalleeLifted0
  let evs :=
    [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3] ++
      evsC_mk ++ [e.mkEvent i4 fc, e.mkEvent i5 s5]
  have hwFull : DWalk e.prog e.mkEvent 0 e.state s6 evs := by
    have hw3 : DWalk e.prog e.mkEvent 0 s3 s6
        (e.mkEvent i3 s3 :: (evsC_mk ++ [e.mkEvent i4 fc, e.mkEvent i5 s5])) :=
      .step hs3_run hf3 (fun h => by cases h.1) hwCalleeLifted
    have hw2 : DWalk e.prog e.mkEvent 0 s2 s6
        (e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: (evsC_mk ++ [e.mkEvent i4 fc, e.mkEvent i5 s5])) :=
      .step hs2_run hf2 (fun h => by cases h.1) hw3
    have hw1 : DWalk e.prog e.mkEvent 0 s1 s6
        (e.mkEvent i1 s1 :: e.mkEvent i2 s2 :: e.mkEvent i3 s3 ::
          (evsC_mk ++ [e.mkEvent i4 fc, e.mkEvent i5 s5])) :=
      .step hs1_run hf1 (fun h => by cases h.1) hw2
    have hw0 : DWalk e.prog e.mkEvent 0 s0 s6 evs := by
      simpa [evs, List.cons_append, List.append_assoc] using
        DWalk.step hBaseAdm.running hf0 (fun h => by cases h.1) hw1
    exact hw0
  have hLenC : evsC_mk.length = 5 := hLenC_eq.trans hLenC_orig
  have hsc1_x1 : sc1.readReg64 (.gpr 1#5) = s4.readReg64 (.gpr 1#5) := by
    rw [hsc1]
    dsimp only [Arm64.Program.evalInst, execInstWithSvc,
      Lantern.ARM64.lantern_compute_epoch_at_slot.inst0, execLdr]
    split
    · rfl
    · split
      · rfl
      · rw [readReg64_advancePC]
        exact writeReg64_readReg64_diff _ 2#5 1#5 _ (by decide)
  have hsc2_x1 : sc2.readReg64 (.gpr 1#5) = s4.readReg64 (.gpr 1#5) := by
    rw [hsc2]
    dsimp only [Arm64.Program.evalInst, execInstWithSvc,
      Lantern.ARM64.lantern_compute_epoch_at_slot.inst1, execBitfield]
    rw [readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 2#5 1#5 _ (by decide)).trans hsc1_x1
  have hReadsC : (evsC_mk.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := s4.readReg64 (argReg 0), bytes := 8 }] := by
    rw [hAccC_eq, hevsC_eq]
    simp [eC, Lantern.ARM64.lantern_compute_epoch_at_slot.mkEv,
      Lantern.Models.ARM64.dataAccesses, evalAddrMode,
      Arm64.State.readReg64,
      Lantern.ARM64.lantern_compute_epoch_at_slot.inst0,
      Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
      Lantern.ARM64.lantern_compute_epoch_at_slot.inst2,
      Lantern.ARM64.lantern_compute_epoch_at_slot.inst3,
      Lantern.ARM64.lantern_compute_epoch_at_slot.inst4,
      argReg]
  have hWritesC : (evsC_mk.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s4.readReg64 (argReg 1), bytes := 8 }] := by
    rw [hAccC_eq, hevsC_eq]
    simp [eC, Lantern.ARM64.lantern_compute_epoch_at_slot.mkEv,
      Lantern.Models.ARM64.dataAccesses, evalAddrMode,
      Arm64.State.readReg64,
      Lantern.ARM64.lantern_compute_epoch_at_slot.inst0,
      Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
      Lantern.ARM64.lantern_compute_epoch_at_slot.inst2,
      Lantern.ARM64.lantern_compute_epoch_at_slot.inst3,
      Lantern.ARM64.lantern_compute_epoch_at_slot.inst4,
      argReg]
    exact hsc2_x1
  -- Output, unchanged, return invariant
  have hs6_mem : s6.mem = fc.mem := by rw [hs6_eq]; exact hs5_mem
  have hs6_read_eq : s6.mem.read8 = fc.mem.read8 := by rw [hs6_mem]
  have hu64_eq : u64At s4.mem.read8 (a.state + 48) = u64At m (a.state + beaconStateSlotOffset) := by
    apply readLE_eq_of_pointwise
    intro j hj
    have hin : Within a.state (beaconStateMinBytes a.preset) (addr (a.state + 48 + j)) := by
      unfold Within
      have hfit := hEnt.2.1; unfold Fits at hfit
      have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
      have hlt64 : a.state + 48 + j < 2 ^ 64 := by omega
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      omega
    have hnst : ¬stack e (addr (a.state + 48 + j)) := fun hst => (hBaseAdm.stackApart _ hst).2.1 hin
    rw [hs4_mem, hs1_mem_outside _ hnst, hBaseAdm.memory]
  have href_eq : ref a.preset m a.state =
      Lantern.Reference.ComputeEpochAtSlot.ref a.preset (u64At s4.mem.read8 (a.state + 48)) := by
    rw [ref_eq_computeEpochAtSlot, hu64_eq]
  have hOut : HoldsU64 s6.mem.read8 a.out (ref a.preset m a.state) := by
    rw [hs6_read_eq, href_eq]; exact hGC.result.2
  have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → s6.mem.read8 p = m p := by
    intro p hnw hnst
    rw [hs6_read_eq, hfc_mem_outside p hnw, hs4_mem, hs1_mem_outside p hnst, hBaseAdm.memory]
  have hStatus : (s6.readReg64 (argReg 0)).toNat = Status.OK := by
    have hr0 : s5.readReg64 (argReg 0) = fc.readReg64 (argReg 0) := by
      rw [hs5_eq, readReg64_advancePC]
      exact (writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide)).trans
        ((writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)).trans
          (by simp [Arm64.State.writeReg64, Arm64.State.readReg64, argReg]))
    rw [hs6_eq, readReg64_setPC, hr0]; exact hfc_x0
  have hReturned : Returned e s6 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs6_eq]; rfl
    · rw [hs6_eq]; change s5.sp = e.state.sp; rw [hs5_eq]; rfl
    · intro k hk1 hk2
      rcases (by omega : k = 29 ∨ (19 ≤ k ∧ k ≤ 28)) with rfl | ⟨hk1', hk2'⟩
      · rw [hs6_eq, readReg64_setPC, hs5_eq, readReg64_advancePC]
        exact (writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide)).trans
          (writeReg64_readReg64_same _ 29#5 (by decide) _)
      · have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
          intro heq; have hn := congrArg BitVec.toNat heq
          have h29 : (29#5 : BitVec 5).toNat = 29 := rfl
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5), h29] at hn
          omega
        have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
          intro heq; have hn := congrArg BitVec.toNat heq
          have h30 : (30#5 : BitVec 5).toNat = 30 := rfl
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5), h30] at hn
          omega
        have hfc_saved : fc.readReg64 (argReg k) = s4.readReg64 (argReg k) :=
          hRetC.2.2.1 k hk1 hk2
        have h5_saved : s5.readReg64 (argReg k) = fc.readReg64 (argReg k) := by
          rw [hs5_eq, readReg64_advancePC]
          exact (writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30).trans
            ((writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29).trans
              (by simp [Arm64.State.writeReg64, Arm64.State.readReg64, argReg]))
        rw [hs6_eq, readReg64_setPC, h5_saved, hfc_saved, hs4_saved k (by omega) hk2']
    · have hfc_18 : fc.readReg64 (argReg 18) = s4.readReg64 (argReg 18) := hRetC.2.2.2
      have h5_18 : s5.readReg64 (argReg 18) = fc.readReg64 (argReg 18) := by
        rw [hs5_eq, readReg64_advancePC]
        exact (writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide)).trans
          ((writeReg64_readReg64_diff _ 29#5 18#5 _ (by decide)).trans
            (by simp [Arm64.State.writeReg64, Arm64.State.readReg64, argReg]))
      rw [hs6_eq, readReg64_setPC, h5_18, hfc_18, hs4_saved 18 (by omega) (by omega)]
  -- Trace properties
  have hEvLen : evs.length = 11 := by
    dsimp only [evs]
    simp [List.length_append, hLenC]
  have ha0 : (e.mkEvent i0 s0).accesses = [{ write := true, address := s0.sp - 16#64, bytes := 8 },
      { write := true, address := s0.sp - 8#64, bytes := 8 }] := by
    rw [hMkEv]; simp [mkEvent, i0, dataAccesses, evalAddrMode, State.readReg64, s0]; constructor <;> bv_omega
  have ha1 : (e.mkEvent i1 s1).accesses = [] := by rw [hMkEv]; rfl
  have ha2 : (e.mkEvent i2 s2).accesses = [] := by rw [hMkEv]; rfl
  have ha3 : (e.mkEvent i3 s3).accesses = [] := by rw [hMkEv]; rfl
  have ha4 : (e.mkEvent i4 fc).accesses = [{ write := false, address := s0.sp - 16#64, bytes := 8 },
      { write := false, address := s0.sp - 8#64, bytes := 8 }] := by
    rw [hMkEv]; simp [mkEvent, i4, dataAccesses, evalAddrMode, State.readReg64, hfc_sp]; bv_omega
  have ha5 : (e.mkEvent i5 s5).accesses = [] := by rw [hMkEv]; rfl
  have hs4_x0' : s4.readReg64 (argReg 0) = e.state.readReg64 (argReg 0) + 48#64 := by
    rw [hs4_x0, hx0_0]
    apply BitVec.eq_of_toNat_eq
    have hfit := hEnt.2.1; unfold Fits at hfit
    have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have h1 : a.state < 2 ^ 64 := by omega
    have h2 : a.state + 48 < 2 ^ 64 := by omega
    have h3 : (48#64 : BitVec 64).toNat = 48 := rfl
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat, h3,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hs4_x1' : s4.readReg64 (argReg 1) = e.state.readReg64 (argReg 1) := by
    rw [hs4_x1, hx1_0]
  have hAccR : (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := e.state.readReg64 (argReg 0) + 48#64, bytes := 8 },
       { write := false, address := e.state.sp - 16#64, bytes := 8 },
       { write := false, address := e.state.sp - 8#64, bytes := 8 }] := by
    have hfl : (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
        ((evsC_mk.flatMap Event.accesses).filter (fun da => da.write == false)) ++
          [{ write := false, address := s0.sp - 16#64, bytes := 8 },
           { write := false, address := s0.sp - 8#64, bytes := 8 }] := by
      dsimp only [evs]
      simp [List.flatMap_cons, List.flatMap_append, List.filter_append, ha0, ha1, ha2, ha3, ha4, ha5]
    rw [hfl, hReadsC, hs4_x0']
    rfl
  have hAccW : (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := e.state.sp - 16#64, bytes := 8 },
       { write := true, address := e.state.sp - 8#64, bytes := 8 },
       { write := true, address := e.state.readReg64 (argReg 1), bytes := 8 }] := by
    have hfl : (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := s0.sp - 16#64, bytes := 8 },
         { write := true, address := s0.sp - 8#64, bytes := 8 }] ++
        ((evsC_mk.flatMap Event.accesses).filter (fun da => da.write == true)) := by
      dsimp only [evs]
      simp [List.flatMap_cons, List.flatMap_append, List.filter_append, ha0, ha1, ha2, ha3, ha4, ha5]
    rw [hfl, hWritesC, hs4_x1']
    rfl
  have hCallsEq : calls e evs = ["lantern_compute_epoch_at_slot"] := by
    have ht0 : (e.mkEvent i0 s0).target = none := by rw [hMkEv]; rfl
    have ht1 : (e.mkEvent i1 s1).target = none := by rw [hMkEv]; rfl
    have ht2 : (e.mkEvent i2 s2).target = none := by rw [hMkEv]; rfl
    have ht3 : (e.mkEvent i3 s3).target = some calleeBase := by
      rw [hMkEv]; simp only [mkEvent, i3]
      have hpc_off : e.base + 12#64 + ((callImm (e.base + 12#64) calleeBase).signExtend 64 <<< 2) = calleeBase := by
        rw [hReach]; bv_omega
      rw [hs3_pc, hpc_off]
    have ht4 : (e.mkEvent i4 fc).target = none := by rw [hMkEv]; rfl
    have ht5 : (e.mkEvent i5 s5).target = none := by rw [hMkEv]; rfl
    have hcallsC : evsC_mk.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      have aux : ∀ l : List Event, (∀ ev ∈ l, ev.target = none) →
          l.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filterMap_cons, hl x (List.mem_cons_self ..), Option.map_none]
          exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      exact aux evsC_mk hTargetC
    unfold calls
    dsimp only [evs]
    simp [List.filterMap_append, ht0, ht1, ht2, ht3, ht4, ht5, hcallsC, hCalleeName]
  have hStackUse : stackUse e evs ≤ 16 := by
    apply stackUse_le_of_all
    intro ev hev
    have hlowC : ∀ ev' ∈ evsC_mk, (s0.sp - ev'.low).toNat ≤ 16 := by
      intro ev' hev'
      have hlow_mem : ev'.low ∈ evsC.map Event.low := by
        rw [← hLowC_eq]
        exact List.mem_map.mpr ⟨ev', hev', rfl⟩
      obtain ⟨evC, hevC, hevC_low⟩ := List.mem_map.mp hlow_mem
      have hle0 : (eC.state.sp - ev'.low).toNat ≤ 0 := by
        rw [← hevC_low]
        have hst := hGC.stack
        simp only [project, Contract.stackUse] at hst
        have hmem : (eC.state.sp - evC.low).toNat ∈
            evsC.map (fun ev => (eC.state.sp - ev.low).toNat) :=
          List.mem_map.mpr ⟨evC, hevC, rfl⟩
        have hle_fold : ∀ (l : List Nat) (acc x : Nat), x ∈ l → x ≤ l.foldl max acc := by
          intro l acc x hx
          induction l generalizing acc with
          | nil => cases hx
          | cons y ys ih =>
            simp only [List.mem_cons] at hx
            simp only [List.foldl_cons]
            rcases hx with rfl | hx'
            · have hmono : ∀ (l' : List Nat) (a' : Nat), a' ≤ l'.foldl max a' := by
                intro l'
                induction l' with
                | nil => intro a'; exact Nat.le_refl _
                | cons z zs ih' => intro a'; simp only [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left _ _) (ih' _)
              exact Nat.le_trans (Nat.le_max_right _ _) (hmono ys _)
            · exact ih (max acc y) hx'
        exact Nat.le_trans (hle_fold _ 0 _ hmem) hst
      have hev_sp : ev'.low = s4.sp := by
        have h0 : (s4.sp - ev'.low).toNat = 0 := Nat.eq_zero_of_le_zero hle0
        have hsub0 : s4.sp - ev'.low = 0#64 := BitVec.eq_of_toNat_eq h0
        have h := congrArg (· + ev'.low) hsub0
        simpa [BitVec.sub_add_cancel] using h.symm
      rw [hev_sp, hs4_sp]
      change (s0.sp - (s0.sp - 16#64)).toNat ≤ 16
      rw [sub_sub_16_toNat]; decide
    have hs2_sp : s2.sp = s0.sp - 16#64 := by rw [hs2_eq]; exact hs1_sp
    have hs3_sp : s3.sp = s0.sp - 16#64 := by rw [hs3_eq]; exact hs2_sp
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_eq]; rfl
    simp only [evs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hev
    rcases hev with ((rfl | rfl | rfl | rfl) | hevC) | rfl | rfl
    · rw [hMkEv]; dsimp only [mkEvent]; change (s0.sp - s0.sp).toNat ≤ 16; rw [sub_self_toNat]; decide
    · rw [hMkEv]; dsimp only [mkEvent]; change (s0.sp - s1.sp).toNat ≤ 16; rw [hs1_sp, sub_sub_16_toNat]; decide
    · rw [hMkEv]; dsimp only [mkEvent]; change (s0.sp - s2.sp).toNat ≤ 16; rw [hs2_sp, sub_sub_16_toNat]; decide
    · rw [hMkEv]; dsimp only [mkEvent]; change (s0.sp - s3.sp).toNat ≤ 16; rw [hs3_sp, sub_sub_16_toNat]; decide
    · exact hlowC ev hevC
    · rw [hMkEv]; dsimp only [mkEvent]; change (s0.sp - fc.sp).toNat ≤ 16; rw [hfc_sp, sub_sub_16_toNat]; decide
    · rw [hMkEv]; dsimp only [mkEvent]; change (s0.sp - s5.sp).toNat ≤ 16; rw [hs5_sp, sub_self_toNat]; decide
  exact ⟨s6, evs, hwFull, hEvLen, hOut, hUnch, hStatus, hReturned, hAccR, hAccW, hCallsEq, hStackUse⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hEnt hadm
  rcases hadm with ⟨⟨_, hBaseAdm⟩, hCP⟩
  obtain ⟨f, evs, hw, hLen, hOut, hUnch, hStatus, hRet, hAccR, hAccW, hCalls, hStack⟩ :=
    eval_fn e m a hEnt hBaseAdm hCP
  refine ⟨⟨f, project e f evs, evs, hw, rfl⟩, ?_⟩
  intro f' r' ⟨evs', hw', hr'⟩
  obtain ⟨hf_eq, hevs_eq⟩ := DWalk.unique hw' hw
  subst hf_eq hevs_eq
  rw [hr']
  have hsb16 : e.stackBytes = 16 := by simpa [spec, stackBytes] using hBaseAdm.stackBytes
  have hsp16 : 16 ≤ e.state.sp.toNat := by
    simpa [spec, stackBytes, hsb16] using hBaseAdm.stackRoom
  have hstackIn : ∀ j < 16, stack e (e.state.sp - 16#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack; rw [hsb16]
    have htoNat : (e.state.sp - 16#64 + BitVec.ofNat 64 j).toNat = e.state.sp.toNat - 16 + j := by
      have := e.state.sp.isLt
      rw [BitVec.toNat_add, BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
      omega
    rw [htoNat]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hRet⟩
  · exact ⟨hStatus, hOut⟩
  · intro p hp
    simp only [project, dataBytes, hAccW, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨da, hda, hpa⟩, hnst, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with rfl | rfl | rfl
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
      rcases hpa with ⟨j, hj, rfl⟩
      exact absurd (hstackIn j (by omega)) hnst
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
      rcases hpa with ⟨j, hj, rfl⟩
      have ha : e.state.sp - 8#64 + BitVec.ofNat 64 j = e.state.sp - 16#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
      exact absurd (ha ▸ hstackIn (8 + j) (by omega)) hnst
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
      rcases hpa with ⟨j, hj, rfl⟩
      have hx1 : e.state.readReg64 (argReg 1) = addr a.out := by
        simpa [argsList] using hBaseAdm.argRegs 1 (by simp [argsList])
      rw [hx1]
      left
      show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
      unfold Within
      have hfit := hEnt.2.2.2.1; unfold Fits at hfit
      have hnatk : (addr a.out + BitVec.ofNat 64 j).toNat = a.out + j := by
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
      rw [hnatk]; omega
  · intro p hp
    simp only [project, dataBytes, hAccR, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨da, hda, hpa⟩, hnst, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with rfl | rfl | rfl
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
      rcases hpa with ⟨j, hj, rfl⟩
      have hx0 : e.state.readReg64 (argReg 0) = addr a.state := by
        simpa [argsList] using hBaseAdm.argRegs 0 (by simp [argsList])
      rw [hx0]
      left
      show Within a.state (beaconStateMinBytes a.preset) (addr a.state + 48#64 + BitVec.ofNat 64 j)
      unfold Within
      have hfit := hEnt.2.1; unfold Fits at hfit
      have hmin : 48 + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
      have h1 : a.state < 2 ^ 64 := by omega
      have h2 : a.state + 48 < 2 ^ 64 := by omega
      have h3 : (48#64 : BitVec 64).toNat = 48 := rfl
      have h4 : a.state + 48 + j < 2 ^ 64 := by omega
      have hnatk : (addr a.state + 48#64 + BitVec.ofNat 64 j).toNat = a.state + 48 + j := by
        simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat, h3,
          Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
        exact Nat.mod_eq_of_lt h4
      rw [hnatk]; omega
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
      rcases hpa with ⟨j, hj, rfl⟩
      exact absurd (hstackIn j (by omega)) hnst
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
      rcases hpa with ⟨j, hj, rfl⟩
      have ha : e.state.sp - 8#64 + BitVec.ofNat 64 j = e.state.sp - 16#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
      exact absurd (ha ▸ hstackIn (8 + j) (by omega)) hnst
  · intro p hnw _ hnst; exact hUnch p hnw hnst
  · intro h; exact absurd hStatus h
  · intro _; rfl
  · intro c hc; change c ∈ calls e evs' at hc; rw [hCalls] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [hc]; simp [spec]
  · change stackUse e evs' ≤ spec.stackBound .arm64 m a
    simpa [spec, stackBytes] using hStack
  · change evs'.length ≤ stepBound m a
    rw [hLen]; exact Nat.le_refl _
  · change ([] : List OS.BoundaryCall) = []
    rfl

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 he1 he2 hadm1 hadm2 hpub _ hex1 hex2
  change Lantern.Proofs.ARM64.Contract.Env at e1 e2
  rcases hadm1 with ⟨⟨_, hadm1⟩, hCP1⟩
  rcases hadm2 with ⟨⟨_, hadm2⟩, hCP2⟩
  obtain ⟨f1', evs1, hw1, hLen1, _, _, _, _, hAccR1, hAccW1, hCalls1, _⟩ :=
    eval_fn e1 m1 a he1 hadm1 hCP1
  obtain ⟨f2', evs2, hw2, hLen2, _, _, _, _, hAccR2, hAccW2, hCalls2, _⟩ :=
    eval_fn e2 m2 a he2 hadm2 hCP2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨hf1_eq, hevs1_eq⟩ := DWalk.unique hw1' hw1
  obtain ⟨hf2_eq, hevs2_eq⟩ := DWalk.unique hw2' hw2
  subst hf1_eq hevs1_eq hf2_eq hevs2_eq
  rcases hpub with ⟨hbase, htext, _, hstackB, _, hsp, hregs⟩
  have hx0 : e1.state.readReg64 (argReg 0) = e2.state.readReg64 (argReg 0) :=
    hregs 0 (Or.inl (by decide))
  have hx1 : e1.state.readReg64 (argReg 1) = e2.state.readReg64 (argReg 1) :=
    hregs 1 (Or.inl (by decide))
  have hfilt : ∀ xs : List Lantern.Reference.Address,
      xs.filter (fun p => !decide (stack e1 p) && !decide (image e1 p)) =
      xs.filter (fun p => !decide (stack e2 p) && !decide (image e2 p)) := by
    intro xs
    congr 1; funext p
    have hs : decide (stack e1 p) = decide (stack e2 p) := by
      rw [decide_eq_decide]; simp [stack, hsp, hstackB]
    have hi : decide (image e1 p) = decide (image e2 p) := by
      rw [decide_eq_decide]; simp [image, hbase, htext]
    rw [hs, hi]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, dataBytes, hAccR1, hAccR2]
    rw [hx0, hsp]
    exact hfilt _
  · simp only [project, dataBytes, hAccW1, hAccW2]
    rw [hx1, hsp]
    exact hfilt _
  · simp [project, hCalls1, hCalls2]
  · simp [project, hLen1, hLen2]

/-! ## Non-vacuity witness -/

section Witness

private def wBase : BitVec 64 := 0x1000#64
private def wCalleeBase : BitVec 64 := 0x2000#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨.minimal, 0x100000, 0x200000⟩
private def wProg : Arm64.Program := Arm64.Program.ofWords wBase (linkedWords wBase wCalleeBase)
private def wCalleeProg : Arm64.Program :=
  Arm64.Program.ofWords wCalleeBase
    (Lantern.ARM64.lantern_compute_epoch_at_slot.presetWords .minimal).toList

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if Within wArgs.state (beaconStateMinBytes .minimal) p then some (some Perm.rw, 0#8)
      else if Within wArgs.out 8 p then some (some Perm.rw, 0#8)
      else if Within (wSp.toNat - 16) 16 p then some (some Perm.rw, 0#8)
      else if Within wCalleeBase.toNat 20 p then
        (mkCodeMem wCalleeBase wCalleeProg).cells p
      else (mkCodeMem wBase wProg).cells p }

private def wState : Arm64.State :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr wArgs.state)
  let s2 := s1.writeReg64 (argReg 1) (addr wArgs.out)
  let s3 := s2.writeReg64 (argReg 30) 0x5000#64
  let s4 := s3.writeReg64 .sp wSp
  { s4 with pc := wBase, mem := wMem, status := .Running }

private def wEnv : Contract.Env where
  state := wState
  prog := wProg
  base := wBase
  textBytes := bytes0.size
  calleeName := fun p => if p = wCalleeBase then "lantern_compute_epoch_at_slot" else ""
  mkEvent := mkEvent
  stackBytes := 16
  entryOffset := 0

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded wBase (linkedArr wBase wCalleeBase) (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wBase (linkedArr wBase wCalleeBase).toList = wProg := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi24 : i < 24 := by
    have hlen : wProg.code.length = 24 := by rw [wProg, linkedWords, ofWords_code_length]; rfl
    rwa [hlen] at hi
  have haddr : (wProg.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    change (wBase + BitVec.ofNat 64 i).toNat = 0x1000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wBase.toNat = 0x1000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.state (beaconStateMinBytes .minimal) (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 16) 16 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wCalleeBase.toNat 20 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wCalleeBase.toNat = 0x2000 from rfl]; omega
  have hpt := hbaseLoad.2.2 i hi
  have hcell : wMem.cells (wProg.base + BitVec.ofNat 64 i) =
      (mkCodeMem wBase wProg).cells (wProg.base + BitVec.ofNat 64 i) := by
    simp [wMem, hc1, hc2, hc3, hc4]
  change wMem.read8 (wProg.base + BitVec.ofNat 64 i) = wProg.code[i] ∧
    wMem.perm (wProg.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (wProg.base + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

private theorem wCalleeProg_loaded : wCalleeProg.CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded wCalleeBase
    (Lantern.ARM64.lantern_compute_epoch_at_slot.presetWords .minimal) (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wCalleeBase
      (Lantern.ARM64.lantern_compute_epoch_at_slot.presetWords .minimal).toList = wCalleeProg := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi20 : i < 20 := by
    have hlen : wCalleeProg.code.length = 20 := by
      rw [wCalleeProg, ofWords_code_length]; decide
    rwa [hlen] at hi
  have haddr : (wCalleeProg.base + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
    change (wCalleeBase + BitVec.ofNat 64 i).toNat = 0x2000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wCalleeBase.toNat = 0x2000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.state (beaconStateMinBytes .minimal) (wCalleeProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wCalleeProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 16) 16 (wCalleeProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : Within wCalleeBase.toNat 20 (wCalleeProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wCalleeBase.toNat = 0x2000 from rfl]; omega
  have hpt := hbaseLoad.2.2 i hi
  have hcell : wMem.cells (wCalleeProg.base + BitVec.ofNat 64 i) =
      (mkCodeMem wCalleeBase wCalleeProg).cells (wCalleeProg.base + BitVec.ofNat 64 i) := by
    simp [wMem, hc1, hc2, hc3, hc4]
  change wMem.read8 (wCalleeProg.base + BitVec.ofNat 64 i) = wCalleeProg.code[i] ∧
    wMem.perm (wCalleeProg.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (wCalleeProg.base + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wCalleeBase, rfl, ?_, by decide, wCalleeProg_loaded, ?_⟩
  · unfold CallReach callImm; decide
  · intro p hw hst
    unfold Within at hw
    unfold stack at hst
    change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 20 at hw
    change 0x400000 - 16 ≤ p.toNat ∧ p.toNat < 0x400000 at hst
    omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ⟨⟨⟨.minimal, wCalleePreset⟩, ?_⟩, wCalleePreset⟩⟩
  · show entry wMem.read8 wArgs
    unfold entry Fits Apart beaconStateMinBytes wArgs
    decide
  · refine
      { loaded := wProg_loaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := by
          intro i hi
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | _ + 2 => change _ < 2 at hi; omega
        argFit := by
          intro x hx
          simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }
    · intro p hp
      unfold stack at hp
      change wSp.toNat - 16 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      rw [show wSp.toNat = 0x400000 from rfl] at hp
      refine ⟨?_, ?_, ?_⟩
      · intro hc; unfold image Within at hc
        change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 24 at hc
        rw [show wBase.toNat = 0x1000 from rfl] at hc; omega
      · intro hr; change Within wArgs.state (beaconStateMinBytes wArgs.preset) p at hr
        unfold Within wArgs beaconStateMinBytes at hr; dsimp only at hr; omega
      · intro hw; change Within wArgs.out 8 p at hw
        unfold Within wArgs at hw; dsimp only at hw; omega
    · intro p hw hc
      change Within wArgs.out 8 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold image Within at hc
      change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 24 at hc
      rw [show wBase.toNat = 0x1000 from rfl] at hc; omega
    · intro p hp
      unfold stack at hp
      change wSp.toNat - 16 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      rw [show wSp.toNat = 0x400000 from rfl] at hp
      have hc1 : ¬Within wArgs.state (beaconStateMinBytes .minimal) p := by
        unfold Within wArgs beaconStateMinBytes; dsimp only; omega
      have hc2 : ¬Within wArgs.out 8 p := by unfold Within wArgs; dsimp only; omega
      have hc3 : Within (wSp.toNat - 16) 16 p := by
        unfold Within; rw [show wSp.toNat = 0x400000 from rfl]; omega
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hc1, hc2, hc3, ite_false, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
      exact ⟨rfl, rfl⟩
    · intro p hp
      change Within wArgs.state (beaconStateMinBytes wArgs.preset) p at hp
      have hp' : Within wArgs.state (beaconStateMinBytes .minimal) p := hp
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hp', ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        wEnv, wState, hmemRw.1, hmemRw.2]
      rfl
    · intro p hp
      change Within wArgs.out 8 p at hp
      have hc1 : ¬Within wArgs.state (beaconStateMinBytes .minimal) p := by
        unfold Within wArgs at hp ⊢; unfold beaconStateMinBytes; dsimp only at hp ⊢; omega
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hp, hc1, ite_false, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
      exact ⟨rfl, rfl⟩

end Witness

end Lantern.Proofs.ARM64.lantern_get_current_epoch

namespace Lantern.ARM64.lantern_get_current_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetCurrentEpoch.Args :=
  Lantern.Proofs.ARM64.lantern_get_current_epoch.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.GetCurrentEpoch.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_current_epoch.stepBound

theorem equal :
    Lantern.Reference.GetCurrentEpoch.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_current_epoch.equal

theorem publicTrace :
    Lantern.Reference.GetCurrentEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_current_epoch.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.GetCurrentEpoch.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_current_epoch.nonVacuity

end Lantern.ARM64.lantern_get_current_epoch
