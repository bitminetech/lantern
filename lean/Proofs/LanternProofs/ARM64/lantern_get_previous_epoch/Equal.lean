import LanternReference.ComputeEpochAtSlot
import LanternReference.GetCurrentEpoch
import LanternReference.SaturatingSub
import LanternReference.GetPreviousEpoch
import LanternModels.ARM64.lantern_compute_epoch_at_slotImage
import LanternModels.ARM64.lantern_get_current_epochImage
import LanternModels.ARM64.lantern_saturating_subImage
import LanternModels.ARM64.lantern_get_previous_epochImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_compute_epoch_at_slot.Equal
import LanternProofs.ARM64.lantern_get_current_epoch.Equal
import LanternProofs.ARM64.lantern_saturating_sub.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_get_previous_epoch` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`),
composing `Lantern.ARM64.lantern_get_current_epoch.equal` across the `bl` at `+0x10`
and `Lantern.ARM64.lantern_saturating_sub.equal` across the `bl` at `+0x28`.
-/
namespace Lantern.Proofs.ARM64.lantern_get_previous_epoch

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_previous_epoch
open Lantern.Reference
open Lantern.Reference.GetPreviousEpoch
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 31

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def linkedArr (base c1Base c2Base : BitVec 64) : Array (BitVec 32) := #[
  words0[0], words0[1], words0[2], words0[3],
  blWord (callImm (base + 16#64) c1Base),
  words0[5], words0[6], words0[7], words0[8], words0[9],
  blWord (callImm (base + 40#64) c2Base),
  words0[11], words0[12]
]

def linkedWords (base c1Base c2Base : BitVec 64) : List (BitVec 32) :=
  (linkedArr base c1Base c2Base).toList

abbrev c1LinkedArr := Lantern.Proofs.ARM64.lantern_get_current_epoch.linkedArr
abbrev c1CallImm := callImm
abbrev c1CallReach := CallReach
abbrev c2Words := Lantern.Models.ARM64.lantern_saturating_sub.words0
abbrev c3Words (p : Preset) := Lantern.ARM64.lantern_compute_epoch_at_slot.presetWords p

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ c1Base c2Base c3Base : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base) ∧
    CallReach (e.base + 16#64) c1Base ∧
    CallReach (e.base + 40#64) c2Base ∧
    c1CallReach (c1Base + 12#64) c3Base ∧
    e.calleeName c1Base = "lantern_get_current_epoch" ∧
    e.calleeName c2Base = "lantern_saturating_sub" ∧
    e.calleeName c3Base = "lantern_compute_epoch_at_slot" ∧
    (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded e.state.mem ∧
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
private def i2 : Arm64.Instr := .str .X64 (.gpr 1#5) (.Offset .sp 16#64)
private def i3 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 24#12 false
private def i5 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 9#5) 1#16 0
private def i6 : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset .sp 32#64)
private def i7 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) .sp 24#12 false
private def i8 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 32#12 false
private def i9 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset .sp 16#64)
private def i11 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
private def i12 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : decode words0[0] = some i0 := by decide
private theorem dec1 : decode words0[1] = some i1 := by decide
private theorem dec2 : decode words0[2] = some i2 := by decide
private theorem dec3 : decode words0[3] = some i3 := by decide
private theorem dec5 : decode words0[5] = some i5 := by decide
private theorem dec6 : decode words0[6] = some i6 := by decide
private theorem dec7 : decode words0[7] = some i7 := by decide
private theorem dec8 : decode words0[8] = some i8 := by decide
private theorem dec9 : decode words0[9] = some i9 := by decide
private theorem dec11 : decode words0[11] = some i11 := by decide
private theorem dec12 : decode words0[12] = some i12 := by decide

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

/-! ### DWalk Lifting & Memory Helpers -/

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
    (hf : m.isLazyFree p = false) : (m.write8 a v).isLazyFree p = false := by
  by_cases hpa : p = a
  · subst hpa
    simp only [Arm64.Memory.isLazyFree, Arm64.Memory.write8, Arm64.Memory.rawPerm, ite_true]
    cases hc : m.cells p with
    | none => rfl
    | some cell => rcases cell with ⟨op, _⟩; cases op <;> rfl
  · simp only [Arm64.Memory.isLazyFree, Arm64.Memory.write8, hpa, ite_false]
    exact hf

private theorem perm_write64 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).perm p = m.perm p := by
  simp [Arm64.Memory.write64, perm_write8]

private theorem isLazyFree_write64_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (hf : m.isLazyFree p = false) : (m.write64 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write64]
  exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
    (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
      (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
        (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ hf)))))))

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
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allNoLazyFree_of_forall n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem canWrite8_of_canWrite1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 8, m.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite base 8 = true := by
  simp only [Arm64.Memory.canWrite]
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
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  have hpt := h.2.2 i hi
  exact ⟨(hr i hi).trans hpt.1, (hp _).trans hpt.2.1, hl _ hpt.2.2⟩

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

private theorem callReach_add {site target : BitVec 64} (h : CallReach site target) :
    site + (((callImm site target).signExtend 64) <<< 2) = target := by
  rw [h]; bv_omega

private theorem codeLoaded_write64_of_canWrite (prog : Arm64.Program) (m : Arm64.Memory)
    (a v : BitVec 64) (hload : prog.CodeLoaded m) (hcw : m.canWrite a 8 = true) :
    prog.CodeLoaded (m.write64 a v) := by
  refine codeLoaded_of_mem_eq hload ?_ (fun p => perm_write64 m a p v)
    (fun p hp => isLazyFree_write64_false m a p v hp)
  intro i hi
  apply read8_write64_ne_of_forall
  intro k hk heq
  have hload' := hload
  rw [Arm64.Program.CodeLoaded] at hload'
  have hrx := (hload'.2.2 i hi).2.1
  simp only [Arm64.Memory.canWrite] at hcw
  obtain ⟨q, hq1, _, hq3⟩ := allPerm_w_at 8 k hk hcw
  rw [← heq, hrx] at hq1
  cases hq1
  simp [Perm.rx] at hq3

private theorem pack_extractLsb8 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  by_cases h1 : i < 8
  · simp [h1, BitVec.getLsbD_eq_getElem, hi]
  · by_cases h2 : i - 8 < 8
    · simp [h1, h2, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
    · by_cases h3 : i - 8 - 8 < 8
      · simp [h1, h2, h3, show 16 + (i - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
      · by_cases h4 : i - 8 - 8 - 8 < 8
        · simp [h1, h2, h3, h4, show 24 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
        · by_cases h5 : i - 8 - 8 - 8 - 8 < 8
          · simp [h1, h2, h3, h4, h5, show 32 + (i - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
          · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 < 8
            · simp [h1, h2, h3, h4, h5, h6, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
            · by_cases h7 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h1, h2, h3, h4, h5, h6, h7, show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
              · simp [h1, h2, h3, h4, h5, h6, h7, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]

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
  · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)), read8_write8_eq]
  · rw [read8_write8_eq]

private theorem read64_write64 (m : Arm64.Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64; dsimp only
  have hb (j : Nat) (hj : j < 8) := read8_write64_byte m a v j hj
  rw [hb 7 (by omega), hb 6 (by omega), hb 5 (by omega), hb 4 (by omega),
    hb 3 (by omega), hb 2 (by omega), hb 1 (by omega), show a + 0#64 = a from BitVec.add_zero a]
  rw [show (m.write64 a v).read8 a = v.extractLsb' 0 8 from by simpa using hb 0 (by omega)]
  exact pack_extractLsb8 v

/-! ### BitVec & Address Helpers -/

private theorem bv_add_neg48_eq (sp : BitVec 64) : sp + (-48#64) = sp - 48#64 := by bv_omega
private theorem bv_add_u64_neg48_eq (sp : BitVec 64) : sp + 18446744073709551568#64 = sp - 48#64 := by bv_omega
private theorem bv_add_u64_neg16_eq (sp : BitVec 64) : sp + 18446744073709551600#64 = sp - 16#64 := by bv_omega
private theorem bv_sub48_add_8 (sp : BitVec 64) : sp - 48#64 + 8#64 = sp - 40#64 := by bv_omega
private theorem bv_sub48_add_16 (sp : BitVec 64) : sp - 48#64 + 16#64 = sp - 32#64 := by bv_omega
private theorem bv_sub48_add_24 (sp : BitVec 64) : sp - 48#64 + 24#64 = sp - 24#64 := by bv_omega
private theorem bv_sub48_add_32 (sp : BitVec 64) : sp - 48#64 + 32#64 = sp - 16#64 := by bv_omega
private theorem bv_sub48_add_48 (sp : BitVec 64) : sp - 48#64 + 48#64 = sp := by bv_omega
private theorem bv_sub16_add_8 (sp : BitVec 64) : sp - 16#64 + 8#64 = sp - 8#64 := by bv_omega
private theorem bv_sub16_add_16 (sp : BitVec 64) : sp - 16#64 + 16#64 = sp := by bv_omega

private theorem sp_sub48_toNat (sp : BitVec 64) (h64 : 64 ≤ sp.toNat) :
    (sp - 48#64).toNat = sp.toNat - 48 := by bv_omega

private theorem sp_sub24_toNat (sp : BitVec 64) (h64 : 64 ≤ sp.toNat) :
    (sp - 24#64).toNat = sp.toNat - 24 := by bv_omega

private theorem sp_sub16_toNat (sp : BitVec 64) (h64 : 64 ≤ sp.toNat) :
    (sp - 16#64).toNat = sp.toNat - 16 := by bv_omega

private theorem sp_sub_aligned8 (sp : BitVec 64) (k : Nat)
    (h16 : sp.toNat % 16 = 0) (_hk64 : k ≤ sp.toNat) (hk8 : k % 8 = 0) :
    (sp - BitVec.ofNat 64 k).toNat % 8 = 0 := by bv_omega

private theorem sp_sub48_aligned16 (sp : BitVec 64) (h16 : sp.toNat % 16 = 0) (_h64 : 64 ≤ sp.toNat) :
    (sp - 48#64).toNat % 16 = 0 := by bv_omega

private theorem sp_sub_fits8 (sp : BitVec 64) (k : Nat) (h64 : 64 ≤ sp.toNat) (hk : 8 ≤ k ∧ k ≤ 64) :
    Fits (sp - BitVec.ofNat 64 k).toNat 8 := by
  unfold Fits; have := sp.isLt; bv_omega

private theorem bv_sub_off_add_eq (sp : BitVec 64) (k j : Nat) (hk8 : 8 ≤ k) (hk : k ≤ 64) (hj : j < k)
    (h64 : 64 ≤ sp.toNat) :
    ((sp - BitVec.ofNat 64 k) + BitVec.ofNat 64 j).toNat = sp.toNat - k + j := by
  have hlt := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    omega
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

private theorem bv_sub_off_add_lt (sp : BitVec 64) (k j : Nat) (hk : 8 ≤ k ∧ k ≤ 64) (hj : j < k)
    (h64 : 64 ≤ sp.toNat) :
    sp.toNat - 64 ≤ ((sp - BitVec.ofNat 64 k) + BitVec.ofNat 64 j).toNat ∧
    ((sp - BitVec.ofNat 64 k) + BitVec.ofNat 64 j).toNat < sp.toNat := by
  rw [bv_sub_off_add_eq sp k j hk.1 hk.2 hj h64]
  omega

private theorem readLE_eq_of_within (m1 m2 : Lantern.Reference.Memory) (a k : Nat)
    (h : ∀ j < k, m1 (BitVec.ofNat 64 (a + j)) = m2 (BitVec.ofNat 64 (a + j))) :
    readLE m1 a k = readLE m2 a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold readLE byteAt
    have h0 : m1 (BitVec.ofNat 64 a) = m2 (BitVec.ofNat 64 a) := by simpa using h 0 (by omega)
    rw [h0]
    congr 1
    rw [ih (a + 1) (fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show a + 1 + j = a + (j + 1) from by omega])]

private theorem getCurrentEpoch_ref_eq_of_within (p : Preset) (m1 m2 : Lantern.Reference.Memory) (state : Nat)
    (hfit : Fits state (GetCurrentEpoch.beaconStateMinBytes p))
    (h : ∀ q : Lantern.Reference.Address, Within state (GetCurrentEpoch.beaconStateMinBytes p) q → m1 q = m2 q) :
    GetCurrentEpoch.ref p m1 state = GetCurrentEpoch.ref p m2 state := by
  unfold GetCurrentEpoch.ref GetCurrentEpoch.stateAt EthLib.Consensus.getCurrentEpoch
    EthLib.Consensus.computeEpochAtSlot
  have h48 : 56 ≤ GetCurrentEpoch.beaconStateMinBytes p := by cases p <;> decide
  have hu : u64At m1 (state + GetCurrentEpoch.beaconStateSlotOffset) =
      u64At m2 (state + GetCurrentEpoch.beaconStateSlotOffset) := by
    change u64At m1 (state + 48) = u64At m2 (state + 48)
    unfold u64At
    exact readLE_eq_of_within m1 m2 (state + 48) 8 fun j hj => by
      apply h
      unfold Fits at hfit
      unfold Within
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : state + 48 + j < 2 ^ 64)]
      omega
  rw [hu]

/-! ### Callee Trace Extraction (`c2`: `lantern_saturating_sub`, `c1`: `lantern_get_current_epoch`) -/

set_option maxHeartbeats 800000 in
private theorem callee2_trace_info {c2Base : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hload : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s.mem)
    (hpc : s.pc = c2Base)
    (hw : DWalk (Arm64.Program.ofWords c2Base c2Words.toList) mkEvent 0 s f evs) :
    (∀ p, f.mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
    evs.length = 7 ∧
    (∀ ev ∈ evs, ev.target = none) ∧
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
  have hdec6 : Arm64.decode c2Words[6] =
      some (.ret (.gpr 30#5)) := by decide
  have hf0 : prog.fetchMem s.mem c2Base = Arm64.decode c2Words[0] :=
    by simpa using fetch_word_at c2Base c2Words s.mem hload ⟨0, by decide⟩
  rcases hw with ⟨_, hfetch0, hisret0, _⟩ | ⟨_, hfetch0, _, hw1⟩
  · rw [hpc, hf0, hdec0] at hfetch0; cases hfetch0; simp [isReturn] at hisret0
  · rw [hpc, hf0, hdec0] at hfetch0; cases hfetch0
    let ci0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)
    let s1 := prog.evalInst ci0 s
    have hstep1 : s1.status ≠ .Running ∨
        (s1.mem = s.mem ∧ s1.pc = c2Base + 4#64 ∧
         s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) ∧
         s1.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5)) := by
      dsimp only [s1, ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
      by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 0#64)) = true
      · left; simp [h1, State.setStatus]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 0#64)).1 MemWidth.X64.bytes) = true
        · left; simp [h2, State.setStatus]
        · right
          simp only [h2, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, ?_, ?_, ?_⟩
          · simp [evalAddrMode, State.advancePC, State.writeReg64, State.writeReg, hpc]
          · exact (readReg64_advancePC _ _).trans (writeReg64_readReg64_diff s 3#5 1#5 _ (by decide))
          · exact (readReg64_advancePC _ _).trans (writeReg64_readReg64_diff s 3#5 2#5 _ (by decide))
    rcases hstep1 with hnr1 | ⟨hs1_mem, hs1_pc, hs1_x1, hs1_x2⟩
    · rcases hw1 with ⟨hrun1, _, _, _⟩ | ⟨hrun1, _, _, _⟩ <;> exact absurd hrun1 hnr1
    · have hf1 : prog.fetchMem s1.mem (c2Base + 4#64) = Arm64.decode c2Words[1] := by
        rw [hs1_mem]; simpa using fetch_word_at c2Base c2Words s.mem hload ⟨1, by decide⟩
      rcases hw1 with ⟨_, hfetch1, hisret1, _⟩ | ⟨_, hfetch1, _, hw2⟩
      · rw [hs1_pc, hf1, hdec1] at hfetch1; cases hfetch1; simp [isReturn] at hisret1
      · rw [hs1_pc, hf1, hdec1] at hfetch1; cases hfetch1
        let ci1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0#64)
        let s2 := prog.evalInst ci1 s1
        have hstep2 : s2.status ≠ .Running ∨
            (s2.mem = s.mem ∧ s2.pc = c2Base + 8#64 ∧
             s2.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5)) := by
          dsimp only [s2, ci1, Arm64.Program.evalInst, execInstWithSvc, execLdr]
          by_cases h1 : (!checkAddrSPAligned s1 (.Offset (.gpr 1#5) 0#64)) = true
          · left; simp [h1, State.setStatus]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : (!s1.mem.canRead (evalAddrMode s1 (.Offset (.gpr 1#5) 0#64)).1 MemWidth.X64.bytes) = true
            · left; simp [h2, State.setStatus]
            · right
              simp only [h2, Bool.false_eq_true, ↓reduceIte]
              refine ⟨hs1_mem, ?_, ?_⟩
              · simp [evalAddrMode, State.advancePC, State.writeReg64, State.writeReg, hs1_pc]; bv_omega
              · exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s1 4#5 2#5 _ (by decide)).trans hs1_x2)
        rcases hstep2 with hnr2 | ⟨hs2_mem, hs2_pc, hs2_x2⟩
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
            have hs3_x2 : s3.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by
              dsimp only [s3, ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubShift]
              generalize (evalAddSub .W64 .SUBS (s2.readReg .W64 (.gpr 3#5))
                (shiftVal .W64 (s2.readReg .W64 (.gpr 4#5)) .LSL 0)).2 = ops
              cases ops <;> ·
                simp only [State.advancePC, State.setPState, State.writeReg]
                change ((s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 2#5)) = s.readReg64 (.gpr 2#5)
                exact (writeReg64_readReg64_diff s2 5#5 2#5 _ (by decide)).trans hs2_x2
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
              have hs4_x2 : s4.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by
                dsimp only [s4, ci3, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
                rw [readReg64_advancePC]
                exact (writeReg64_readReg64_diff s3 5#5 2#5 _ (by decide)).trans hs3_x2
              have hf4 : prog.fetchMem s4.mem (c2Base + 16#64) = Arm64.decode c2Words[4] := by
                rw [hs4_mem]; simpa using fetch_word_at c2Base c2Words s.mem hload ⟨4, by decide⟩
              rcases hw4 with ⟨_, hfetch4, hisret4, _⟩ | ⟨_, hfetch4, _, hw5⟩
              · rw [hs4_pc, hf4, hdec4] at hfetch4; cases hfetch4; simp [isReturn] at hisret4
              · rw [hs4_pc, hf4, hdec4] at hfetch4; cases hfetch4
                let ci4 : Arm64.Instr := .str .X64 (.gpr 5#5) (.Offset (.gpr 2#5) 0#64)
                let s5 := prog.evalInst ci4 s4
                have hstep5 : s5.status ≠ .Running ∨
                    (s5.pc = c2Base + 20#64 ∧ prog.CodeLoaded s5.mem ∧
                     (∀ p, s5.mem.perm p = s.mem.perm p) ∧
                     (∀ p, s.mem.isLazyFree p = false → s5.mem.isLazyFree p = false)) := by
                  dsimp only [s5, ci4, Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
                  by_cases h1 : (!checkAddrSPAligned s4 (.Offset (.gpr 2#5) 0#64)) = true
                  · left; simp [h1, State.setStatus]
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    by_cases h2 : (!s4.mem.canWrite (evalAddrMode s4 (.Offset (.gpr 2#5) 0#64)).1 8) = true
                    · left; simp [h2, State.setStatus]
                    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                      have hcw4 : s4.mem.canWrite (evalAddrMode s4 (.Offset (.gpr 2#5) 0#64)).1 8 = true := by
                        by_cases ht : s4.mem.canWrite (evalAddrMode s4 (.Offset (.gpr 2#5) 0#64)).1 8 = true
                        · exact ht
                        · exfalso; apply h2; simp [ht]
                      right
                      refine ⟨by simp [evalAddrMode, State.advancePC, State.setMem, hs4_pc]; bv_omega, ?_, ?_, ?_⟩
                      · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs4_mem]
                        exact codeLoaded_write64_of_canWrite prog s.mem _ _ hload (hs4_mem ▸ hcw4)
                      · intro p
                        simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs4_mem]
                        exact perm_write64 _ _ _ _
                      · intro p hp
                        simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs4_mem]
                        exact isLazyFree_write64_false _ _ _ _ hp
                rcases hstep5 with hnr5 | ⟨hs5_pc, hs5_load, hs5_perm, hs5_lazy⟩
                · rcases hw5 with ⟨hrun5, _, _, _⟩ | ⟨hrun5, _, _, _⟩ <;> exact absurd hrun5 hnr5
                · have hf5 : prog.fetchMem s5.mem (c2Base + 20#64) = Arm64.decode c2Words[5] :=
                    by simpa using fetch_word_at c2Base c2Words s5.mem hs5_load ⟨5, by decide⟩
                  rcases hw5 with ⟨_, hfetch5, hisret5, _⟩ | ⟨_, hfetch5, _, hw6⟩
                  · rw [hs5_pc, hf5, hdec5] at hfetch5; cases hfetch5; simp [isReturn] at hisret5
                  · rw [hs5_pc, hf5, hdec5] at hfetch5; cases hfetch5
                    let ci5 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
                    let s6 := prog.evalInst ci5 s5
                    have hs6_mem : s6.mem = s5.mem := by
                      dsimp only [s6, ci5, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
                      rfl
                    have hs6_pc : s6.pc = c2Base + 24#64 := by
                      dsimp only [s6, ci5, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
                      simp [State.advancePC, State.writeReg, State.writeReg64, hs5_pc]; bv_omega
                    have hf6 : prog.fetchMem s6.mem (c2Base + 24#64) = Arm64.decode c2Words[6] := by
                      rw [hs6_mem]; simpa using fetch_word_at c2Base c2Words s5.mem hs5_load ⟨6, by decide⟩
                    rcases hw6 with ⟨_, hfetch6, _, _⟩ | ⟨_, hfetch6, hinner6, _⟩
                    · rw [hs6_pc, hf6, hdec6] at hfetch6; cases hfetch6
                      refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
                      · intro p; change (prog.evalInst (.ret (.gpr 30#5)) s6).mem.perm p = s.mem.perm p
                        rw [show (prog.evalInst (.ret (.gpr 30#5)) s6).mem = s6.mem from rfl, hs6_mem]
                        exact hs5_perm p
                      · intro p hp; change (prog.evalInst (.ret (.gpr 30#5)) s6).mem.isLazyFree p = false
                        rw [show (prog.evalInst (.ret (.gpr 30#5)) s6).mem = s6.mem from rfl, hs6_mem]
                        exact hs5_lazy p hp
                      · intro ev hev
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
                        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                      · simp only [mkEvent, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
                          BitVec.add_zero, List.flatMap_cons, List.flatMap_nil,
                          List.cons_append, List.nil_append, List.append_nil,
                          List.filter_cons, List.filter_nil, beq_self_eq_true,
                          show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                        rw [show (prog.evalInst (.ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)) s).readReg64 (.gpr 1#5) =
                          s.readReg64 (.gpr 1#5) from hs1_x1]
                        rfl
                      · simp only [mkEvent, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
                          BitVec.add_zero, List.flatMap_cons, List.flatMap_nil,
                          List.cons_append, List.nil_append, List.append_nil,
                          List.filter_cons, List.filter_nil, beq_self_eq_true,
                          show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                        rw [show (prog.evalInst (.condSelect .W64 .CSEL (.gpr 5#5) (.gpr 5#5) .xzr .HI)
                          (prog.evalInst (.addSubShift .W64 .SUBS (.gpr 5#5) (.gpr 3#5) (.gpr 4#5) .LSL 0)
                            (prog.evalInst (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0#64))
                              (prog.evalInst (.ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)) s)))).readReg64 (.gpr 2#5) =
                          s.readReg64 (.gpr 2#5) from hs4_x2]
                        rfl
                    · rw [hs6_pc, hf6, hdec6] at hfetch6; cases hfetch6
                      exact absurd ⟨by decide, rfl⟩ hinner6

set_option maxHeartbeats 800000 in
private theorem callee1_trace_info (p : Preset) {c1Base c3Base : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hc1Load : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s.mem)
    (hc3Load : (Arm64.Program.ofWords c3Base (c3Words p).toList).CodeLoaded s.mem)
    (hReach3 : c1CallReach (c1Base + 12#64) c3Base)
    (hpc : s.pc = c1Base)
    (hw : DWalk (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList)
      Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent 0 s f evs) :
    (∀ q, f.mem.perm q = s.mem.perm q) ∧
    (∀ q, s.mem.isLazyFree q = false → f.mem.isLazyFree q = false) ∧
    evs.length = 11 ∧
    evs.map Event.target =
      [none, none, none, some c3Base, none, none, none, none, none, none, none] ∧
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
  have hf0 : prog1.fetchMem s.mem c1Base = Arm64.decode (c1Arr[0]'(by rw [hc1Arr_sz]; omega)) :=
    by simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s.mem hc1Load ⟨0, by rw [hc1Arr_sz]; omega⟩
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
         (∀ q, s.mem.isLazyFree q = false → s1.mem.isLazyFree q = false)) := by
      dsimp only [s1, ci0, Arm64.Program.evalInst, execInstWithSvc, execStp, MemWidth.bytes]
      by_cases h1 : (!checkAddrSPAligned s (.PreIndex .sp (-16#64))) = true
      · left; simp only [h1, ↓reduceIte, State.setStatus]; intro h; cases h
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have hea : evalAddrMode s (.PreIndex .sp (-16#64)) = (s.sp - 16#64, some (.sp, s.sp - 16#64)) := by
          simp only [evalAddrMode, State.readReg64]
          have : s.sp + (-16#64 : BitVec 64) = s.sp - 16#64 := by bv_omega
          rw [this]
        rw [hea]
        dsimp only
        by_cases h2a : s.mem.canWrite (s.sp - 16#64) 8 = false
        · left; simp only [h2a, Bool.false_and, Bool.not_false, ↓reduceIte, State.setStatus]; intro h; cases h
        · by_cases h2b : s.mem.canWrite (s.sp - 16#64 + 8#64) 8 = false
          · left; simp only [h2b, Bool.and_false, Bool.not_false, ↓reduceIte, State.setStatus]; intro h; cases h
          · have hcwA : s.mem.canWrite (s.sp - 16#64) 8 = true := by
              cases h : s.mem.canWrite (s.sp - 16#64) 8 <;> simp_all
            have hcwB : s.mem.canWrite (s.sp - 16#64 + 8#64) 8 = true := by
              cases h : s.mem.canWrite (s.sp - 16#64 + 8#64) 8 <;> simp_all
            simp only [hcwA, hcwB, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hcwB' : (s.mem.write64 (s.sp - 16#64) (s.readReg64 (argReg 29))).canWrite (s.sp - 16#64 + 8#64) 8 = true := by
              rw [canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]; exact hcwB
            right
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [State.advancePC, State.writeReg64, State.setMem, hpc]
            · simp [State.advancePC, State.writeReg64, State.setMem]
            · simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64, RegFile.read]
            · simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64, RegFile.read]
            · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
              exact codeLoaded_write64_of_canWrite prog1 _ _ _
                (codeLoaded_write64_of_canWrite prog1 s.mem _ _ hc1Load hcwA) hcwB'
            · simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
              exact codeLoaded_write64_of_canWrite prog3 _ _ _
                (codeLoaded_write64_of_canWrite prog3 s.mem _ _ hc3Load hcwA) hcwB'
            · intro q
              simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized, perm_write64]
            · intro q hq
              simp only [State.advancePC, State.writeReg64, State.setMem, Arm64.Memory.writeSized]
              exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)
    rcases hstep1 with hnr1 | ⟨hs1_pc, hs1_sp, hs1_x0, hs1_x1, hs1_l1, hs1_l3, hs1_perm, hs1_lazy⟩
    · rcases hw1 with ⟨hrun1, _, _, _⟩ | ⟨hrun1, _, _, _⟩ <;> exact absurd hrun1 hnr1
    · have hf1 : prog1.fetchMem s1.mem (c1Base + 4#64) = Arm64.decode (c1Arr[1]'(by rw [hc1Arr_sz]; omega)) :=
        by simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s1.mem hs1_l1 ⟨1, by rw [hc1Arr_sz]; omega⟩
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
              rw [hs4_eq]; simp only [State.setPC, hs3_pc]
              exact callReach_add hReach3
            have hs4_sp : s4.sp = s.sp - 16#64 := by rw [hs4_eq]; exact hs3_sp
            have hs4_x0 : s4.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) + 48#64 := by
              rw [hs4_eq]; exact (writeReg64_readReg64_diff s3 30#5 0#5 _ (by decide)).trans hs3_x0
            have hs4_x1 : s4.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
              rw [hs4_eq]; exact (writeReg64_readReg64_diff s3 30#5 1#5 _ (by decide)).trans hs3_x1
            have hs4_lr : s4.readReg64 (.gpr 30#5) = c1Base + 16#64 := by
              rw [hs4_eq, readReg64_setPC, writeReg64_readReg64_same _ 30#5 (by decide), hs3_pc]
              bv_omega
            -- Now at depth 1 inside c3 (`lantern_compute_epoch_at_slot`)
            have hda_c1_0 : depthAfter ci0 0 = 0 := rfl
            have hda_c1_1 : depthAfter ci1 0 = 0 := rfl
            have hda_c1_2 : depthAfter ci2 0 = 0 := rfl
            have hda3 : depthAfter ci3 0 = 1 := rfl
            rw [hda_c1_0, hda_c1_1, hda_c1_2, hda3] at hw4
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
                    refine ⟨hs4_mem, ?_, ?_, ?_, ?_⟩
                    · simp [evalAddrMode, State.advancePC, State.writeReg64, State.writeReg, hs4_pc]
                    · exact hs4_sp
                    · exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s4 2#5 1#5 _ (by decide)).trans hs4_x1)
                    · exact (readReg64_advancePC _ _).trans ((writeReg64_readReg64_diff s4 2#5 30#5 _ (by decide)).trans hs4_lr)
              rcases hstep5 with hnr5 | ⟨hs5_mem, hs5_pc, hs5_sp, hs5_x1, hs5_lr⟩
              · cases hw5 with | step hrun5 _ _ _ => exact absurd hrun5 hnr5
              · have hf_c3_1 : prog1.fetchMem s5.mem (c3Base + 4#64) = Arm64.decode (c3Words p)[1]! := by
                  rw [hs5_mem, fetchMem_ofWords_eq c1Base c3Base _ (c3Words p).toList]
                  have h := fetch_word_at c3Base (c3Words p) s1.mem hs1_l3 ⟨1, by rw [hc3_sz]; omega⟩; simpa [getElem!_pos (c3Words p) 1 (by rw [hc3_sz]; omega)] using h
                have hdec_c3_1 : Arm64.decode (c3Words p)[1]! = some (Lantern.ARM64.lantern_compute_epoch_at_slot.inst1 p) := Lantern.ARM64.lantern_compute_epoch_at_slot.decode_presetWord p 1 (by decide)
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
                    cases p <;> ·
                      rw [readReg64_advancePC]
                      exact (writeReg64_readReg64_diff s5 2#5 1#5 _ (by decide)).trans hs5_x1
                  have hs6_lr : s6.readReg64 (.gpr 30#5) = c1Base + 16#64 := by
                    dsimp only [s6, c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                      Arm64.Program.evalInst, execInstWithSvc, execBitfield]
                    cases p <;> ·
                      rw [readReg64_advancePC]
                      exact (writeReg64_readReg64_diff s5 2#5 30#5 _ (by decide)).trans hs5_lr
                  have hs6_da : dataAccesses c3i1 s5 = [] := by
                    cases p <;> rfl
                  have hs6_tgt : (Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent c3i1 s5).target = none := by
                    cases p <;> rfl
                  have hf_c3_2 : prog1.fetchMem s6.mem (c3Base + 8#64) = Arm64.decode (c3Words p)[2]! := by
                    rw [hs6_mem, fetchMem_ofWords_eq c1Base c3Base _ (c3Words p).toList]
                    have h := fetch_word_at c3Base (c3Words p) s1.mem hs1_l3 ⟨2, by rw [hc3_sz]; omega⟩; simpa [getElem!_pos (c3Words p) 2 (by rw [hc3_sz]; omega)] using h
                  have hdec_c3_2 : Arm64.decode (c3Words p)[2]! = some Lantern.ARM64.lantern_compute_epoch_at_slot.inst2 := Lantern.ARM64.lantern_compute_epoch_at_slot.decode_presetWord p 2 (by decide)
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
                         (∀ q, s.mem.isLazyFree q = false → s7.mem.isLazyFree q = false)) := by
                      dsimp only [s7, c3i2, Lantern.ARM64.lantern_compute_epoch_at_slot.inst2,
                        Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
                      by_cases h1 : (!checkAddrSPAligned s6 (.Offset (.gpr 1#5) 0#64)) = true
                      · left; simp [h1, State.setStatus]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        by_cases h2 : (!s6.mem.canWrite (evalAddrMode s6 (.Offset (.gpr 1#5) 0#64)).1 8) = true
                        · left; simp [h2, State.setStatus]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                          have hcw6 : s6.mem.canWrite (evalAddrMode s6 (.Offset (.gpr 1#5) 0#64)).1 8 = true := by
                            by_cases ht : s6.mem.canWrite (evalAddrMode s6 (.Offset (.gpr 1#5) 0#64)).1 8 = true
                            · exact ht
                            · exfalso; apply h2; simp [ht]
                          right
                          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · simp [evalAddrMode, State.advancePC, State.setMem, hs6_pc]; bv_omega
                          · exact hs6_sp
                          · exact hs6_lr
                          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact codeLoaded_write64_of_canWrite prog1 _ _ _ hs1_l1 (hs6_mem ▸ hcw6)
                          · simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact codeLoaded_write64_of_canWrite prog3 _ _ _ hs1_l3 (hs6_mem ▸ hcw6)
                          · intro q
                            simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact (perm_write64 _ _ _ _).trans (hs1_perm q)
                          · intro q hq
                            simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs6_mem]
                            exact isLazyFree_write64_false _ _ _ _ (hs1_lazy q hq)
                    rcases hstep7 with hnr7 | ⟨hs7_pc, hs7_sp, hs7_lr, hs7_l1, hs7_l3, hs7_perm, hs7_lazy⟩
                    · cases hw7 with | step hrun7 _ _ _ => exact absurd hrun7 hnr7
                    · have hf_c3_3 : prog1.fetchMem s7.mem (c3Base + 12#64) = Arm64.decode (c3Words p)[3]! := by
                        rw [fetchMem_ofWords_eq c1Base c3Base _ (c3Words p).toList]
                        have h := fetch_word_at c3Base (c3Words p) s7.mem hs7_l3 ⟨3, by rw [hc3_sz]; omega⟩; simpa [getElem!_pos (c3Words p) 3 (by rw [hc3_sz]; omega)] using h
                      have hdec_c3_3 : Arm64.decode (c3Words p)[3]! = some Lantern.ARM64.lantern_compute_epoch_at_slot.inst3 := Lantern.ARM64.lantern_compute_epoch_at_slot.decode_presetWord p 3 (by decide)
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
                          have h := fetch_word_at c3Base (c3Words p) s7.mem hs7_l3 ⟨4, by rw [hc3_sz]; omega⟩; simpa [getElem!_pos (c3Words p) 4 (by rw [hc3_sz]; omega)] using h
                        have hdec_c3_4 : Arm64.decode (c3Words p)[4]! = some Lantern.ARM64.lantern_compute_epoch_at_slot.inst4 := by
                          cases p <;> decide
                        cases hw8 with
                        | step _ hfetch8 _ hw9 =>
                          rw [hs8_pc, hf_c3_4, hdec_c3_4] at hfetch8; cases hfetch8
                          let c3i4 := Lantern.ARM64.lantern_compute_epoch_at_slot.inst4
                          let s9 := prog1.evalInst c3i4 s8
                          have hs9_mem : s9.mem = s7.mem := hs8_mem
                          have hs9_pc : s9.pc = c1Base + 16#64 := by
                            dsimp only [s9, c3i4, Lantern.ARM64.lantern_compute_epoch_at_slot.inst4,
                              Arm64.Program.evalInst, execInstWithSvc]
                            exact hs8_lr
                          have hs9_sp : s9.sp = s.sp - 16#64 := hs8_sp
                          -- Now back at depth 0 inside c1
                          have hda_ret : depthAfter c3i4 1 = 0 := rfl
                          have hda0 : depthAfter Lantern.ARM64.lantern_compute_epoch_at_slot.inst0 1 = 1 := rfl
                          have hda1 : depthAfter (Lantern.ARM64.lantern_compute_epoch_at_slot.inst1 p) 1 = 1 := by cases p <;> rfl
                          have hda2 : depthAfter Lantern.ARM64.lantern_compute_epoch_at_slot.inst2 1 = 1 := rfl
                          have hda3 : depthAfter Lantern.ARM64.lantern_compute_epoch_at_slot.inst3 1 = 1 := rfl
                          rw [hda0, hda1, hda2, hda3, hda_ret] at hw9
                          have hf4 : prog1.fetchMem s9.mem (c1Base + 16#64) = Arm64.decode (c1Arr[4]'(by rw [hc1Arr_sz]; omega)) := by
                            rw [hs9_mem]; simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s7.mem hs7_l1 ⟨4, by rw [hc1Arr_sz]; omega⟩
                          rcases hw9 with ⟨_, hfetch9, hisret9, _⟩ | ⟨_, hfetch9, _, hw10⟩
                          · rw [hs9_pc, hf4, hdec4] at hfetch9; cases hfetch9; simp [isReturn, ci4] at hisret9
                          · rw [hs9_pc, hf4, hdec4] at hfetch9; cases hfetch9
                            let s10 := prog1.evalInst ci4 s9
                            have hstep10 : s10.status ≠ .Running ∨
                                (s10.mem = s7.mem ∧ s10.pc = c1Base + 20#64) := by
                              dsimp only [s10, ci4, Arm64.Program.evalInst, execInstWithSvc, execLdp, MemWidth.bytes]
                              by_cases h1 : (!checkAddrSPAligned s9 (.PostIndex .sp 16#64)) = true
                              · left; simp only [h1, ↓reduceIte, State.setStatus]; intro h; cases h
                              · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                                have hea : evalAddrMode s9 (.PostIndex .sp 16#64) = (s.sp - 16#64, some (.sp, s.sp)) := by
                                  simp [evalAddrMode, State.readReg64, hs9_sp]; bv_omega
                                rw [hea]
                                dsimp only
                                by_cases h2a : s9.mem.canRead (s.sp - 16#64) 8 = false
                                · left; simp only [h2a, Bool.false_and, Bool.not_false, ↓reduceIte, State.setStatus]; intro h; cases h
                                · by_cases h2b : s9.mem.canRead (s.sp - 16#64 + 8#64) 8 = false
                                  · left; simp only [h2b, Bool.and_false, Bool.not_false, ↓reduceIte, State.setStatus]; intro h; cases h
                                  · have hcrA : s9.mem.canRead (s.sp - 16#64) 8 = true := by
                                      cases ht : s9.mem.canRead (s.sp - 16#64) 8
                                      · exact absurd ht h2a
                                      · rfl
                                    have hcrB : s9.mem.canRead (s.sp - 16#64 + 8#64) 8 = true := by
                                      cases ht : s9.mem.canRead (s.sp - 16#64 + 8#64) 8
                                      · exact absurd ht h2b
                                      · rfl
                                    right
                                    simp only [hcrA, hcrB, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                    refine ⟨hs9_mem, ?_⟩
                                    simp only [State.advancePC, State.writeReg, State.writeReg64]
                                    rw [hs9_pc]; exact (BitVec.add_assoc _ _ _).symm ▸ by simp only [show (16#64 + 4#64 : BitVec 64) = 20#64 from rfl]
                            rcases hstep10 with hnr10 | ⟨hs10_mem, hs10_pc⟩
                            · rcases hw10 with ⟨hrun10, _, _, _⟩ | ⟨hrun10, _, _, _⟩ <;> exact absurd hrun10 hnr10
                            · have hf5 : prog1.fetchMem s10.mem (c1Base + 20#64) = Arm64.decode (c1Arr[5]'(by rw [hc1Arr_sz]; omega)) := by
                                rw [hs10_mem]; simpa [prog1, c1Arr] using fetch_word_at c1Base c1Arr s7.mem hs7_l1 ⟨5, by rw [hc1Arr_sz]; omega⟩
                              rcases hw10 with ⟨_, hfetch10, _, _⟩ | ⟨_, hfetch10, hinner10, _⟩
                              · rw [hs10_pc, hf5, hdec5] at hfetch10; cases hfetch10
                                refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
                                · intro q
                                  change (prog1.evalInst ci5 s10).mem.perm q = s.mem.perm q
                                  rw [show (prog1.evalInst ci5 s10).mem = s10.mem from rfl, hs10_mem]
                                  exact hs7_perm q
                                · intro q hq
                                  change (prog1.evalInst ci5 s10).mem.isLazyFree q = false
                                  rw [show (prog1.evalInst ci5 s10).mem = s10.mem from rfl, hs10_mem]
                                  exact hs7_lazy q hq
                                · let mkEv := Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent
                                  change List.map Event.target
                                    [mkEv ci0 s, mkEv ci1 s1, mkEv ci2 s2, mkEv ci3 s3,
                                     mkEv c3i0 s4, mkEv c3i1 s5, mkEv c3i2 s6, mkEv c3i3 s7, mkEv c3i4 s8,
                                     mkEv ci4 s9, mkEv ci5 s10] =
                                    [none, none, none, some c3Base, none, none, none, none, none, none, none]
                                  have h_tgt3 : (mkEv ci3 s3).target = some c3Base := by
                                    simp [mkEv, Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent, ci3, hs3_pc, callReach_add hReach3]
                                  have h_tgt_rest : (mkEv ci0 s).target = none ∧ (mkEv ci1 s1).target = none ∧
                                      (mkEv ci2 s2).target = none ∧ (mkEv c3i0 s4).target = none ∧
                                      (mkEv c3i1 s5).target = none ∧ (mkEv c3i2 s6).target = none ∧
                                      (mkEv c3i3 s7).target = none ∧ (mkEv c3i4 s8).target = none ∧
                                      (mkEv ci4 s9).target = none ∧ (mkEv ci5 s10).target = none := by
                                    refine ⟨rfl, rfl, rfl, rfl, hs6_tgt, rfl, rfl, rfl, rfl, rfl⟩
                                  simp [h_tgt3, h_tgt_rest]
                                · let mkEv := Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent
                                  change List.filter (fun da => da.write == false) (List.flatMap Event.accesses
                                    [mkEv ci0 s, mkEv ci1 s1, mkEv ci2 s2, mkEv ci3 s3,
                                     mkEv c3i0 s4, mkEv c3i1 s5, mkEv c3i2 s6, mkEv c3i3 s7, mkEv c3i4 s8,
                                     mkEv ci4 s9, mkEv ci5 s10]) =
                                    [{ write := false, address := s.readReg64 (argReg 0) + 48#64, bytes := 8 },
                                     { write := false, address := s.sp - 16#64, bytes := 8 },
                                     { write := false, address := s.sp - 8#64, bytes := 8 }]
                                  have hs9_sp' : s9.readReg64 .sp = s.sp - 16#64 := hs9_sp
                                  cases p <;> simp [mkEv, Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent, dataAccesses, ci0, ci1, ci2, ci3,
                                    c3i0, Lantern.ARM64.lantern_compute_epoch_at_slot.inst0,
                                    c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                                    c3i2, Lantern.ARM64.lantern_compute_epoch_at_slot.inst2,
                                    c3i3, Lantern.ARM64.lantern_compute_epoch_at_slot.inst3,
                                    c3i4, Lantern.ARM64.lantern_compute_epoch_at_slot.inst4,
                                    ci4, ci5, evalAddrMode, Arm64.MemWidth.bytes,
                                    hs4_x0, hs9_sp', bv_sub16_add_8, argReg]
                                · let mkEv := Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent
                                  change List.filter (fun da => da.write == true) (List.flatMap Event.accesses
                                    [mkEv ci0 s, mkEv ci1 s1, mkEv ci2 s2, mkEv ci3 s3,
                                     mkEv c3i0 s4, mkEv c3i1 s5, mkEv c3i2 s6, mkEv c3i3 s7, mkEv c3i4 s8,
                                     mkEv ci4 s9, mkEv ci5 s10]) =
                                    [{ write := true, address := s.sp - 16#64, bytes := 8 },
                                     { write := true, address := s.sp - 8#64, bytes := 8 },
                                     { write := true, address := s.readReg64 (argReg 1), bytes := 8 }]
                                  have hs_sp' : s.readReg64 .sp = s.sp := rfl
                                  cases p <;> simp [mkEv, Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent, dataAccesses, ci0, ci1, ci2, ci3,
                                    c3i0, Lantern.ARM64.lantern_compute_epoch_at_slot.inst0,
                                    c3i1, Lantern.ARM64.lantern_compute_epoch_at_slot.inst1,
                                    c3i2, Lantern.ARM64.lantern_compute_epoch_at_slot.inst2,
                                    c3i3, Lantern.ARM64.lantern_compute_epoch_at_slot.inst3,
                                    c3i4, Lantern.ARM64.lantern_compute_epoch_at_slot.inst4,
                                    ci4, ci5, evalAddrMode, Arm64.MemWidth.bytes,
                                    hs_sp', bv_add_u64_neg16_eq, bv_sub16_add_8, hs6_x1, argReg]
                              · rw [hs10_pc, hf5, hdec5] at hfetch10; cases hfetch10
                                exact absurd ⟨by decide, rfl⟩ hinner10

/-! ### Main Evaluation Theorem (`eval_fn`) -/

private theorem stackUse_foldl_le (e : Contract.Env) (evs : List Event) (bound : Nat)
    (h : ∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ bound) :
    Contract.stackUse e evs ≤ bound :=
  stackUse_le_of_all e evs bound h

private theorem mem_stackUse_le_of_foldl {e : Contract.Env} {evs : List Event} {bound : Nat}
    (h : Contract.stackUse e evs ≤ bound) :
    ∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ bound := by
  have aux : ∀ (l : List Event) (acc : Nat),
      (l.map fun ev => (e.state.sp - ev.low).toNat).foldl max acc ≤ bound →
      ∀ ev ∈ l, (e.state.sp - ev.low).toNat ≤ bound := by
    intro l acc hfold ev hev
    induction l generalizing acc with
    | nil => cases hev
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons] at hfold
      have hmax_le : ∀ (ys : List Nat) (a : Nat), a ≤ ys.foldl max a := by
        intro ys; induction ys with
        | nil => intro a; exact Nat.le_refl _
        | cons y ys ihy =>
          intro a; simp only [List.foldl_cons]
          exact Nat.le_trans (Nat.le_max_left a y) (ihy (max a y))
      rcases List.mem_cons.mp hev with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right acc _) (Nat.le_trans (hmax_le _ _) hfold)
      · exact ih _ hfold hmem
  exact aux evs 0 h

set_option maxHeartbeats 400000 in
private theorem caller_prefix (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (adm : machine.admissible e m a) :
    ∃ (c1Base c2Base c3Base : BitVec 64)
      (s1 s2 s3 s4 s5 : Arm64.State),
      e.textBytes = bytes0.size ∧
      e.entryOffset = 0 ∧
      e.mkEvent = mkEvent ∧
      e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base) ∧
      CallReach (e.base + 16#64) c1Base ∧
      CallReach (e.base + 40#64) c2Base ∧
      c1CallReach (c1Base + 12#64) c3Base ∧
      e.calleeName c1Base = "lantern_get_current_epoch" ∧
      e.calleeName c2Base = "lantern_saturating_sub" ∧
      e.calleeName c3Base = "lantern_compute_epoch_at_slot" ∧
      (∀ addr, Within c1Base.toNat 24 addr → ¬Contract.stack e addr) ∧
      (∀ addr, Within c2Base.toNat 28 addr → ¬Contract.stack e addr) ∧
      (∀ addr, Within c3Base.toNat 20 addr → ¬Contract.stack e addr) ∧
      e.state.status = .Running ∧
      s1 = e.prog.evalInst i0 e.state ∧
      s2 = e.prog.evalInst i1 s1 ∧
      s3 = e.prog.evalInst i2 s2 ∧
      s4 = e.prog.evalInst i3 s3 ∧
      s5 = e.prog.evalInst (Arm64.Instr.bl (((callImm (e.base + 16#64) c1Base).signExtend 64) <<< 2)) s4 ∧
      e.prog.fetchMem e.state.mem e.state.pc = some i0 ∧
      e.prog.fetchMem s1.mem s1.pc = some i1 ∧
      e.prog.fetchMem s2.mem s2.pc = some i2 ∧
      e.prog.fetchMem s3.mem s3.pc = some i3 ∧
      e.prog.fetchMem s4.mem s4.pc = some (Arm64.Instr.bl (((callImm (e.base + 16#64) c1Base).signExtend 64) <<< 2)) ∧
      s1.status = .Running ∧ s2.status = .Running ∧ s3.status = .Running ∧ s4.status = .Running ∧ s5.status = .Running ∧
      s1.sp = e.state.sp - 48#64 ∧ s2.sp = e.state.sp - 48#64 ∧ s3.sp = e.state.sp - 48#64 ∧
      s4.sp = e.state.sp - 48#64 ∧ s5.sp = e.state.sp - 48#64 ∧
      s4.pc = e.base + 16#64 ∧ s5.pc = c1Base ∧
      s5.readReg64 (argReg 0) = BitVec.ofNat 64 a.state ∧
      s5.readReg64 (argReg 1) = e.state.sp - 24#64 ∧
      s5.readReg64 (argReg 30) = e.base + 20#64 ∧
      (∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s1.mem = (e.state.mem.write64 (e.state.sp - 48#64) (e.state.readReg64 (argReg 29))).write64
        (e.state.sp - 40#64) (e.state.readReg64 (argReg 30)) ∧
      s3.mem = s1.mem.write64 (e.state.sp - 32#64) (BitVec.ofNat 64 a.out) ∧
      s5.mem = s3.mem ∧
      (∀ q, s5.mem.perm q = e.state.mem.perm q) ∧
      (∀ q, e.state.mem.isLazyFree q = false → s5.mem.isLazyFree q = false) ∧
      (∀ q, ¬Contract.stack e q → s5.mem.read8 q = m q) ∧
      (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s5.mem ∧
      (Arm64.Program.ofWords c3Base (c3Words a.preset).toList).CodeLoaded s5.mem := by
  rcases adm with ⟨⟨_, hadm⟩, hPreset⟩
  rcases hPreset with ⟨hText, hEo, hMkEv, c1Base, c2Base, c3Base, hProg,
    hReach1, hReach2, hReach3, hName1, hName2, hName3,
    hc1Load, hc2Load, hc3Load, hc1NotStk, hc2NotStk, hc3NotStk⟩
  let s0 := e.state
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by rw [hadm.pc, hEo]; simp
  have hsp16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 64 := hadm.stackBytes
  have hsp64 : 64 ≤ s0.sp.toNat := hadm.stackRoom
  have hx0_0 : s0.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := hadm.argRegs 0 (by simp [argsList])
  have hx1_0 : s0.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := hadm.argRegs 1 (by simp [argsList])
  have hstackIn8 : ∀ k : Nat, 8 ≤ k → k ≤ 64 → ∀ j < 8,
      Contract.stack e (s0.sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    intro k hk1 hk2 j hj
    unfold Contract.stack; rw [hsb]
    exact bv_sub_off_add_lt s0.sp k j ⟨hk1, hk2⟩ (by omega) hsp64
  have hlink_sz : (linkedArr e.base c1Base c2Base).size = 13 := rfl
  have hfetchAt : ∀ (k : Fin 13) (mem : Arm64.Memory),
      (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k.val)) =
        Arm64.decode ((linkedArr e.base c1Base c2Base)[k.val]'(by rw [hlink_sz]; exact k.isLt)) := by
    intro k mem hml; rw [hProg]
    exact fetch_word_at e.base (linkedArr e.base c1Base c2Base) mem hml ⟨k.val, by rw [hlink_sz]; exact k.isLt⟩
  have hload0 : (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded s0.mem :=
    hProg ▸ hadm.loaded
  -- Step 0: stp x29, x30, [sp, #-48]!
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0]; have hf := hfetchAt ⟨0, by omega⟩ s0.mem hload0; dsimp only [linkedArr] at hf; simpa [dec0] using hf
  have hspAligned0 : checkAddrSPAligned s0 (.PreIndex .sp (-48#64)) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; exact hsp16
  have hcw0_a : s0.mem.canWrite (s0.sp - 48#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 48#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn8 48 (by omega) (by omega) j hj)).2
  have hcw0_b : s0.mem.canWrite (s0.sp - 40#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 40#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn8 40 (by omega) (by omega) j hj)).2
  let s1 := e.prog.evalInst i0 s0
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)))).writeReg64 .sp (s0.sp - 48#64)).advancePC) := by
    dsimp only [s1, Arm64.Program.evalInst, execInstWithSvc, i0, execStp]
    have hea : evalAddrMode s0 (.PreIndex .sp (-48#64)) = (s0.sp - 48#64, some (.sp, s0.sp - 48#64)) := by
      simp only [evalAddrMode, State.readReg64, s0, bv_add_neg48_eq]
    simp only [hspAligned0, hea, bv_sub48_add_8, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      MemWidth.bytes, hcw0_a, hcw0_b, Arm64.Memory.writeSized, argReg]
    rfl
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun0
  have hs1_pc : s1.pc = e.base + 4#64 := by rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem, hpc0]
  have hs1_sp : s1.sp = s0.sp - 48#64 := by rw [hs1_eq]; rfl
  have hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)) := by rw [hs1_eq]; rfl
  have hs1_x0 : s1.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by rw [hs1_eq]; exact hx0_0
  have hs1_x1 : s1.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by rw [hs1_eq]; exact hx1_0
  have hs1_cs : ∀ k, (19 ≤ k ∧ k ≤ 29) ∨ k = 18 → s1.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k _; rw [hs1_eq]; rfl
  have hcw1_b : (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).canWrite (s0.sp - 40#64) 8 = true := by
    rw [canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]; exact hcw0_b
  have hload1 : (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded s1.mem := by
    rw [hs1_mem_eq]
    exact codeLoaded_write64_of_canWrite _ _ _ _ (codeLoaded_write64_of_canWrite _ _ _ _ hload0 hcw0_a) hcw1_b
  -- Step 1: mov x29, sp
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc]; have hf := hfetchAt ⟨1, by omega⟩ s1.mem hload1; dsimp only [linkedArr] at hf; simpa [dec1] using hf
  let s2 := e.prog.evalInst i1 s1
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
    dsimp only [s2, Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by rw [hs2_eq]; simp [State.advancePC, State.writeReg64, hs1_pc]; bv_omega
  have hs2_sp : s2.sp = s0.sp - 48#64 := by rw [hs2_eq]; exact hs1_sp
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  have hs2_x0 : s2.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
    rw [hs2_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s1 29#5 0#5 _ (by decide)).trans hs1_x0
  have hs2_x1 : s2.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
    rw [hs2_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s1 29#5 1#5 _ (by decide)).trans hs1_x1
  have hs2_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → s2.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk; rw [hs2_eq, readReg64_advancePC]
    have hne5 : BitVec.ofNat 5 k ≠ 29#5 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    rcases hk with ⟨h1, h2⟩ | rfl
    · exact (writeReg64_readReg64_diff s1 29#5 (BitVec.ofNat 5 k) _ hne5).trans (hs1_cs k (Or.inl ⟨h1, by omega⟩))
    · exact (writeReg64_readReg64_diff s1 29#5 (BitVec.ofNat 5 18) _ hne5).trans (hs1_cs 18 (Or.inr rfl))
  -- Step 2: str x1, [sp, #16]
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_pc, hs2_mem]; have hf := hfetchAt ⟨2, by omega⟩ s1.mem hload1; dsimp only [linkedArr] at hf; simpa [dec2] using hf
  have hspAligned2 : checkAddrSPAligned s2 (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs2_sp]
    exact sp_sub48_aligned16 s0.sp hsp16 hsp64
  have hcw2' : s1.mem.canWrite (s0.sp - 32#64) 8 = true := by
    rw [hs1_mem_eq, canWrite_of_perm_eq (fun q => perm_write64 _ _ q _),
      canWrite_of_perm_eq (fun q => perm_write64 _ _ q _)]
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 32#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn8 32 (by omega) (by omega) j hj)).2
  let s3 := e.prog.evalInst i2 s2
  have hs3_eq : s3 = (s2.setMem (s1.mem.write64 (s0.sp - 32#64) (BitVec.ofNat 64 a.out))).advancePC := by
    dsimp only [s3, Arm64.Program.evalInst, execInstWithSvc, i2, execStr, MemWidth.bytes]
    have hea : evalAddrMode s2 (.Offset .sp 16#64) = (s0.sp - 32#64, none) := by
      simp [evalAddrMode, State.readReg64, hs2_sp, bv_sub48_add_16]
    rw [hea]
    simp only [hspAligned2, hs2_mem, hcw2', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Arm64.Memory.writeSized]
    rw [show s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.out from hs2_x1]
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + 12#64 := by rw [hs3_eq]; simp [State.advancePC, State.setMem, hs2_pc]; bv_omega
  have hs3_sp : s3.sp = s0.sp - 48#64 := by rw [hs3_eq]; exact hs2_sp
  have hs3_mem_eq : s3.mem = s1.mem.write64 (s0.sp - 32#64) (BitVec.ofNat 64 a.out) := by rw [hs3_eq]; rfl
  have hs3_x0 : s3.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by rw [hs3_eq]; exact hs2_x0
  have hs3_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → s3.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk; rw [hs3_eq]; exact hs2_cs k hk
  have hload3 : (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded s3.mem := by
    rw [hs3_mem_eq]; exact codeLoaded_write64_of_canWrite _ _ _ _ hload1 hcw2'
  -- Step 3: add x1, sp, #24
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc]; have hf := hfetchAt ⟨3, by omega⟩ s3.mem hload3; dsimp only [linkedArr] at hf; simpa [dec3] using hf
  let s4 := e.prog.evalInst i3 s3
  have hs4_eq : s4 = (s3.writeReg64 (.gpr 1#5) (s0.sp - 24#64)).advancePC := by
    dsimp only [s4, Arm64.Program.evalInst, execInstWithSvc, i3, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg,
      hs3_sp, bv_sub48_add_24]
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + 16#64 := by rw [hs4_eq]; simp [State.advancePC, State.writeReg64, hs3_pc]; bv_omega
  have hs4_sp : s4.sp = s0.sp - 48#64 := by rw [hs4_eq]; exact hs3_sp
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; rfl
  have hs4_x0 : s4.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
    rw [hs4_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s3 1#5 0#5 _ (by decide)).trans hs3_x0
  have hs4_x1 : s4.readReg64 (argReg 1) = s0.sp - 24#64 := by
    rw [hs4_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 1#5 (by decide) _
  have hs4_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → s4.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk; rw [hs4_eq, readReg64_advancePC]
    have hne5 : BitVec.ofNat 5 k ≠ 1#5 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff s3 1#5 (BitVec.ofNat 5 k) _ hne5).trans (hs3_cs k hk)
  -- Step 4: bl c1Base
  let i4 := Arm64.Instr.bl (((callImm (e.base + 16#64) c1Base).signExtend 64) <<< 2)
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hs4_pc, hs4_mem]
    have hf := hfetchAt ⟨4, by omega⟩ s3.mem hload3
    have hword : (linkedArr e.base c1Base c2Base)[4]'(by rw [hlink_sz]; omega) =
        blWord (callImm (e.base + 16#64) c1Base) := rfl
    rw [hword, decode_blWord] at hf
    exact hf
  let s5 := e.prog.evalInst i4 s4
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 30#5) (s4.pc + 4#64)).setPC
      (s4.pc + (((callImm (e.base + 16#64) c1Base).signExtend 64) <<< 2)) := rfl
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_pc : s5.pc = c1Base := by rw [hs5_eq]; simp only [State.setPC, hs4_pc]; exact callReach_add hReach1
  have hs5_sp : s5.sp = s0.sp - 48#64 := by rw [hs5_eq]; exact hs4_sp
  have hs5_mem : s5.mem = s3.mem := by rw [hs5_eq]; exact hs4_mem
  have hs5_x0 : s5.readReg64 (argReg 0) = BitVec.ofNat 64 a.state := by
    rw [hs5_eq]; exact (writeReg64_readReg64_diff s4 30#5 0#5 _ (by decide)).trans hs4_x0
  have hs5_x1 : s5.readReg64 (argReg 1) = s0.sp - 24#64 := by
    rw [hs5_eq]; exact (writeReg64_readReg64_diff s4 30#5 1#5 _ (by decide)).trans hs4_x1
  have hs5_lr : s5.readReg64 (argReg 30) = e.base + 20#64 := by
    rw [hs5_eq]
    change ((s4.writeReg64 (.gpr 30#5) (s4.pc + 4#64)).setPC _).readReg64 (.gpr 30#5) = e.base + 20#64
    rw [readReg64_setPC, writeReg64_readReg64_same _ 30#5 (by decide), hs4_pc]; bv_omega
  have hs5_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → s5.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk; rw [hs5_eq]
    have hne5 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff s4 30#5 (BitVec.ofNat 5 k) _ hne5).trans (hs4_cs k hk)
  have hs5_perm : ∀ q, s5.mem.perm q = s0.mem.perm q := fun q => by
    rw [hs5_mem, hs3_mem_eq, hs1_mem_eq, perm_write64, perm_write64, perm_write64]
  have hs5_lazy : ∀ q, s0.mem.isLazyFree q = false → s5.mem.isLazyFree q = false := fun q hq => by
    rw [hs5_mem, hs3_mem_eq, hs1_mem_eq]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq))
  have hs5_mem_outside : ∀ q, ¬Contract.stack e q → s5.mem.read8 q = m q := by
    intro q hq
    rw [hs5_mem, hs3_mem_eq, hs1_mem_eq]
    have hne1 : ∀ j < 8, q ≠ s0.sp - 48#64 + BitVec.ofNat 64 j :=
      fun j hj heq => hq (heq ▸ hstackIn8 48 (by omega) (by omega) j hj)
    have hne2 : ∀ j < 8, q ≠ s0.sp - 40#64 + BitVec.ofNat 64 j :=
      fun j hj heq => hq (heq ▸ hstackIn8 40 (by omega) (by omega) j hj)
    have hne3 : ∀ j < 8, q ≠ s0.sp - 32#64 + BitVec.ofNat 64 j :=
      fun j hj heq => hq (heq ▸ hstackIn8 32 (by omega) (by omega) j hj)
    rw [read8_write64_ne_of_forall _ _ _ _ hne3,
        read8_write64_ne_of_forall _ _ _ _ hne2,
        read8_write64_ne_of_forall _ _ _ _ hne1]
    exact hadm.memory q
  have hc1Load_s5 : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).CodeLoaded s5.mem := by
    refine codeLoaded_of_mem_eq hc1Load ?_ hs5_perm hs5_lazy
    intro idx hidx
    rw [hs5_mem_outside _ fun hst => by
      apply hc1NotStk _ _ hst
      unfold Within
      have hlen : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).code.length = 24 := by
        rw [ofWords_code_length]; rfl
      rw [hlen] at hidx
      have hpl := hc1Load; rw [Arm64.Program.CodeLoaded] at hpl
      have hpl21 := hpl.2.1; rw [hlen] at hpl21
      have hbase : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).base = c1Base := rfl
      have htoNat : (c1Base + BitVec.ofNat 64 idx).toNat = c1Base.toNat + idx := by
        rw [hbase] at hpl21; bv_omega
      rw [hbase, htoNat]; omega]
    exact (hadm.memory _).symm
  have hc2Load_s5 : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s5.mem := by
    refine codeLoaded_of_mem_eq hc2Load ?_ hs5_perm hs5_lazy
    intro idx hidx
    rw [hs5_mem_outside _ fun hst => by
      apply hc2NotStk _ _ hst
      unfold Within
      have hlen : (Arm64.Program.ofWords c2Base c2Words.toList).code.length = 28 := by
        rw [ofWords_code_length]; rfl
      rw [hlen] at hidx
      have hpl := hc2Load; rw [Arm64.Program.CodeLoaded] at hpl
      have hpl21 := hpl.2.1; rw [hlen] at hpl21
      have hbase : (Arm64.Program.ofWords c2Base c2Words.toList).base = c2Base := rfl
      have htoNat : (c2Base + BitVec.ofNat 64 idx).toNat = c2Base.toNat + idx := by
        rw [hbase] at hpl21; bv_omega
      rw [hbase, htoNat]; omega]
    exact (hadm.memory _).symm
  have hc3Load_s5 : (Arm64.Program.ofWords c3Base (c3Words a.preset).toList).CodeLoaded s5.mem := by
    refine codeLoaded_of_mem_eq hc3Load ?_ hs5_perm hs5_lazy
    intro idx hidx
    rw [hs5_mem_outside _ fun hst => by
      apply hc3NotStk _ _ hst
      unfold Within
      have hlen : (Arm64.Program.ofWords c3Base (c3Words a.preset).toList).code.length = 20 := by
        rw [ofWords_code_length]; cases a.preset <;> rfl
      rw [hlen] at hidx
      have hpl := hc3Load; rw [Arm64.Program.CodeLoaded] at hpl
      have hpl21 := hpl.2.1; rw [hlen] at hpl21
      have hbase : (Arm64.Program.ofWords c3Base (c3Words a.preset).toList).base = c3Base := rfl
      have htoNat : (c3Base + BitVec.ofNat 64 idx).toNat = c3Base.toNat + idx := by
        rw [hbase] at hpl21; bv_omega
      rw [hbase, htoNat]; omega]
    exact (hadm.memory _).symm
  exact ⟨c1Base, c2Base, c3Base, s1, s2, s3, s4, s5,
    hText, hEo, hMkEv, hProg, hReach1, hReach2, hReach3, hName1, hName2, hName3,
    hc1NotStk, hc2NotStk, hc3NotStk, hrun0, rfl, rfl, rfl, rfl, rfl,
    hf0, hf1, hf2, hf3, hf4, hs1_run, hs2_run, hs3_run, hs4_run, hs5_run,
    hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs4_pc, hs5_pc, hs5_x0, hs5_x1, hs5_lr, hs5_cs,
    hs1_mem_eq, hs3_mem_eq, hs5_mem, hs5_perm, hs5_lazy, hs5_mem_outside,
    hload3, hc1Load_s5, hc2Load_s5, hc3Load_s5⟩

set_option maxHeartbeats 400000 in
private theorem caller_mid (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c1Base c2Base : BitVec 64)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (_hText : e.textBytes = bytes0.size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base))
    (hReach2 : CallReach (e.base + 40#64) c2Base)
    (s3 fc1 : Arm64.State)
    (hs3_mem_eq_read : ∀ j < 8, s3.mem.read8 (e.state.sp - 32#64 + BitVec.ofNat 64 j) =
      (BitVec.ofNat 64 a.out).extractLsb' (8 * j) 8)
    (hfc1_run : fc1.status = .Running)
    (hfc1_pc : fc1.pc = e.base + 20#64)
    (hfc1_sp : fc1.sp = e.state.sp - 48#64)
    (hfc1_perm : ∀ q, fc1.mem.perm q = e.state.mem.perm q)
    (hfc1_lazy : ∀ q, e.state.mem.isLazyFree q = false → fc1.mem.isLazyFree q = false)
    (hfc1_load0 : (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded fc1.mem)
    (hc2Load_fc1 : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded fc1.mem)
    (hfc1_mem_saved : ∀ j < 8, fc1.mem.read8 (e.state.sp - 32#64 + BitVec.ofNat 64 j) =
      s3.mem.read8 (e.state.sp - 32#64 + BitVec.ofNat 64 j))
    (hfc1_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → fc1.readReg64 (argReg k) = e.state.readReg64 (argReg k)) :
    ∃ s6 s7 s8 s9 s10 s11 : Arm64.State,
      s6 = e.prog.evalInst i5 fc1 ∧
      s7 = e.prog.evalInst i6 s6 ∧
      s8 = e.prog.evalInst i7 s7 ∧
      s9 = e.prog.evalInst i8 s8 ∧
      s10 = e.prog.evalInst i9 s9 ∧
      s11 = e.prog.evalInst (Arm64.Instr.bl (((callImm (e.base + 40#64) c2Base).signExtend 64) <<< 2)) s10 ∧
      e.prog.fetchMem fc1.mem fc1.pc = some i5 ∧
      e.prog.fetchMem s6.mem s6.pc = some i6 ∧
      e.prog.fetchMem s7.mem s7.pc = some i7 ∧
      e.prog.fetchMem s8.mem s8.pc = some i8 ∧
      e.prog.fetchMem s9.mem s9.pc = some i9 ∧
      e.prog.fetchMem s10.mem s10.pc = some (Arm64.Instr.bl (((callImm (e.base + 40#64) c2Base).signExtend 64) <<< 2)) ∧
      s6.status = .Running ∧ s7.status = .Running ∧ s8.status = .Running ∧
      s9.status = .Running ∧ s10.status = .Running ∧ s11.status = .Running ∧
      s6.sp = e.state.sp - 48#64 ∧ s7.sp = e.state.sp - 48#64 ∧ s8.sp = e.state.sp - 48#64 ∧
      s9.sp = e.state.sp - 48#64 ∧ s10.sp = e.state.sp - 48#64 ∧ s11.sp = e.state.sp - 48#64 ∧
      s10.pc = e.base + 40#64 ∧ s11.pc = c2Base ∧
      s11.readReg64 (argReg 0) = e.state.sp - 24#64 ∧
      s11.readReg64 (argReg 1) = e.state.sp - 16#64 ∧
      s11.readReg64 (argReg 2) = BitVec.ofNat 64 a.out ∧
      s11.readReg64 (argReg 30) = e.base + 44#64 ∧
      (∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → s11.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s7.mem = fc1.mem.write64 (e.state.sp - 16#64) 1#64 ∧
      s11.mem = s7.mem ∧
      (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded s7.mem ∧
      (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s11.mem := by
  let s0 := e.state
  have hsp16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 64 := hadm.stackBytes
  have hsp64 : 64 ≤ s0.sp.toNat := hadm.stackRoom
  let tmp1Addr : BitVec 64 := s0.sp - 24#64
  let tmp2Addr : BitVec 64 := s0.sp - 16#64
  have hstackIn8 : ∀ k : Nat, 8 ≤ k → k ≤ 64 → ∀ j < 8,
      Contract.stack e (s0.sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    intro k hk1 hk2 j hj; unfold Contract.stack; rw [hsb]
    exact bv_sub_off_add_lt s0.sp k j ⟨hk1, hk2⟩ (by omega) hsp64
  have hlink_sz : (linkedArr e.base c1Base c2Base).size = 13 := rfl
  have hfetchAt : ∀ (k : Fin 13) (mem : Arm64.Memory),
      (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k.val)) =
        Arm64.decode ((linkedArr e.base c1Base c2Base)[k.val]'(by rw [hlink_sz]; exact k.isLt)) := by
    intro k mem hml; rw [hProg]
    exact fetch_word_at e.base (linkedArr e.base c1Base c2Base) mem hml ⟨k.val, by rw [hlink_sz]; exact k.isLt⟩
  -- Step 5: mov x9, #1
  have hf5 : e.prog.fetchMem fc1.mem fc1.pc = some i5 := by
    rw [hfc1_pc]; have hf := hfetchAt ⟨5, by omega⟩ fc1.mem hfc1_load0; dsimp only [linkedArr] at hf; simpa [dec5] using hf
  let s6 := e.prog.evalInst i5 fc1
  have hs6_eq : s6 = (fc1.writeReg64 (.gpr 9#5) 1#64).advancePC := rfl
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hfc1_run
  have hs6_pc : s6.pc = e.base + 24#64 := by rw [hs6_eq]; simp [State.advancePC, State.writeReg64, hfc1_pc]; bv_omega
  have hs6_sp : s6.sp = s0.sp - 48#64 := by rw [hs6_eq]; exact hfc1_sp
  have hs6_mem : s6.mem = fc1.mem := by rw [hs6_eq]; rfl
  have hs6_x9 : s6.readReg64 (.gpr 9#5) = 1#64 := by
    rw [hs6_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 9#5 (by decide) _
  have hs6_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → s6.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk; rw [hs6_eq, readReg64_advancePC]
    have hne5 : BitVec.ofNat 5 k ≠ 9#5 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff fc1 9#5 (BitVec.ofNat 5 k) _ hne5).trans (hfc1_cs k hk)
  -- Step 6: str x9, [sp, #32]
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hs6_pc, hs6_mem]; have hf := hfetchAt ⟨6, by omega⟩ fc1.mem hfc1_load0; dsimp only [linkedArr] at hf; simpa [dec6] using hf
  have hspAligned6 : checkAddrSPAligned s6 (.Offset .sp 32#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs6_sp]; exact sp_sub48_aligned16 s0.sp hsp16 hsp64
  have hcw6 : fc1.mem.canWrite tmp2Addr 8 = true := by
    rw [canWrite_of_perm_eq hfc1_perm]
    exact canWrite8_of_canWrite1 s0.mem tmp2Addr fun j hj =>
      (hadm.stackPerm _ (hstackIn8 16 (by omega) (by omega) j hj)).2
  let s7 := e.prog.evalInst i6 s6
  have hs7_eq : s7 = (s6.setMem (fc1.mem.write64 tmp2Addr 1#64)).advancePC := by
    dsimp only [s7, Arm64.Program.evalInst, execInstWithSvc, i6, execStr, MemWidth.bytes]
    have hea : evalAddrMode s6 (.Offset .sp 32#64) = (tmp2Addr, none) := by
      simp [evalAddrMode, State.readReg64, hs6_sp, tmp2Addr, bv_sub48_add_32]
    rw [hea]
    simp only [hspAligned6, hs6_mem, hcw6, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Arm64.Memory.writeSized]
    rw [show s6.readReg64 (.gpr 9#5) = 1#64 from hs6_x9]
  have hs7_run : s7.status = .Running := by rw [hs7_eq]; exact hs6_run
  have hs7_pc : s7.pc = e.base + 28#64 := by rw [hs7_eq]; simp [State.advancePC, State.setMem, hs6_pc]; bv_omega
  have hs7_sp : s7.sp = s0.sp - 48#64 := by rw [hs7_eq]; exact hs6_sp
  have hs7_mem_eq : s7.mem = fc1.mem.write64 tmp2Addr 1#64 := by rw [hs7_eq]; rfl
  have hs7_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → s7.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk; rw [hs7_eq]; exact hs6_cs k hk
  have hload7 : (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded s7.mem := by
    rw [hs7_mem_eq]; exact codeLoaded_write64_of_canWrite _ _ _ _ hfc1_load0 hcw6
  have hc2Load_s7 : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded s7.mem := by
    rw [hs7_mem_eq]; exact codeLoaded_write64_of_canWrite _ _ _ _ hc2Load_fc1 hcw6
  -- Step 7: add x0, sp, #24
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [hs7_pc]; have hf := hfetchAt ⟨7, by omega⟩ s7.mem hload7; dsimp only [linkedArr] at hf; simpa [dec7] using hf
  let s8 := e.prog.evalInst i7 s7
  have hs8_eq : s8 = (s7.writeReg64 (.gpr 0#5) tmp1Addr).advancePC := by
    dsimp only [s8, Arm64.Program.evalInst, execInstWithSvc, i7, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg,
      hs7_sp, tmp1Addr, bv_sub48_add_24]
  have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hs7_run
  have hs8_pc : s8.pc = e.base + 32#64 := by rw [hs8_eq]; simp [State.advancePC, State.writeReg64, hs7_pc]; bv_omega
  have hs8_sp : s8.sp = s0.sp - 48#64 := by rw [hs8_eq]; exact hs7_sp
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq]; rfl
  have hs8_x0 : s8.readReg64 (argReg 0) = tmp1Addr := by
    rw [hs8_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 0#5 (by decide) _
  have hs8_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → s8.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk; rw [hs8_eq, readReg64_advancePC]
    have hne5 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff s7 0#5 (BitVec.ofNat 5 k) _ hne5).trans (hs7_cs k hk)
  -- Step 8: add x1, sp, #32
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [hs8_pc, hs8_mem]; have hf := hfetchAt ⟨8, by omega⟩ s7.mem hload7; dsimp only [linkedArr] at hf; simpa [dec8] using hf
  let s9 := e.prog.evalInst i8 s8
  have hs9_eq : s9 = (s8.writeReg64 (.gpr 1#5) tmp2Addr).advancePC := by
    dsimp only [s9, Arm64.Program.evalInst, execInstWithSvc, i8, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg,
      hs8_sp, tmp2Addr, bv_sub48_add_32]
  have hs9_run : s9.status = .Running := by rw [hs9_eq]; exact hs8_run
  have hs9_pc : s9.pc = e.base + 36#64 := by rw [hs9_eq]; simp [State.advancePC, State.writeReg64, hs8_pc]; bv_omega
  have hs9_sp : s9.sp = s0.sp - 48#64 := by rw [hs9_eq]; exact hs8_sp
  have hs9_mem : s9.mem = s7.mem := by rw [hs9_eq]; exact hs8_mem
  have hs9_x0 : s9.readReg64 (argReg 0) = tmp1Addr := by
    rw [hs9_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s8 1#5 0#5 _ (by decide)).trans hs8_x0
  have hs9_x1 : s9.readReg64 (argReg 1) = tmp2Addr := by
    rw [hs9_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 1#5 (by decide) _
  have hs9_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → s9.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk; rw [hs9_eq, readReg64_advancePC]
    have hne5 : BitVec.ofNat 5 k ≠ 1#5 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff s8 1#5 (BitVec.ofNat 5 k) _ hne5).trans (hs8_cs k hk)
  -- Step 9: ldr x2, [sp, #16]
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [hs9_pc, hs9_mem]; have hf := hfetchAt ⟨9, by omega⟩ s7.mem hload7; dsimp only [linkedArr] at hf; simpa [dec9] using hf
  have hspAligned9 : checkAddrSPAligned s9 (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hs9_sp]; exact sp_sub48_aligned16 s0.sp hsp16 hsp64
  have hcr9 : s9.mem.canRead (s0.sp - 32#64) 8 = true := by
    rw [hs9_mem, hs7_mem_eq]
    apply canRead_of_perm_mono (fun q => (perm_write64 _ _ q _).trans (hfc1_perm q))
      (fun q hq => isLazyFree_write64_false _ _ _ _ (hfc1_lazy q hq))
    exact canRead8_of_canRead1 s0.mem (s0.sp - 32#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn8 32 (by omega) (by omega) j hj)).1
  have hs9_read_out : s9.mem.read64 (s0.sp - 32#64) = BitVec.ofNat 64 a.out := by
    have hdisj_tmp2 : ∀ j < 8, ∀ k < 8, s0.sp - 32#64 + BitVec.ofNat 64 j ≠ tmp2Addr + BitVec.ofNat 64 k := by
      intro j hj k hk heq
      change s0.sp - 32#64 + BitVec.ofNat 64 j = s0.sp - 16#64 + BitVec.ofNat 64 k at heq; bv_omega
    have hsame_j : ∀ j < 8, s9.mem.read8 (s0.sp - 32#64 + BitVec.ofNat 64 j) =
        (BitVec.ofNat 64 a.out).extractLsb' (8 * j) 8 := by
      intro j hj
      rw [hs9_mem, hs7_mem_eq, read8_write64_ne_of_forall _ _ _ _ (hdisj_tmp2 j hj),
        hfc1_mem_saved j hj, hs3_mem_eq_read j hj]
    unfold Arm64.Memory.read64; dsimp only
    have h0 : s9.mem.read8 (s0.sp - 32#64 + 0#64) = (BitVec.ofNat 64 a.out).extractLsb' 0 8 := hsame_j 0 (by omega)
    rw [h0, hsame_j 1 (by omega), hsame_j 2 (by omega), hsame_j 3 (by omega),
      hsame_j 4 (by omega), hsame_j 5 (by omega), hsame_j 6 (by omega), hsame_j 7 (by omega)]
    exact pack_extractLsb8 _
  let s10 := e.prog.evalInst i9 s9
  have hs10_eq : s10 = (s9.writeReg64 (.gpr 2#5) (BitVec.ofNat 64 a.out)).advancePC := by
    dsimp only [s10, Arm64.Program.evalInst, execInstWithSvc, i9, execLdr, MemWidth.bytes]
    have hea : evalAddrMode s9 (.Offset .sp 16#64) = (s0.sp - 32#64, none) := by
      simp [evalAddrMode, State.readReg64, hs9_sp, bv_sub48_add_16]
    rw [hea]; dsimp only
    rw [ite_eq_right (fun h => by simp [hspAligned9] at h),
        ite_eq_right (fun h => by simp [hcr9] at h)]
    change (s9.writeReg64 (.gpr 2#5) (s9.mem.read64 (s0.sp - 32#64))).advancePC =
      (s9.writeReg64 (.gpr 2#5) (BitVec.ofNat 64 a.out)).advancePC
    rw [hs9_read_out]
  have hs10_run : s10.status = .Running := by rw [hs10_eq]; exact hs9_run
  have hs10_pc : s10.pc = e.base + 40#64 := by rw [hs10_eq]; simp [State.advancePC, State.writeReg64, hs9_pc]; bv_omega
  have hs10_sp : s10.sp = s0.sp - 48#64 := by rw [hs10_eq]; exact hs9_sp
  have hs10_mem : s10.mem = s7.mem := by rw [hs10_eq]; exact hs9_mem
  have hs10_x0 : s10.readReg64 (argReg 0) = tmp1Addr := by
    rw [hs10_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s9 2#5 0#5 _ (by decide)).trans hs9_x0
  have hs10_x1 : s10.readReg64 (argReg 1) = tmp2Addr := by
    rw [hs10_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff s9 2#5 1#5 _ (by decide)).trans hs9_x1
  have hs10_x2 : s10.readReg64 (argReg 2) = BitVec.ofNat 64 a.out := by
    rw [hs10_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 2#5 (by decide) _
  have hs10_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → s10.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk; rw [hs10_eq, readReg64_advancePC]
    have hne5 : BitVec.ofNat 5 k ≠ 2#5 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff s9 2#5 (BitVec.ofNat 5 k) _ hne5).trans (hs9_cs k hk)
  -- Step 10: bl c2Base
  let i10 := Arm64.Instr.bl (((callImm (e.base + 40#64) c2Base).signExtend 64) <<< 2)
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [hs10_pc, hs10_mem]
    have hf := hfetchAt ⟨10, by omega⟩ s7.mem hload7
    have hword : (linkedArr e.base c1Base c2Base)[10]'(by rw [hlink_sz]; omega) =
        blWord (callImm (e.base + 40#64) c2Base) := rfl
    rw [hword, decode_blWord] at hf
    exact hf
  let s11 := e.prog.evalInst i10 s10
  have hs11_eq : s11 = (s10.writeReg64 (.gpr 30#5) (s10.pc + 4#64)).setPC
      (s10.pc + (((callImm (e.base + 40#64) c2Base).signExtend 64) <<< 2)) := rfl
  have hs11_run : s11.status = .Running := by rw [hs11_eq]; exact hs10_run
  have hs11_pc : s11.pc = c2Base := by rw [hs11_eq]; simp only [State.setPC, hs10_pc]; exact callReach_add hReach2
  have hs11_sp : s11.sp = s0.sp - 48#64 := by rw [hs11_eq]; exact hs10_sp
  have hs11_mem : s11.mem = s7.mem := by rw [hs11_eq]; exact hs10_mem
  have hs11_x0 : s11.readReg64 (argReg 0) = tmp1Addr := by
    rw [hs11_eq]; exact (writeReg64_readReg64_diff s10 30#5 0#5 _ (by decide)).trans hs10_x0
  have hs11_x1 : s11.readReg64 (argReg 1) = tmp2Addr := by
    rw [hs11_eq]; exact (writeReg64_readReg64_diff s10 30#5 1#5 _ (by decide)).trans hs10_x1
  have hs11_x2 : s11.readReg64 (argReg 2) = BitVec.ofNat 64 a.out := by
    rw [hs11_eq]; exact (writeReg64_readReg64_diff s10 30#5 2#5 _ (by decide)).trans hs10_x2
  have hs11_lr : s11.readReg64 (argReg 30) = e.base + 44#64 := by
    rw [hs11_eq]
    change ((s10.writeReg64 (.gpr 30#5) (s10.pc + 4#64)).setPC _).readReg64 (.gpr 30#5) = e.base + 44#64
    rw [readReg64_setPC, writeReg64_readReg64_same _ 30#5 (by decide), hs10_pc]; bv_omega
  have hs11_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → s11.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk; rw [hs11_eq]
    have hne5 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    exact (writeReg64_readReg64_diff s10 30#5 (BitVec.ofNat 5 k) _ hne5).trans (hs10_cs k hk)
  exact ⟨s6, s7, s8, s9, s10, s11,
    rfl, rfl, rfl, rfl, rfl, rfl,
    hf5, hf6, hf7, hf8, hf9, hf10,
    hs6_run, hs7_run, hs8_run, hs9_run, hs10_run, hs11_run,
    hs6_sp, hs7_sp, hs8_sp, hs9_sp, hs10_sp, hs11_sp,
    hs10_pc, hs11_pc, hs11_x0, hs11_x1, hs11_x2, hs11_lr, hs11_cs,
    hs7_mem_eq, hs11_mem, hload7, hs11_mem ▸ hc2Load_s7⟩

set_option maxHeartbeats 400000 in
private theorem caller_tail (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c1Base c2Base : BitVec 64)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base))
    (fc2 : Arm64.State)
    (hfc2_run : fc2.status = .Running)
    (hfc2_pc : fc2.pc = e.base + 44#64)
    (hfc2_sp : fc2.sp = e.state.sp - 48#64)
    (hfc2_x0 : (fc2.readReg64 (argReg 0)).toNat = Status.OK)
    (hfc2_perm : ∀ q, fc2.mem.perm q = e.state.mem.perm q)
    (hfc2_lazy : ∀ q, e.state.mem.isLazyFree q = false → fc2.mem.isLazyFree q = false)
    (hfc2_load0 : (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded fc2.mem)
    (hfc2_read29 : fc2.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29))
    (hfc2_read30 : fc2.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 30))
    (hfc2_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → fc2.readReg64 (argReg k) = e.state.readReg64 (argReg k)) :
    ∃ s12 s13 : Arm64.State,
      s12 = e.prog.evalInst i11 fc2 ∧
      s13 = e.prog.evalInst i12 s12 ∧
      e.prog.fetchMem fc2.mem fc2.pc = some i11 ∧
      e.prog.fetchMem s12.mem s12.pc = some i12 ∧
      s12.status = .Running ∧ s13.status = .Running ∧
      s12.sp = e.state.sp ∧ s13.sp = e.state.sp ∧
      s12.mem = fc2.mem ∧ s13.mem = fc2.mem ∧
      (s13.readReg64 (argReg 0)).toNat = Status.OK ∧
      Returned e s13 := by
  let s0 := e.state
  have hsp16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 64 := hadm.stackBytes
  have hsp64 : 64 ≤ s0.sp.toNat := hadm.stackRoom
  have hstackIn8 : ∀ k : Nat, 8 ≤ k → k ≤ 64 → ∀ j < 8,
      Contract.stack e (s0.sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    intro k hk1 hk2 j hj; unfold Contract.stack; rw [hsb]
    exact bv_sub_off_add_lt s0.sp k j ⟨hk1, hk2⟩ (by omega) hsp64
  have hlink_sz : (linkedArr e.base c1Base c2Base).size = 13 := rfl
  have hfetchAt : ∀ (k : Fin 13) (mem : Arm64.Memory),
      (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k.val)) =
        Arm64.decode ((linkedArr e.base c1Base c2Base)[k.val]'(by rw [hlink_sz]; exact k.isLt)) := by
    intro k mem hml; rw [hProg]
    exact fetch_word_at e.base (linkedArr e.base c1Base c2Base) mem hml ⟨k.val, by rw [hlink_sz]; exact k.isLt⟩
  have hf11 : e.prog.fetchMem fc2.mem fc2.pc = some i11 := by
    rw [hfc2_pc]; have hf := hfetchAt ⟨11, by omega⟩ fc2.mem hfc2_load0; dsimp only [linkedArr] at hf; simpa [dec11] using hf
  have hspAligned11 : checkAddrSPAligned fc2 (.PostIndex .sp 48#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg checkRegSPAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hfc2_sp]; exact sp_sub48_aligned16 s0.sp hsp16 hsp64
  have hfc2_cr0 : fc2.mem.canRead (s0.sp - 48#64) 8 = true := by
    rw [canRead_of_perm_mono hfc2_perm hfc2_lazy]
    exact canRead8_of_canRead1 s0.mem (s0.sp - 48#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn8 48 (by omega) (by omega) j hj)).1
  have hfc2_cr1 : fc2.mem.canRead (s0.sp - 40#64) 8 = true := by
    rw [canRead_of_perm_mono hfc2_perm hfc2_lazy]
    exact canRead8_of_canRead1 s0.mem (s0.sp - 40#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn8 40 (by omega) (by omega) j hj)).1
  let s12 := e.prog.evalInst i11 fc2
  have hs12_eq : s12 = (((fc2.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC := by
    dsimp only [s12, Arm64.Program.evalInst, execInstWithSvc, i11, execLdp, MemWidth.bytes]
    have hfc2_read29' : fc2.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := hfc2_read29
    have hfc2_read30' : fc2.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := hfc2_read30
    have hea : evalAddrMode fc2 (.PostIndex .sp 48#64) = (s0.sp - 48#64, some (.sp, s0.sp)) := by
      simp [evalAddrMode, State.readReg64, hfc2_sp, s0, bv_sub48_add_48]
    rw [hea]
    simp only [hspAligned11, bv_sub48_add_8, hfc2_cr0, hfc2_cr1, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.Memory.readSized,
      hfc2_read29', hfc2_read30']
    rfl
  have hs12_run : s12.status = .Running := by rw [hs12_eq]; exact hfc2_run
  have hs12_pc : s12.pc = e.base + 48#64 := by rw [hs12_eq]; simp [State.advancePC, State.writeReg64, hfc2_pc]; bv_omega
  have hs12_sp : s12.sp = s0.sp := by rw [hs12_eq]; rfl
  have hs12_mem : s12.mem = fc2.mem := by rw [hs12_eq]; rfl
  have hs12_x0 : (s12.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [hs12_eq, readReg64_advancePC]
    have hr : (((fc2.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 0#5) = fc2.readReg64 (.gpr 0#5) := by
      rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
          writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]
      rfl
    change ((((fc2.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 0#5)).toNat = Status.OK
    rw [hr]; exact hfc2_x0
  have hs12_lr : s12.readReg64 (.gpr 30#5) = Contract.ret e := by
    rw [hs12_eq, readReg64_advancePC]
    change (((fc2.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 30#5) = Contract.ret e
    rw [writeReg64_readReg64_same _ 30#5 (by decide)]; rfl
  have hf12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
    rw [hs12_pc, hs12_mem]; have hf := hfetchAt ⟨12, by omega⟩ fc2.mem hfc2_load0; dsimp only [linkedArr] at hf; simpa [dec12] using hf
  let s13 := e.prog.evalInst i12 s12
  have hs13_eq : s13 = s12.setPC (s12.readReg64 (.gpr 30#5)) := rfl
  have hs13_run : s13.status = .Running := by rw [hs13_eq]; exact hs12_run
  have hs13_mem : s13.mem = fc2.mem := by rw [hs13_eq]; exact hs12_mem
  have hs13_pc : s13.pc = Contract.ret e := by rw [hs13_eq]; exact hs12_lr
  have hs13_sp : s13.sp = s0.sp := by rw [hs13_eq]; exact hs12_sp
  have hs13_x0 : (s13.readReg64 (argReg 0)).toNat = Status.OK := by rw [hs13_eq]; exact hs12_x0
  have hs13_saved : Returned e s13 := by
    refine ⟨hs13_pc, hs13_sp, ?_, ?_⟩
    · intro k hk1 _hk2
      by_cases hk29 : k = 29
      · subst hk29
        rw [hs13_eq, hs12_eq, readReg64_setPC, readReg64_advancePC]
        change (((fc2.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
          (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 29#5) = s0.readReg64 (argReg 29)
        rw [writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide), writeReg64_readReg64_same _ 29#5 (by decide)]
      · have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
          intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
        have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
          intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
        rw [hs13_eq, hs12_eq, readReg64_setPC, readReg64_advancePC]
        change (((fc2.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
          (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (argReg k)
        rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30,
          writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29]
        exact hfc2_cs k (Or.inl ⟨hk1, by omega⟩)
    · rw [hs13_eq, hs12_eq, readReg64_setPC, readReg64_advancePC]
      change (((fc2.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 18#5) = s0.readReg64 (argReg 18)
      rw [writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide), writeReg64_readReg64_diff _ 29#5 18#5 _ (by decide)]
      exact hfc2_cs 18 (Or.inr rfl)
  exact ⟨s12, s13, rfl, rfl, hf11, hf12, hs12_run, hs13_run, hs12_sp, hs13_sp,
    hs12_mem, hs13_mem, hs13_x0, hs13_saved⟩

private theorem bv_sub24_ne_sub16 (sp : BitVec 64) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    sp - 24#64 + BitVec.ofNat 64 j ≠ sp - 16#64 + BitVec.ofNat 64 k := by bv_omega
private theorem bv_sub_slot_ne (sp : BitVec 64) {off tgt : Nat} (hoff : off = 48 ∨ off = 40)
    (htgt : tgt = 32 ∨ tgt = 16) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j ≠ sp - BitVec.ofNat 64 tgt + BitVec.ofNat 64 k := by
  rcases hoff with rfl | rfl <;> rcases htgt with rfl | rfl <;> bv_omega
private theorem bv_sub48_ne_sub40 (sp : BitVec 64) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    sp - 48#64 + BitVec.ofNat 64 j ≠ sp - 40#64 + BitVec.ofNat 64 k := by bv_omega
private theorem bv_sub48_sub8 (sp : BitVec 64) : sp - 48#64 - 8#64 = sp - 56#64 := by bv_omega
private theorem bv_sub48_sub16 (sp : BitVec 64) : sp - 48#64 - 16#64 = sp - 64#64 := by bv_omega
private theorem bv_sub_sub48_le16 (sp low : BitVec 64) (h : (sp - 48#64 - low).toNat ≤ 16) :
    (sp - low).toNat ≤ 64 := by bv_omega
private theorem bv_sub_sub48_le0 (sp low : BitVec 64) (h : (sp - 48#64 - low).toNat ≤ 0) :
    (sp - low).toNat ≤ 64 := by bv_omega
private theorem bv_sub_sub48_48 (sp : BitVec 64) : (sp - (sp - 48#64)).toNat ≤ 64 := by bv_omega
private theorem bv_sub_self_le64 (sp : BitVec 64) : (sp - sp).toNat ≤ 64 := by bv_omega

private theorem bv_add_idx_toNat (base : BitVec 64) (idx n : Nat)
    (hfit : base.toNat + n ≤ 2 ^ 64) (hi : idx < n) :
    (base + BitVec.ofNat 64 idx).toNat = base.toNat + idx := by bv_omega

private theorem filterMap_map_target (evs : List Event) (f : BitVec 64 → String) :
    evs.filterMap (fun ev => ev.target.map f) =
      (evs.map Event.target).filterMap (Option.map f) := by
  induction evs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filterMap_cons]
    cases x.target <;> simp [ih]

private theorem apart_of_stack_disj {e : Contract.Env} {a n b m : Nat}
    (hna : 0 < n) (hmb : 0 < m)
    (ha : ∀ q : BitVec 64, Within a n q → Contract.stack e q)
    (hb : ∀ q : BitVec 64, Within b m q → ¬Contract.stack e q)
    (hfa : a + n ≤ 2 ^ 64) (_hfb : b + m ≤ 2 ^ 64) :
    Apart a n b m := by
  by_cases h1 : a + n ≤ b
  · exact Or.inl h1
  · by_cases h2 : b + m ≤ a
    · exact Or.inr h2
    · exfalso
      let q : BitVec 64 := BitVec.ofNat 64 (max a b)
      have hq_nat : q.toNat = max a b := by
        simp only [q, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hqa : Within a n q := by unfold Within; rw [hq_nat]; omega
      have hqb : Within b m q := by unfold Within; rw [hq_nat]; omega
      exact hb q hqb (ha q hqa)

set_option maxHeartbeats 800000 in
private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (ent : spec.entry m a) (adm : machine.admissible e m a) :
    ∃ (f : Arm64.State) (evs : List Event),
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Spec.Guarantees spec .arm64 stepBound (machine.stack e) m a (project e f evs) ∧
      Returned e f ∧
      f.status = .Running ∧
      (project e f evs).reads =
        (DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩).filter
          (fun p => !decide (Contract.stack e p) && !decide (image e p)) ∧
      (project e f evs).writes =
        DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ ∧
      (project e f evs).calls =
        ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot", "lantern_saturating_sub"] ∧
      (project e f evs).steps = 31 := by
  rcases ent with ⟨hs_al, hs_fit, ho_al, ho_fit, _hapart⟩
  have hadm := adm.1.2
  obtain ⟨c1Base, c2Base, c3Base, s1, s2, s3, s4, s5,
    hText, _hEo, hMkEv, hProg, hReach1, hReach2, hReach3, hName1, hName2, hName3,
    hc1NotStk, hc2NotStk, hc3NotStk, hrun0, hs1_def, hs2_def, hs3_def, hs4_def, hs5_def,
    hf0, hf1, hf2, hf3, hf4, hs1_run, hs2_run, hs3_run, hs4_run, hs5_run,
    hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs4_pc, hs5_pc, hs5_x0, hs5_x1, hs5_lr, hs5_cs,
    hs1_mem_eq, hs3_mem_eq, hs5_mem, hs5_perm, hs5_lazy, hs5_mem_outside,
    _hload3, hc1Load_s5, _hc2Load_s5, hc3Load_s5⟩ := caller_prefix e m a adm
  have hsp16 : e.state.sp.toNat % 16 = 0 := hadm.spAligned
  have hsb : e.stackBytes = 64 := hadm.stackBytes
  have hsp64 : 64 ≤ e.state.sp.toNat := hadm.stackRoom
  have hlen_main : (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).code.length = 52 := by
    rw [ofWords_code_length]; simp [linkedWords, linkedArr]
  have he_fit : e.base.toNat + 52 ≤ 2 ^ 64 := by
    have hcl := _hload3; rw [Arm64.Program.CodeLoaded] at hcl
    have h21 := hcl.2.1; rw [hlen_main] at h21; exact h21
  have hlen_c2 : (Arm64.Program.ofWords c2Base c2Words.toList).code.length = 28 := by
    rw [ofWords_code_length]; decide
  have hc2_fit : c2Base.toNat + 28 ≤ 2 ^ 64 := by
    have hcl := _hc2Load_s5; rw [Arm64.Program.CodeLoaded] at hcl
    have h21 := hcl.2.1; rw [hlen_c2] at h21; exact h21
  have hstackIn8 : ∀ k : Nat, 8 ≤ k → k ≤ 64 → ∀ j < 8,
      Contract.stack e (e.state.sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    intro k hk1 hk2 j hj; unfold Contract.stack; rw [hsb]
    exact bv_sub_off_add_lt e.state.sp k j ⟨hk1, hk2⟩ (by omega) hsp64
  -- Compose Callee 1: lantern_get_current_epoch
  let tmp1Addr : BitVec 64 := e.state.sp - 24#64
  let tmp2Addr : BitVec 64 := e.state.sp - 16#64
  let c1Args : GetCurrentEpoch.Args := { preset := a.preset, state := a.state, out := tmp1Addr.toNat }
  let eC1 : Contract.Env :=
    { state := s5
      prog := Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList
      base := c1Base
      textBytes := 24
      calleeName := e.calleeName
      mkEvent := Lantern.Proofs.ARM64.lantern_get_current_epoch.mkEvent
      stackBytes := 16
      entryOffset := 0 }
  have hmin_pos : 0 < GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
  have hc1_apart_state : Apart tmp1Addr.toNat 8 a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) := by
    refine apart_of_stack_disj (by omega) hmin_pos
      (fun q hqt => by
        unfold Within at hqt; unfold Contract.stack; rw [hsb]
        have htmp1 : tmp1Addr.toNat = e.state.sp.toNat - 24 := sp_sub24_toNat e.state.sp hsp64; omega)
      (fun q hqs hst => (hadm.stackApart q hst).2.1 hqs)
      (sp_sub_fits8 e.state.sp 24 hsp64 (by omega)) hs_fit
  have hc1Ent : GetCurrentEpoch.spec.entry s5.mem.read8 c1Args :=
    ⟨hs_al, hs_fit, sp_sub_aligned8 e.state.sp 24 hsp16 (by omega) (by omega),
     sp_sub_fits8 e.state.sp 24 hsp64 (by omega), hc1_apart_state⟩
  have hc1Preset : Lantern.Proofs.ARM64.lantern_get_current_epoch.HasCalleePreset eC1 a.preset :=
    ⟨rfl, rfl, rfl, c3Base, rfl, hReach3, hName3, hc3Load_s5, fun addr haddr => by
      unfold Contract.stack; dsimp only [eC1]; rw [hs5_sp]
      intro hst; apply hc3NotStk addr haddr
      unfold Contract.stack; rw [hsb]; have := sp_sub48_toNat e.state.sp hsp64; omega⟩
  have hc1Adm : Lantern.ARM64.lantern_get_current_epoch.machine.admissible eC1 s5.mem.read8 c1Args := by
    refine ⟨⟨⟨a.preset, hc1Preset⟩, ?_⟩, hc1Preset⟩
    refine {
      loaded := hc1Load_s5
      placed := by
        have hcl := hc1Load_s5; rw [Arm64.Program.CodeLoaded] at hcl
        have h21 := hcl.2.1
        have hsz : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).code.length = 24 := by
          rw [ofWords_code_length]; rfl
        have hbase : (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList).base = c1Base := rfl
        rw [hsz, hbase] at h21; exact h21
      running := hs5_run
      pc := by simpa [eC1] using hs5_pc
      memory := fun _ => rfl
      argCount := by simp [GetCurrentEpoch.argsList]
      argRegs := fun i hi => by
        simp only [GetCurrentEpoch.argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact hs5_x0
        · dsimp only [GetCurrentEpoch.argsList, List.getElem_cons_succ, List.getElem_cons_zero, c1Args, tmp1Addr]
          rw [BitVec.ofNat_toNat]; exact hs5_x1
      argFit := fun x hx => by
        simp only [GetCurrentEpoch.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · dsimp only [c1Args] at *; unfold Fits at hs_fit; omega
        · exact tmp1Addr.isLt
      spAligned := by rw [show eC1.state.sp = e.state.sp - 48#64 from hs5_sp]; exact sp_sub48_aligned16 e.state.sp hsp16 hsp64
      stackBytes := rfl
      stackRoom := by change 16 ≤ s5.sp.toNat; rw [hs5_sp, sp_sub48_toNat e.state.sp hsp64]; omega
      stackApart := fun q hst => by
        have hst' : Contract.stack e q := by
          unfold Contract.stack at hst ⊢; dsimp only [eC1] at hst
          rw [hs5_sp, sp_sub48_toNat e.state.sp hsp64] at hst; rw [hsb]; omega
        refine ⟨fun him => hc1NotStk q him hst', (hadm.stackApart q hst').2.1, fun hw => ?_⟩
        unfold Contract.stack at hst; dsimp only [eC1] at hst
        rw [hs5_sp, sp_sub48_toNat e.state.sp hsp64] at hst
        change Within tmp1Addr.toNat 8 q at hw; unfold Within at hw
        have : tmp1Addr.toNat = e.state.sp.toNat - 24 := sp_sub24_toNat e.state.sp hsp64
        omega
      dataApart := fun q hw him => by
        apply hc1NotStk q him
        change Within tmp1Addr.toNat 8 q at hw; unfold Within at hw
        unfold Contract.stack; rw [hsb]
        have : tmp1Addr.toNat = e.state.sp.toNat - 24 := sp_sub24_toNat e.state.sp hsp64
        omega
      stackPerm := fun q hst => by
        have hst' : Contract.stack e q := by
          unfold Contract.stack at hst ⊢; dsimp only [eC1] at hst
          rw [hs5_sp, sp_sub48_toNat e.state.sp hsp64] at hst; rw [hsb]; omega
        have hsp0 := hadm.stackPerm q hst'
        exact ⟨canRead_of_perm_mono hs5_perm hs5_lazy q 1 hsp0.1,
               by rw [canWrite_of_perm_eq hs5_perm q 1]; exact hsp0.2⟩
      readPerm := fun q hr =>
        canRead_of_perm_mono hs5_perm hs5_lazy q 1 (hadm.readPerm q hr)
      writePerm := fun q hw => by
        have hst' : Contract.stack e q := by
          change Within tmp1Addr.toNat 8 q at hw; unfold Within at hw
          unfold Contract.stack; rw [hsb]
          have : tmp1Addr.toNat = e.state.sp.toNat - 24 := sp_sub24_toNat e.state.sp hsp64
          omega
        have hsp0 := hadm.stackPerm q hst'
        exact ⟨canRead_of_perm_mono hs5_perm hs5_lazy q 1 hsp0.1,
               by rw [canWrite_of_perm_eq hs5_perm q 1]; exact hsp0.2⟩ }
  obtain ⟨⟨fc1, runC1, evsC1, hwC1, rfl⟩, hForallC1⟩ :=
    Lantern.ARM64.lantern_get_current_epoch.equal eC1 s5.mem.read8 c1Args hc1Ent hc1Adm
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 fc1 (project eC1 fc1 evsC1) ⟨evsC1, hwC1, rfl⟩
  obtain ⟨hPermC1, hLazyC1, hLenC1, hTgtC1, hReadsC1, hWritesC1⟩ :=
    callee1_trace_info a.preset hc1Load_s5 hc3Load_s5 hReach3 hs5_pc hwC1
  have hfc1_run : fc1.status = .Running := hwC1.alive
  have hfc1_pc : fc1.pc = e.base + 20#64 := by
    have hr := hRetC1.1; change fc1.pc = s5.readReg64 (argReg 30) at hr; rw [hr, hs5_lr]
  have hfc1_sp : fc1.sp = e.state.sp - 48#64 := by
    have hb := hRetC1.2.1; change fc1.sp = s5.sp at hb; rw [hb, hs5_sp]
  have hfc1_mem_outside : ∀ q, ¬Within tmp1Addr.toNat 8 q → ¬Contract.stack eC1 q →
      fc1.mem.read8 q = s5.mem.read8 q :=
    fun q hnw hns => hGC1.unchanged q hnw (fun h => h) hns
  have hfc1_tmp1 : HoldsU64 fc1.mem.read8 tmp1Addr.toNat (GetCurrentEpoch.ref a.preset m a.state) := by
    have hres := hGC1.result.2
    change HoldsU64 fc1.mem.read8 tmp1Addr.toNat (GetCurrentEpoch.ref a.preset s5.mem.read8 a.state) at hres
    rwa [getCurrentEpoch_ref_eq_of_within a.preset s5.mem.read8 m a.state hs_fit fun q hq =>
      hs5_mem_outside q (fun hst => (hadm.stackApart q hst).2.1 hq)] at hres
  have hfc1_perm : ∀ q, fc1.mem.perm q = e.state.mem.perm q := fun q => (hPermC1 q).trans (hs5_perm q)
  have hfc1_lazy : ∀ q, e.state.mem.isLazyFree q = false → fc1.mem.isLazyFree q = false :=
    fun q hq => hLazyC1 q (hs5_lazy q hq)
  have hfc1_load0 : (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded fc1.mem := by
    refine codeLoaded_of_mem_eq _hload3 ?_ hPermC1 hLazyC1
    intro idx hidx
    apply hfc1_mem_outside
    · intro hw
      have hst : Contract.stack e (e.base + BitVec.ofNat 64 idx) := by
        change Within tmp1Addr.toNat 8 (e.base + BitVec.ofNat 64 idx) at hw; unfold Within at hw
        unfold Contract.stack; rw [hsb]; have : tmp1Addr.toNat = e.state.sp.toNat - 24 := sp_sub24_toNat e.state.sp hsp64; omega
      have himg : image e (e.base + BitVec.ofNat 64 idx) := by
        unfold image Within
        rw [hlen_main] at hidx
        have htoNat : (e.base + BitVec.ofNat 64 idx).toNat = e.base.toNat + idx :=
          bv_add_idx_toNat e.base idx 52 he_fit hidx
        rw [htoNat, hText]; have hbytes0 : bytes0.size = 52 := rfl; omega
      exact (hadm.stackApart _ hst).1 himg
    · intro hst
      change Contract.stack eC1 (e.base + BitVec.ofNat 64 idx) at hst
      have hst' : Contract.stack e (e.base + BitVec.ofNat 64 idx) := by
        unfold Contract.stack at hst ⊢; dsimp only [eC1] at hst
        rw [hs5_sp, sp_sub48_toNat e.state.sp hsp64] at hst; rw [hsb]; omega
      have himg : image e (e.base + BitVec.ofNat 64 idx) := by
        unfold image Within
        rw [hlen_main] at hidx
        have htoNat : (e.base + BitVec.ofNat 64 idx).toNat = e.base.toNat + idx :=
          bv_add_idx_toNat e.base idx 52 he_fit hidx
        rw [htoNat, hText]; have hbytes0 : bytes0.size = 52 := rfl; omega
      exact (hadm.stackApart _ hst').1 himg
  have hc2Load_fc1 : (Arm64.Program.ofWords c2Base c2Words.toList).CodeLoaded fc1.mem := by
    refine codeLoaded_of_mem_eq _hc2Load_s5 ?_ hPermC1 hLazyC1
    intro idx hidx
    apply hfc1_mem_outside
    · intro hw
      have hst : Contract.stack e (c2Base + BitVec.ofNat 64 idx) := by
        change Within tmp1Addr.toNat 8 (c2Base + BitVec.ofNat 64 idx) at hw; unfold Within at hw
        unfold Contract.stack; rw [hsb]; have : tmp1Addr.toNat = e.state.sp.toNat - 24 := sp_sub24_toNat e.state.sp hsp64; omega
      apply hc2NotStk (c2Base + BitVec.ofNat 64 idx) _ hst
      unfold Within
      rw [hlen_c2] at hidx
      have htoNat : (c2Base + BitVec.ofNat 64 idx).toNat = c2Base.toNat + idx :=
        bv_add_idx_toNat c2Base idx 28 hc2_fit hidx
      rw [htoNat]; omega
    · intro hst
      change Contract.stack eC1 (c2Base + BitVec.ofNat 64 idx) at hst
      have hst' : Contract.stack e (c2Base + BitVec.ofNat 64 idx) := by
        unfold Contract.stack at hst ⊢; dsimp only [eC1] at hst
        rw [hs5_sp, sp_sub48_toNat e.state.sp hsp64] at hst; rw [hsb]; omega
      apply hc2NotStk (c2Base + BitVec.ofNat 64 idx) _ hst'
      unfold Within
      rw [hlen_c2] at hidx
      have htoNat : (c2Base + BitVec.ofNat 64 idx).toNat = c2Base.toNat + idx :=
        bv_add_idx_toNat c2Base idx 28 hc2_fit hidx
      rw [htoNat]; omega
  have hfc1_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → fc1.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk
    rcases hk with ⟨hk1, hk2⟩ | rfl
    · exact (hRetC1.2.2.1 k hk1 (by omega)).trans (hs5_cs k (Or.inl ⟨hk1, hk2⟩))
    · exact hRetC1.2.2.2.trans (hs5_cs 18 (Or.inr rfl))
  have hs3_mem_eq_read : ∀ j < 8, s3.mem.read8 (e.state.sp - 32#64 + BitVec.ofNat 64 j) =
      (BitVec.ofNat 64 a.out).extractLsb' (8 * j) 8 := by
    intro j hj; rw [hs3_mem_eq, read8_write64_byte _ _ _ j hj]
  have hfc1_mem_saved : ∀ j < 8, fc1.mem.read8 (e.state.sp - 32#64 + BitVec.ofNat 64 j) =
      s3.mem.read8 (e.state.sp - 32#64 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [← hs5_mem]
    apply hfc1_mem_outside
    · intro hw
      change Within tmp1Addr.toNat 8 _ at hw; unfold Within at hw
      have := bv_sub_off_add_eq e.state.sp 32 j (by omega) (by omega) (by omega) hsp64
      have : tmp1Addr.toNat = e.state.sp.toNat - 24 := sp_sub24_toNat e.state.sp hsp64
      omega
    · intro hst
      unfold Contract.stack at hst; dsimp only [eC1] at hst
      rw [hs5_sp, sp_sub48_toNat e.state.sp hsp64] at hst
      have := bv_sub_off_add_eq e.state.sp 32 j (by omega) (by omega) (by omega) hsp64
      omega
  -- Caller middle: steps 5..10
  obtain ⟨s6, s7, s8, s9, s10, s11,
    hs6_def, hs7_def, hs8_def, hs9_def, hs10_def, hs11_def,
    hf5, hf6, hf7, hf8, hf9, hf10,
    hs6_run, hs7_run, hs8_run, hs9_run, hs10_run, hs11_run,
    hs6_sp, hs7_sp, hs8_sp, hs9_sp, hs10_sp, hs11_sp,
    hs10_pc, hs11_pc, hs11_x0, hs11_x1, hs11_x2, hs11_lr, hs11_cs,
    hs7_mem_eq, hs11_mem, hload7, hc2Load_s11⟩ :=
    caller_mid e m a c1Base c2Base hadm hText hProg hReach2 s3 fc1
      hs3_mem_eq_read hfc1_run hfc1_pc hfc1_sp hfc1_perm hfc1_lazy hfc1_load0 hc2Load_fc1
      hfc1_mem_saved hfc1_cs
  -- Compose Callee 2: lantern_saturating_sub
  let c2Args : SaturatingSub.Args := { a := tmp1Addr.toNat, b := tmp2Addr.toNat, out := a.out }
  let eC2 : Contract.Env :=
    { state := s11
      prog := Arm64.Program.ofWords c2Base c2Words.toList
      base := c2Base
      textBytes := 28
      calleeName := e.calleeName
      mkEvent := Lantern.ARM64.lantern_saturating_sub.mkEventFn
      stackBytes := 0
      entryOffset := 0 }
  have hc2Ent : SaturatingSub.spec.entry s11.mem.read8 c2Args :=
    ⟨sp_sub_aligned8 e.state.sp 24 hsp16 (by omega) (by omega),
     sp_sub_aligned8 e.state.sp 16 hsp16 (by omega) (by omega),
     ho_al,
     sp_sub_fits8 e.state.sp 24 hsp64 (by omega),
     sp_sub_fits8 e.state.sp 16 hsp64 (by omega),
     ho_fit⟩
  have hs11_perm : ∀ q, s11.mem.perm q = e.state.mem.perm q := fun q => by
    rw [hs11_mem, hs7_mem_eq, perm_write64]; exact hfc1_perm q
  have hs11_lazy : ∀ q, e.state.mem.isLazyFree q = false → s11.mem.isLazyFree q = false := fun q hq => by
    rw [hs11_mem, hs7_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (hfc1_lazy q hq)
  have hc2Adm : Lantern.ARM64.lantern_saturating_sub.machine.admissible eC2 s11.mem.read8 c2Args := by
    refine ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩, ?_⟩
    refine {
      loaded := hc2Load_s11
      placed := by
        have hcl := hc2Load_s11; rw [Arm64.Program.CodeLoaded] at hcl
        have hbase : (Arm64.Program.ofWords c2Base c2Words.toList).base = c2Base := rfl
        have h21 := hcl.2.1; rw [hlen_c2, hbase] at h21; exact h21
      running := hs11_run
      pc := by simpa [eC2] using hs11_pc
      memory := fun _ => rfl
      argCount := by simp [SaturatingSub.argsList]
      argRegs := fun i hi => by
        simp only [SaturatingSub.argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · dsimp only [SaturatingSub.argsList, List.getElem_cons_succ, List.getElem_cons_zero, c2Args, tmp1Addr]
          rw [BitVec.ofNat_toNat]; exact hs11_x0
        · dsimp only [SaturatingSub.argsList, List.getElem_cons_succ, List.getElem_cons_zero, c2Args, tmp2Addr]
          rw [BitVec.ofNat_toNat]; exact hs11_x1
        · simpa [SaturatingSub.argsList] using hs11_x2
      argFit := fun x hx => by
        simp only [SaturatingSub.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact tmp1Addr.isLt
        · exact tmp2Addr.isLt
        · dsimp only [c2Args] at *; unfold Fits at ho_fit; omega
      spAligned := by rw [show eC2.state.sp = e.state.sp - 48#64 from hs11_sp]; exact sp_sub48_aligned16 e.state.sp hsp16 hsp64
      stackBytes := rfl
      stackRoom := Nat.zero_le _
      stackApart := fun q hst => by
        exfalso; unfold Contract.stack at hst; dsimp only [eC2] at hst; omega
      dataApart := fun q hw him => by
        change Within a.out 8 q at hw; change Within c2Base.toNat 28 q at him
        unfold Within at him hw
        have hcl := _hc2Load_s5; rw [Arm64.Program.CodeLoaded] at hcl
        let idx : Nat := q.toNat - c2Base.toNat
        have hidx : idx < 28 := by omega
        have hrx := (hcl.2.2 idx (by rw [hlen_c2]; exact hidx)).2.1
        have hqeq : c2Base + BitVec.ofNat 64 idx = q := by
          apply BitVec.eq_of_toNat_eq
          rw [bv_add_idx_toNat c2Base idx 28 hc2_fit hidx]; omega
        change s5.mem.perm (c2Base + BitVec.ofNat 64 idx) = some Perm.rx at hrx
        rw [hqeq, hs5_perm q] at hrx
        have hcw_q := (hadm.writePerm q hw).2
        simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hcw_q
        rw [hrx] at hcw_q; simp [Perm.rx] at hcw_q
      stackPerm := fun q hst => by
        exfalso; unfold Contract.stack at hst; dsimp only [eC2] at hst; omega
      readPerm := fun q hr => by
        apply canRead_of_perm_mono hs11_perm hs11_lazy q 1
        rcases hr with hr1 | hr2
        · have hst : Contract.stack e q := by
            change Within tmp1Addr.toNat 8 q at hr1; unfold Within at hr1
            unfold Contract.stack; rw [hsb]; have : tmp1Addr.toNat = e.state.sp.toNat - 24 := sp_sub24_toNat e.state.sp hsp64; omega
          exact (hadm.stackPerm q hst).1
        · have hst : Contract.stack e q := by
            change Within tmp2Addr.toNat 8 q at hr2; unfold Within at hr2
            unfold Contract.stack; rw [hsb]; have : tmp2Addr.toNat = e.state.sp.toNat - 16 := sp_sub16_toNat e.state.sp hsp64; omega
          exact (hadm.stackPerm q hst).1
      writePerm := fun q hw =>
        ⟨canRead_of_perm_mono hs11_perm hs11_lazy q 1 (hadm.writePerm q hw).1,
         by rw [canWrite_of_perm_eq hs11_perm q 1]; exact (hadm.writePerm q hw).2⟩ }
  obtain ⟨⟨fc2, runC2, evsC2, hwC2, rfl⟩, hForallC2⟩ :=
    Lantern.ARM64.lantern_saturating_sub.equal eC2 s11.mem.read8 c2Args hc2Ent hc2Adm
  obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 (project eC2 fc2 evsC2) ⟨evsC2, hwC2, rfl⟩
  obtain ⟨hPermC2, hLazyC2, hLenC2, hTgtC2, hReadsC2, hWritesC2⟩ :=
    callee2_trace_info hc2Load_s11 hs11_pc hwC2
  have hfc2_run : fc2.status = .Running := hwC2.alive
  have hfc2_pc : fc2.pc = e.base + 44#64 := by
    have hr := hRetC2.1; change fc2.pc = s11.readReg64 (argReg 30) at hr; rw [hr, hs11_lr]
  have hfc2_sp : fc2.sp = e.state.sp - 48#64 := by
    have hb := hRetC2.2.1; change fc2.sp = s11.sp at hb; rw [hb, hs11_sp]
  have hfc2_x0 : (fc2.readReg64 (argReg 0)).toNat = Status.OK := by
    simpa [project] using hGC2.result.1
  have hfc2_mem_outside : ∀ q, ¬Within a.out 8 q → fc2.mem.read8 q = s11.mem.read8 q := by
    intro q hnw
    exact hGC2.unchanged q hnw (fun h => h) fun hst => by
      change Contract.stack eC2 q at hst; unfold Contract.stack at hst; dsimp only [eC2] at hst; omega
  have hfc2_tmp1 : u64At s11.mem.read8 tmp1Addr.toNat = GetCurrentEpoch.ref a.preset m a.state := by
    have hdisj : ∀ j < 8, ∀ k < 8, tmp1Addr + BitVec.ofNat 64 j ≠ tmp2Addr + BitVec.ofNat 64 k :=
      fun j hj k hk => bv_sub24_ne_sub16 e.state.sp j k hj hk
    have hsame : ∀ j < 8, s11.mem.read8 (BitVec.ofNat 64 (tmp1Addr.toNat + j)) =
        fc1.mem.read8 (BitVec.ofNat 64 (tmp1Addr.toNat + j)) := by
      intro j hj
      have ha : BitVec.ofNat 64 (tmp1Addr.toNat + j) = tmp1Addr + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; have := tmp1Addr.isLt
        have : tmp1Addr.toNat = e.state.sp.toNat - 24 := sp_sub24_toNat e.state.sp hsp64
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      rw [ha, hs11_mem, hs7_mem_eq, read8_write64_ne_of_forall _ _ _ _ (hdisj j hj)]
    have hu_eq : u64At s11.mem.read8 tmp1Addr.toNat = u64At fc1.mem.read8 tmp1Addr.toNat := by
      unfold u64At; exact readLE_eq_of_within s11.mem.read8 fc1.mem.read8 tmp1Addr.toNat 8 hsame
    rw [hu_eq]; exact hfc1_tmp1.2
  have hfc2_tmp2 : u64At s11.mem.read8 tmp2Addr.toNat = 1 := by
    have hsame : ∀ j < 8, s11.mem.read8 (BitVec.ofNat 64 (tmp2Addr.toNat + j)) =
        (1#64 : BitVec 64).extractLsb' (8 * j) 8 := by
      intro j hj
      have ha : BitVec.ofNat 64 (tmp2Addr.toNat + j) = tmp2Addr + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; have : tmp2Addr.toNat = e.state.sp.toNat - 16 := sp_sub16_toNat e.state.sp hsp64
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [ha, hs11_mem, hs7_mem_eq, read8_write64_byte]; exact hj
    have h0 := hsame 0 (by omega); simp only [Nat.add_zero] at h0
    have h1 := hsame 1 (by omega)
    have h2 := hsame 2 (by omega)
    have h3 := hsame 3 (by omega)
    have h4 := hsame 4 (by omega)
    have h5 := hsame 5 (by omega)
    have h6 := hsame 6 (by omega)
    have h7 := hsame 7 (by omega)
    unfold u64At; simp only [readLE, byteAt]
    rw [h0, h1]
    rw [show tmp2Addr.toNat + 1 + 1 = tmp2Addr.toNat + 2 by omega, h2]
    rw [show tmp2Addr.toNat + 2 + 1 = tmp2Addr.toNat + 3 by omega, h3]
    rw [show tmp2Addr.toNat + 3 + 1 = tmp2Addr.toNat + 4 by omega, h4]
    rw [show tmp2Addr.toNat + 4 + 1 = tmp2Addr.toNat + 5 by omega, h5]
    rw [show tmp2Addr.toNat + 5 + 1 = tmp2Addr.toNat + 6 by omega, h6]
    rw [show tmp2Addr.toNat + 6 + 1 = tmp2Addr.toNat + 7 by omega, h7]
    decide
  have hfc2_res : HoldsU64 fc2.mem.read8 a.out (ref a.preset m a.state) := by
    have hres := hGC2.result.2
    change u64At fc2.mem.read8 a.out =
      (SaturatingSub.saturatingSub (UInt64.ofNat (u64At s11.mem.read8 tmp1Addr.toNat))
        (UInt64.ofNat (u64At s11.mem.read8 tmp2Addr.toNat))).toNat at hres
    rw [hfc2_tmp1, hfc2_tmp2] at hres
    refine ⟨UInt64.toNat_lt _, ?_⟩
    rw [ref_eq_saturatingSub]; exact hres
  have hfc2_perm : ∀ q, fc2.mem.perm q = e.state.mem.perm q := fun q => by
    rw [hPermC2 q, hs11_perm q]
  have hfc2_lazy : ∀ q, e.state.mem.isLazyFree q = false → fc2.mem.isLazyFree q = false := fun q hq =>
    hLazyC2 q (hs11_lazy q hq)
  have hfc2_load0 : (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded fc2.mem := by
    refine codeLoaded_of_mem_eq (hs11_mem ▸ hload7) ?_ hPermC2 hLazyC2
    intro idx hidx
    apply hfc2_mem_outside
    intro hw
    have himg : image e (e.base + BitVec.ofNat 64 idx) := by
      unfold image Within
      rw [hlen_main] at hidx
      have htoNat : (e.base + BitVec.ofNat 64 idx).toNat = e.base.toNat + idx :=
        bv_add_idx_toNat e.base idx 52 he_fit hidx
      have hbytes0 : bytes0.size = 52 := rfl
      rw [htoNat, hText, hbytes0]; omega
    exact hadm.dataApart _ hw himg
  have hfc2_cs : ∀ k, (19 ≤ k ∧ k ≤ 28) ∨ k = 18 → fc2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk
    rcases hk with ⟨hk1, hk2⟩ | rfl
    · exact (hRetC2.2.2.1 k hk1 (by omega)).trans (hs11_cs k (Or.inl ⟨hk1, hk2⟩))
    · exact hRetC2.2.2.2.trans (hs11_cs 18 (Or.inr rfl))
  have hfc2_saved_pt : ∀ off : Nat, off = 48 ∨ off = 40 → ∀ j < 8,
      fc2.mem.read8 (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        s1.mem.read8 (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off hoff j hj
    have hdisj_slot : ∀ tgt : Nat, (tgt = 32 ∨ tgt = 16) → ∀ k < 8,
        e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j ≠ e.state.sp - BitVec.ofNat 64 tgt + BitVec.ofNat 64 k :=
      fun tgt htgt k hk => bv_sub_slot_ne e.state.sp hoff htgt j k hj hk
    have hnot_out : ¬Within a.out 8 (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      rcases hoff with rfl | rfl
      · exact (hadm.stackApart _ (hstackIn8 48 (by omega) (by omega) j hj)).2.2
      · exact (hadm.stackApart _ (hstackIn8 40 (by omega) (by omega) j hj)).2.2
    have hnot_tmp1 : ¬Within tmp1Addr.toNat 8 (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      intro hw; unfold Within at hw
      have ht1 : tmp1Addr.toNat = e.state.sp.toNat - 24 := sp_sub24_toNat e.state.sp hsp64
      rcases hoff with rfl | rfl
      · have := bv_sub_off_add_eq e.state.sp 48 j (by omega) (by omega) (by omega) hsp64; omega
      · have := bv_sub_off_add_eq e.state.sp 40 j (by omega) (by omega) (by omega) hsp64; omega
    have hnot_ec1 : ¬Contract.stack eC1 (e.state.sp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      intro hst; unfold Contract.stack at hst; dsimp only [eC1] at hst
      rw [hs5_sp, sp_sub48_toNat e.state.sp hsp64] at hst
      rcases hoff with rfl | rfl
      · have := bv_sub_off_add_eq e.state.sp 48 j (by omega) (by omega) (by omega) hsp64; omega
      · have := bv_sub_off_add_eq e.state.sp 40 j (by omega) (by omega) (by omega) hsp64; omega
    rw [hfc2_mem_outside _ hnot_out, hs11_mem, hs7_mem_eq,
      read8_write64_ne_of_forall _ _ _ _ (hdisj_slot 16 (Or.inr rfl)),
      hfc1_mem_outside _ hnot_tmp1 hnot_ec1, hs5_mem, hs3_mem_eq,
      read8_write64_ne_of_forall _ _ _ _ (hdisj_slot 32 (Or.inl rfl))]
  have hfc2_read29 : fc2.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29) := by
    have heq_s1 : fc2.mem.read64 (e.state.sp - 48#64) = s1.mem.read64 (e.state.sp - 48#64) := by
      unfold Arm64.Memory.read64; dsimp only
      have h0 : fc2.mem.read8 (e.state.sp - 48#64 + 0#64) = s1.mem.read8 (e.state.sp - 48#64 + 0#64) :=
        hfc2_saved_pt 48 (Or.inl rfl) 0 (by omega)
      rw [h0, hfc2_saved_pt 48 (Or.inl rfl) 1 (by omega), hfc2_saved_pt 48 (Or.inl rfl) 2 (by omega),
        hfc2_saved_pt 48 (Or.inl rfl) 3 (by omega), hfc2_saved_pt 48 (Or.inl rfl) 4 (by omega),
        hfc2_saved_pt 48 (Or.inl rfl) 5 (by omega), hfc2_saved_pt 48 (Or.inl rfl) 6 (by omega),
        hfc2_saved_pt 48 (Or.inl rfl) 7 (by omega)]
    have hs1_r29 : s1.mem.read64 (e.state.sp - 48#64) =
        (e.state.mem.write64 (e.state.sp - 48#64) (e.state.readReg64 (argReg 29))).read64 (e.state.sp - 48#64) := by
      rw [hs1_mem_eq]
      have hdisj : ∀ j < 8, ∀ k < 8, e.state.sp - 48#64 + BitVec.ofNat 64 j ≠ e.state.sp - 40#64 + BitVec.ofNat 64 k :=
        fun j hj k hk => bv_sub48_ne_sub40 e.state.sp j k hj hk
      unfold Arm64.Memory.read64; dsimp only
      have h0 : ((e.state.mem.write64 (e.state.sp - 48#64) (e.state.readReg64 (argReg 29))).write64
          (e.state.sp - 40#64) (e.state.readReg64 (argReg 30))).read8 (e.state.sp - 48#64 + 0#64) =
          (e.state.mem.write64 (e.state.sp - 48#64) (e.state.readReg64 (argReg 29))).read8 (e.state.sp - 48#64 + 0#64) :=
        read8_write64_ne_of_forall _ _ _ _ (hdisj 0 (by omega))
      rw [h0,
        read8_write64_ne_of_forall _ _ _ _ (hdisj 1 (by omega)),
        read8_write64_ne_of_forall _ _ _ _ (hdisj 2 (by omega)),
        read8_write64_ne_of_forall _ _ _ _ (hdisj 3 (by omega)),
        read8_write64_ne_of_forall _ _ _ _ (hdisj 4 (by omega)),
        read8_write64_ne_of_forall _ _ _ _ (hdisj 5 (by omega)),
        read8_write64_ne_of_forall _ _ _ _ (hdisj 6 (by omega)),
        read8_write64_ne_of_forall _ _ _ _ (hdisj 7 (by omega))]
    rw [heq_s1, hs1_r29, read64_write64]
  have hfc2_read30 : fc2.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 30) := by
    have heq_s1 : fc2.mem.read64 (e.state.sp - 40#64) = s1.mem.read64 (e.state.sp - 40#64) := by
      unfold Arm64.Memory.read64; dsimp only
      have h0 : fc2.mem.read8 (e.state.sp - 40#64 + 0#64) = s1.mem.read8 (e.state.sp - 40#64 + 0#64) :=
        hfc2_saved_pt 40 (Or.inr rfl) 0 (by omega)
      rw [h0, hfc2_saved_pt 40 (Or.inr rfl) 1 (by omega), hfc2_saved_pt 40 (Or.inr rfl) 2 (by omega),
        hfc2_saved_pt 40 (Or.inr rfl) 3 (by omega), hfc2_saved_pt 40 (Or.inr rfl) 4 (by omega),
        hfc2_saved_pt 40 (Or.inr rfl) 5 (by omega), hfc2_saved_pt 40 (Or.inr rfl) 6 (by omega),
        hfc2_saved_pt 40 (Or.inr rfl) 7 (by omega)]
    rw [heq_s1, hs1_mem_eq, read64_write64]
  -- Caller tail: steps 11..12
  obtain ⟨s12, s13, hs12_def, hs13_def, hf11, hf12, hs12_run, hs13_run,
    hs12_sp, hs13_sp, hs12_mem, hs13_mem, hs13_x0, hs13_saved⟩ :=
    caller_tail e m a c1Base c2Base hadm hProg fc2 hfc2_run hfc2_pc hfc2_sp hfc2_x0
      hfc2_perm hfc2_lazy hfc2_load0 hfc2_read29 hfc2_read30 hfc2_cs
  -- Stitch DWalk
  let i4 := Arm64.Instr.bl (((callImm (e.base + 16#64) c1Base).signExtend 64) <<< 2)
  let i10 := Arm64.Instr.bl (((callImm (e.base + 40#64) c2Base).signExtend 64) <<< 2)
  have hwTail : DWalk e.prog e.mkEvent 0 fc2 s13 [e.mkEvent i11 fc2, e.mkEvent i12 s12] := by
    refine dwalk_flat_step hfc2_run hf11 (by decide) (by decide) ?_
    rw [← hs12_def]
    have hlast : DWalk e.prog e.mkEvent 0 s12 (e.prog.evalInst i12 s12) [e.mkEvent i12 s12] :=
      .last hs12_run hf12 (by decide) (by rw [← hs13_def]; exact hs13_run)
    rwa [← hs13_def] at hlast
  have hwMid : DWalk e.prog e.mkEvent 0 fc1 s13
      ([e.mkEvent i5 fc1, e.mkEvent i6 s6, e.mkEvent i7 s7, e.mkEvent i8 s8,
        e.mkEvent i9 s9, e.mkEvent i10 s10] ++ (evsC2 ++ [e.mkEvent i11 fc2, e.mkEvent i12 s12])) := by
    refine dwalk_flat_step hfc1_run hf5 (by decide) (by decide) ?_; rw [← hs6_def]
    refine dwalk_flat_step hs6_run hf6 (by decide) (by decide) ?_; rw [← hs7_def]
    refine dwalk_flat_step hs7_run hf7 (by decide) (by decide) ?_; rw [← hs8_def]
    refine dwalk_flat_step hs8_run hf8 (by decide) (by decide) ?_; rw [← hs9_def]
    refine dwalk_flat_step hs9_run hf9 (by decide) (by decide) ?_; rw [← hs10_def]
    refine .step hs10_run hf10 (fun h => by simp [isReturn, i10] at h) ?_
    have hi10_da : depthAfter i10 0 = 1 := rfl
    rw [hi10_da, ← hs11_def]
    have hhwC2 : DWalk (Arm64.Program.ofWords c2Base c2Words.toList) e.mkEvent 0 s11 fc2 evsC2 := by
      rw [hMkEv]; exact hwC2
    have hwTail' : DWalk (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)) e.mkEvent 0 fc2 s13
        [e.mkEvent i11 fc2, e.mkEvent i12 s12] := hProg ▸ hwTail
    have hcomp := dwalk_compose_call (k := 1) (by omega) hhwC2 hwTail'
    rw [Nat.zero_add] at hcomp
    exact hProg ▸ hcomp
  let evs := [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4] ++
    (evsC1 ++ ([e.mkEvent i5 fc1, e.mkEvent i6 s6, e.mkEvent i7 s7, e.mkEvent i8 s8,
      e.mkEvent i9 s9, e.mkEvent i10 s10] ++ (evsC2 ++ [e.mkEvent i11 fc2, e.mkEvent i12 s12])))
  have hwAll : DWalk e.prog e.mkEvent 0 e.state s13 evs := by
    refine dwalk_flat_step hrun0 hf0 (by decide) (by decide) ?_; rw [← hs1_def]
    refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2_def]
    refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3_def]
    refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4_def]
    refine .step hs4_run hf4 (fun h => by simp [isReturn, i4] at h) ?_
    have hi4_da : depthAfter i4 0 = 1 := rfl
    rw [hi4_da, ← hs5_def]
    have hhwC1 : DWalk (Arm64.Program.ofWords c1Base (c1LinkedArr c1Base c3Base).toList) e.mkEvent 0 s5 fc1 evsC1 := by
      rw [hMkEv]; exact hwC1
    have hwMid' : DWalk (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)) e.mkEvent 0 fc1 s13
        ([e.mkEvent i5 fc1, e.mkEvent i6 s6, e.mkEvent i7 s7, e.mkEvent i8 s8,
          e.mkEvent i9 s9, e.mkEvent i10 s10] ++ (evsC2 ++ [e.mkEvent i11 fc2, e.mkEvent i12 s12])) := hProg ▸ hwMid
    have hcomp := dwalk_compose_call (k := 1) (by omega) hhwC1 hwMid'
    rw [Nat.zero_add] at hcomp
    exact hProg ▸ hcomp
  have hlen : evs.length = 31 := by
    dsimp only [evs]; simp only [List.length_cons, List.length_nil, List.length_append]; omega
  have hcalls : calls e evs =
      ["lantern_get_current_epoch", "lantern_compute_epoch_at_slot", "lantern_saturating_sub"] := by
    unfold calls; dsimp only [evs]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    have h1 : (e.mkEvent i0 e.state).target = none := by rw [hMkEv]; rfl
    have h2 : (e.mkEvent i1 s1).target = none := by rw [hMkEv]; rfl
    have h3 : (e.mkEvent i2 s2).target = none := by rw [hMkEv]; rfl
    have h4 : (e.mkEvent i3 s3).target = none := by rw [hMkEv]; rfl
    have h5 : (e.mkEvent i4 s4).target = some c1Base := by
      rw [hMkEv]; dsimp only [mkEvent, i4]; rw [hs4_pc]; exact congrArg some (callReach_add hReach1)
    have h6 : (e.mkEvent i5 fc1).target = none := by rw [hMkEv]; rfl
    have h7 : (e.mkEvent i6 s6).target = none := by rw [hMkEv]; rfl
    have h8 : (e.mkEvent i7 s7).target = none := by rw [hMkEv]; rfl
    have h9 : (e.mkEvent i8 s8).target = none := by rw [hMkEv]; rfl
    have h10 : (e.mkEvent i9 s9).target = none := by rw [hMkEv]; rfl
    have h11 : (e.mkEvent i10 s10).target = some c2Base := by
      rw [hMkEv]; dsimp only [mkEvent, i10]; rw [hs10_pc]; exact congrArg some (callReach_add hReach2)
    have h12 : (e.mkEvent i11 fc2).target = none := by rw [hMkEv]; rfl
    have h13 : (e.mkEvent i12 s12).target = none := by rw [hMkEv]; rfl
    have hc1_calls : evsC1.filterMap (fun ev => ev.target.map e.calleeName) =
        ["lantern_compute_epoch_at_slot"] := by
      have hfm : evsC1.filterMap (fun ev => ev.target.map e.calleeName) =
          (evsC1.map Event.target).filterMap (Option.map e.calleeName) :=
        filterMap_map_target evsC1 e.calleeName
      rw [hfm, hTgtC1]; simp [hName3]
    have hc2_calls : evsC2.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtC2 ev hev]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hc1_calls, hc2_calls]
    simp [hName1, hName2]
  have hstk : stackUse e evs ≤ 64 := by
    apply stackUse_foldl_le; intro ev hev
    have hc1_stk : ∀ ev' ∈ evsC1, (e.state.sp - ev'.low).toNat ≤ 64 := by
      intro ev' hev'; have hle16 := mem_stackUse_le_of_foldl hGC1.stack ev' hev'
      rw [hs5_sp] at hle16; exact bv_sub_sub48_le16 e.state.sp ev'.low hle16
    have hc2_stk : ∀ ev' ∈ evsC2, (e.state.sp - ev'.low).toNat ≤ 64 := by
      intro ev' hev'; have hle0 := mem_stackUse_le_of_foldl hGC2.stack ev' hev'
      rw [hs11_sp] at hle0; exact bv_sub_sub48_le0 e.state.sp ev'.low hle0
    dsimp only [evs] at hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev1 |
        ((rfl | rfl | rfl | rfl | rfl | rfl) | hev2 | (rfl | rfl))
    · rw [hMkEv]; dsimp only [mkEvent]; exact bv_sub_self_le64 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hs1_sp]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hs2_sp]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hs3_sp]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hs4_sp]; exact bv_sub_sub48_48 _
    · exact hc1_stk ev hev1
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hfc1_sp]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hs6_sp]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hs7_sp]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hs8_sp]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hs9_sp]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hs10_sp]; exact bv_sub_sub48_48 _
    · exact hc2_stk ev hev2
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hfc2_sp]; exact bv_sub_sub48_48 _
    · rw [hMkEv]; dsimp only [mkEvent]; rw [hs12_sp]; exact bv_sub_self_le64 _
  have hin_stk : ∀ (addr : BitVec 64), (∀ j < 8, Contract.stack e (addr + BitVec.ofNat 64 j)) →
      (DataAccess.addresses ⟨true, addr, 8⟩).filter (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] ∧
      (DataAccess.addresses ⟨false, addr, 8⟩).filter (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] := by
    intro addr haddr
    have hempty : ∀ w : Bool,
        (DataAccess.addresses ⟨w, addr, 8⟩).filter (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] := by
      intro w; rw [List.filter_eq_nil_iff]; intro p hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩; simp [haddr j hj]
    exact ⟨hempty true, hempty false⟩
  have hreads_eq : dataBytes e false evs =
      (DataAccess.addresses ⟨false, BitVec.ofNat 64 a.state + 48#64, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (image e p)) := by
    unfold dataBytes; dsimp only [evs]
    simp only [List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hacc_r :
        (e.mkEvent i0 e.state).accesses.filter (fun da => da.write == false) = [] ∧
        (e.mkEvent i1 s1).accesses.filter (fun da => da.write == false) = [] ∧
        (e.mkEvent i2 s2).accesses.filter (fun da => da.write == false) = [] ∧
        (e.mkEvent i3 s3).accesses.filter (fun da => da.write == false) = [] ∧
        (e.mkEvent i4 s4).accesses.filter (fun da => da.write == false) = [] ∧
        (e.mkEvent i5 fc1).accesses.filter (fun da => da.write == false) = [] ∧
        (e.mkEvent i6 s6).accesses.filter (fun da => da.write == false) = [] ∧
        (e.mkEvent i7 s7).accesses.filter (fun da => da.write == false) = [] ∧
        (e.mkEvent i8 s8).accesses.filter (fun da => da.write == false) = [] ∧
        (e.mkEvent i9 s9).accesses.filter (fun da => da.write == false) =
          [{ write := false, address := e.state.sp - 32#64, bytes := 8 }] ∧
        (e.mkEvent i10 s10).accesses.filter (fun da => da.write == false) = [] ∧
        (e.mkEvent i11 fc2).accesses.filter (fun da => da.write == false) =
          [{ write := false, address := e.state.sp - 48#64, bytes := 8 },
           { write := false, address := e.state.sp - 40#64, bytes := 8 }] ∧
        (e.mkEvent i12 s12).accesses.filter (fun da => da.write == false) = [] := by
      rw [hMkEv]
      have hs9_sp' : s9.readReg64 .sp = e.state.sp - 48#64 := hs9_sp
      have hfc2_sp' : fc2.readReg64 .sp = e.state.sp - 48#64 := hfc2_sp
      simp [mkEvent, dataAccesses, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
        evalAddrMode, Arm64.MemWidth.bytes, hs9_sp', hfc2_sp', bv_sub48_add_16, bv_sub48_add_8]
    rw [hacc_r.1, hacc_r.2.1, hacc_r.2.2.1, hacc_r.2.2.2.1, hacc_r.2.2.2.2.1,
      hacc_r.2.2.2.2.2.1, hacc_r.2.2.2.2.2.2.1, hacc_r.2.2.2.2.2.2.2.1,
      hacc_r.2.2.2.2.2.2.2.2.1, hacc_r.2.2.2.2.2.2.2.2.2.1,
      hacc_r.2.2.2.2.2.2.2.2.2.2.1, hacc_r.2.2.2.2.2.2.2.2.2.2.2.1,
      hacc_r.2.2.2.2.2.2.2.2.2.2.2.2, hReadsC1, hReadsC2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_append, hs5_sp, hs5_x0, hs11_x0, hs11_x1]
    have hs1 := (hin_stk (e.state.sp - 64#64) (hstackIn8 64 (by omega) (by omega))).2
    have hs2 : (DataAccess.addresses ⟨false, e.state.sp - 48#64 - 8#64, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (image e p)) = [] := by
      have ha : e.state.sp - 48#64 - 8#64 = e.state.sp - 56#64 := bv_sub48_sub8 e.state.sp
      rw [ha]; exact (hin_stk (e.state.sp - 56#64) (hstackIn8 56 (by omega) (by omega))).2
    have hs3 := (hin_stk (e.state.sp - 32#64) (hstackIn8 32 (by omega) (by omega))).2
    have hs4 := (hin_stk tmp1Addr (hstackIn8 24 (by omega) (by omega))).2
    have hs5 := (hin_stk tmp2Addr (hstackIn8 16 (by omega) (by omega))).2
    have hs6 := (hin_stk (e.state.sp - 48#64) (hstackIn8 48 (by omega) (by omega))).2
    have hs7 := (hin_stk (e.state.sp - 40#64) (hstackIn8 40 (by omega) (by omega))).2
    have ha1 : e.state.sp - 48#64 - 16#64 = e.state.sp - 64#64 := bv_sub48_sub16 e.state.sp
    rw [ha1, hs1, hs2, hs3, hs4, hs5, hs6, hs7]; simp
  have hwrites_eq : dataBytes e true evs =
      DataAccess.addresses ⟨true, BitVec.ofNat 64 a.out, 8⟩ := by
    unfold dataBytes; dsimp only [evs]
    simp only [List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hacc_w :
        (e.mkEvent i0 e.state).accesses.filter (fun da => da.write == true) =
          [{ write := true, address := e.state.sp - 48#64, bytes := 8 },
           { write := true, address := e.state.sp - 40#64, bytes := 8 }] ∧
        (e.mkEvent i1 s1).accesses.filter (fun da => da.write == true) = [] ∧
        (e.mkEvent i2 s2).accesses.filter (fun da => da.write == true) =
          [{ write := true, address := e.state.sp - 32#64, bytes := 8 }] ∧
        (e.mkEvent i3 s3).accesses.filter (fun da => da.write == true) = [] ∧
        (e.mkEvent i4 s4).accesses.filter (fun da => da.write == true) = [] ∧
        (e.mkEvent i5 fc1).accesses.filter (fun da => da.write == true) = [] ∧
        (e.mkEvent i6 s6).accesses.filter (fun da => da.write == true) =
          [{ write := true, address := tmp2Addr, bytes := 8 }] ∧
        (e.mkEvent i7 s7).accesses.filter (fun da => da.write == true) = [] ∧
        (e.mkEvent i8 s8).accesses.filter (fun da => da.write == true) = [] ∧
        (e.mkEvent i9 s9).accesses.filter (fun da => da.write == true) = [] ∧
        (e.mkEvent i10 s10).accesses.filter (fun da => da.write == true) = [] ∧
        (e.mkEvent i11 fc2).accesses.filter (fun da => da.write == true) = [] ∧
        (e.mkEvent i12 s12).accesses.filter (fun da => da.write == true) = [] := by
      rw [hMkEv]
      have he_sp' : e.state.readReg64 .sp = e.state.sp := rfl
      have hs2_sp' : s2.readReg64 .sp = e.state.sp - 48#64 := hs2_sp
      have hs6_sp' : s6.readReg64 .sp = e.state.sp - 48#64 := hs6_sp
      simp [mkEvent, dataAccesses, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
        evalAddrMode, Arm64.MemWidth.bytes, he_sp', bv_add_u64_neg48_eq, bv_sub48_add_8,
        hs2_sp', bv_sub48_add_16, hs6_sp', tmp2Addr, bv_sub48_add_32]
    rw [hacc_w.1, hacc_w.2.1, hacc_w.2.2.1, hacc_w.2.2.2.1, hacc_w.2.2.2.2.1,
      hacc_w.2.2.2.2.2.1, hacc_w.2.2.2.2.2.2.1, hacc_w.2.2.2.2.2.2.2.1,
      hacc_w.2.2.2.2.2.2.2.2.1, hacc_w.2.2.2.2.2.2.2.2.2.1,
      hacc_w.2.2.2.2.2.2.2.2.2.2.1, hacc_w.2.2.2.2.2.2.2.2.2.2.2.1,
      hacc_w.2.2.2.2.2.2.2.2.2.2.2.2, hWritesC1, hWritesC2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_append, hs5_sp, hs5_x1, hs11_x2]
    have hw1 := (hin_stk (e.state.sp - 48#64) (hstackIn8 48 (by omega) (by omega))).1
    have hw2 := (hin_stk (e.state.sp - 40#64) (hstackIn8 40 (by omega) (by omega))).1
    have hw3 := (hin_stk (e.state.sp - 32#64) (hstackIn8 32 (by omega) (by omega))).1
    have hw4 := (hin_stk (e.state.sp - 64#64) (hstackIn8 64 (by omega) (by omega))).1
    have hw5 := (hin_stk (e.state.sp - 56#64) (hstackIn8 56 (by omega) (by omega))).1
    have hw6 := (hin_stk tmp1Addr (hstackIn8 24 (by omega) (by omega))).1
    have hw7 := (hin_stk tmp2Addr (hstackIn8 16 (by omega) (by omega))).1
    have ha1 : e.state.sp - 48#64 - 16#64 = e.state.sp - 64#64 := bv_sub48_sub16 e.state.sp
    have ha2 : e.state.sp - 48#64 - 8#64 = e.state.sp - 56#64 := bv_sub48_sub8 e.state.sp
    rw [ha1, ha2, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
    simp only [List.filter_nil, List.nil_append, List.append_nil]
    rw [List.filter_eq_self]; intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hwithin_out : Within a.out 8 (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) := by
      unfold Within; unfold Fits at ho_fit
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]; omega
    have hns : ¬Contract.stack e (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) :=
      fun hst => (hadm.stackApart _ hst).2.2 hwithin_out
    have hni : ¬image e (BitVec.ofNat 64 a.out + BitVec.ofNat 64 j) :=
      fun him => hadm.dataApart _ hwithin_out him
    simp [hns, hni]
  have hG : Spec.Guarantees spec .arm64 stepBound (machine.stack e) m a (project e s13 evs) := by
    refine {
      result := ⟨hs13_x0, by simpa [project, hs13_mem] using hfc2_res⟩
      writes := fun p hp => by
        change p ∈ dataBytes e true evs at hp; rw [hwrites_eq] at hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        left; dsimp only [spec, writable]; unfold Within; unfold Fits at ho_fit
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]; omega
      reads := fun p hp => by
        change p ∈ dataBytes e false evs at hp; rw [hreads_eq] at hp
        simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
        left; dsimp only [spec, readable]; unfold Within; unfold Fits at hs_fit
        have h48 : 56 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.state < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 48 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.state + 48 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]; omega
      unchanged := fun q hnw _ hns => by
        change s13.mem.read8 q = m q
        rw [hs13_mem, hfc2_mem_outside q hnw, hs11_mem, hs7_mem_eq]
        have hnot_tmp2 : ∀ k < 8, q ≠ tmp2Addr + BitVec.ofNat 64 k := fun k hk heq =>
          hns (heq ▸ hstackIn8 16 (by omega) (by omega) k hk)
        rw [read8_write64_ne_of_forall _ _ _ _ hnot_tmp2]
        have hnot_tmp1 : ¬Within tmp1Addr.toNat 8 q := fun hw => by
          apply hns; change Contract.stack e q; unfold Within at hw; unfold Contract.stack; rw [hsb]
          have : tmp1Addr.toNat = e.state.sp.toNat - 24 := sp_sub24_toNat e.state.sp hsp64; omega
        have hnot_ec1 : ¬Contract.stack eC1 q := fun hst => by
          apply hns; change Contract.stack e q; unfold Contract.stack at hst ⊢; dsimp only [eC1] at hst
          rw [hs5_sp, sp_sub48_toNat e.state.sp hsp64] at hst; rw [hsb]; omega
        have hfc1_out : (fc1 : Arm64.State).mem.read8 q = s5.mem.read8 q := hfc1_mem_outside q hnot_tmp1 hnot_ec1
        rw [hfc1_out]
        exact hs5_mem_outside q hns
      rollback := fun hnz => absurd hs13_x0 hnz
      noFailedEffects := fun hnz => absurd hs13_x0 hnz
      calls := fun c hc => by
        change c ∈ calls e evs at hc; rw [hcalls] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> decide
      stack := by simpa [project, spec, stackBytes] using hstk
      steps := by simpa [project, stepBound] using Nat.le_of_eq hlen
      effects := rfl }
  exact ⟨s13, evs, hwAll, hG, hs13_saved, hs13_run, hreads_eq, hwrites_eq, hcalls, hlen⟩

/-! ### Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨f, evs, hw, hG, hRet, _, _, _, _, _⟩ := eval_fn e m a ent adm
  refine ⟨⟨f, project e f evs, evs, hw, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hrun'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw' hw
  rw [hrun']
  exact ⟨hG, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ hsp _ hEx₁ hEx₂
  change Lantern.Proofs.ARM64.Contract.Env at e₁ e₂
  obtain ⟨f₁', evs₁, hw₁, _, _, _, hreads₁, hwrites₁, hcalls₁, hsteps₁⟩ :=
    eval_fn e₁ m₁ a ent₁ adm₁
  obtain ⟨f₂', evs₂, hw₂, _, _, _, hreads₂, hwrites₂, hcalls₂, hsteps₂⟩ :=
    eval_fn e₂ m₂ a ent₂ adm₂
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
    funext p
    rw [hstk_eq p, himg_eq p]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change (project e₁ f₁ evs₁').reads = (project e₂ f₂ evs₂').reads
    rw [hreads₁, hreads₂, hfilt]
  · change (project e₁ f₁ evs₁').writes = (project e₂ f₂ evs₂').writes
    rw [hwrites₁, hwrites₂]
  · change (project e₁ f₁ evs₁').calls = (project e₂ f₂ evs₂').calls
    rw [hcalls₁, hcalls₂]
  · change (project e₁ f₁ evs₁').steps = (project e₂ f₂ evs₂').steps
    rw [hsteps₁, hsteps₂]

/-! ### Non-Vacuity Witness -/

private def wBase : BitVec 64 := 0x1000#64
private def wC1Base : BitVec 64 := 0x2000#64
private def wC2Base : BitVec 64 := 0x3000#64
private def wC3Base : BitVec 64 := 0x4000#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := { preset := .minimal, state := 0x100000, out := 0x200000 }

private def wProg : Arm64.Program :=
  Arm64.Program.ofWords wBase (linkedWords wBase wC1Base wC2Base)

private def wC1Prog : Arm64.Program :=
  Arm64.Program.ofWords wC1Base (c1LinkedArr wC1Base wC3Base).toList

private def wC2Prog : Arm64.Program :=
  Arm64.Program.ofWords wC2Base c2Words.toList

private def wC3Prog : Arm64.Program :=
  Arm64.Program.ofWords wC3Base (c3Words .minimal).toList

private def wCalleeName (addr : BitVec 64) : String :=
  if addr == wC1Base then "lantern_get_current_epoch"
  else if addr == wC2Base then "lantern_saturating_sub"
  else if addr == wC3Base then "lantern_compute_epoch_at_slot"
  else ""

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) p then some (some Perm.rw, 0#8)
      else if Within wArgs.out 8 p then some (some Perm.rw, 0#8)
      else if Within (wSp.toNat - 64) 64 p then some (some Perm.rw, 0#8)
      else if Within wC1Base.toNat 24 p then (mkCodeMem wC1Base wC1Prog).cells p
      else if Within wC2Base.toNat 28 p then (mkCodeMem wC2Base wC2Prog).cells p
      else if Within wC3Base.toNat 20 p then (mkCodeMem wC3Base wC3Prog).cells p
      else (mkCodeMem wBase wProg).cells p }

private def wState : Arm64.State :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (BitVec.ofNat 64 wArgs.state)
  let s2 := s1.writeReg64 (argReg 1) (BitVec.ofNat 64 wArgs.out)
  let s3 := s2.writeReg64 (argReg 30) 0x5000#64
  let s4 := s3.writeReg64 .sp wSp
  { s4 with pc := wBase, mem := wMem, status := .Running }

private def wEnv : Contract.Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 52
    calleeName := wCalleeName
    mkEvent := mkEvent
    stackBytes := 64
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
  change (Arm64.Program.ofWords wBase (linkedArr wBase wC1Base wC2Base).toList).CodeLoaded wMem
  refine wLoaded_helper wBase (linkedArr wBase wC1Base wC2Base) 52 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wBase + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i
    bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wBase + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wBase + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 64) 64 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wC1Base.toNat 24 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x2000 from rfl]; omega
  have hc5 : ¬Within wC2Base.toNat 28 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC2Base.toNat = 0x3000 from rfl]; omega
  have hc6 : ¬Within wC3Base.toNat 20 (wBase + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC3Base.toNat = 0x4000 from rfl]; omega
  change wMem.cells (wBase + BitVec.ofNat 64 i) = (mkCodeMem wBase wProg).cells (wBase + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4, hc5, hc6]

private theorem wC1Prog_loaded : wC1Prog.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wC1Base (c1LinkedArr wC1Base wC3Base).toList).CodeLoaded wMem
  refine wLoaded_helper wC1Base (c1LinkedArr wC1Base wC3Base) 24 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wC1Base + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
    change (0x2000#64 + BitVec.ofNat 64 i).toNat = 0x2000 + i
    bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 64) 64 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : Within wC1Base.toNat 24 (wC1Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x2000 from rfl]; omega
  change wMem.cells (wC1Base + BitVec.ofNat 64 i) = (mkCodeMem wC1Base wC1Prog).cells (wC1Base + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4]

private theorem wC2Prog_loaded : wC2Prog.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wC2Base c2Words.toList).CodeLoaded wMem
  refine wLoaded_helper wC2Base c2Words 28 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wC2Base + BitVec.ofNat 64 i).toNat = 0x3000 + i := by
    change (0x3000#64 + BitVec.ofNat 64 i).toNat = 0x3000 + i
    bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 64) 64 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wC1Base.toNat 24 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x2000 from rfl]; omega
  have hc5 : Within wC2Base.toNat 28 (wC2Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC2Base.toNat = 0x3000 from rfl]; omega
  change wMem.cells (wC2Base + BitVec.ofNat 64 i) = (mkCodeMem wC2Base wC2Prog).cells (wC2Base + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4, hc5]

private theorem wC3Prog_loaded : wC3Prog.CodeLoaded wMem := by
  change (Arm64.Program.ofWords wC3Base (c3Words .minimal).toList).CodeLoaded wMem
  refine wLoaded_helper wC3Base (c3Words .minimal) 20 (by decide) (by decide) (by decide) ?_
  intro i hi
  have haddr : (wC3Base + BitVec.ofNat 64 i).toNat = 0x4000 + i := by
    change (0x4000#64 + BitVec.ofNat 64 i).toNat = 0x4000 + i
    bv_omega
  have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 64) 64 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wC1Base.toNat 24 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x2000 from rfl]; omega
  have hc5 : ¬Within wC2Base.toNat 28 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC2Base.toNat = 0x3000 from rfl]; omega
  have hc6 : Within wC3Base.toNat 20 (wC3Base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC3Base.toNat = 0x4000 from rfl]; omega
  change wMem.cells (wC3Base + BitVec.ofNat 64 i) = (mkCodeMem wC3Base wC3Prog).cells (wC3Base + BitVec.ofNat 64 i)
  simp [wMem, hc1, hc2, hc3, hc4, hc5, hc6]

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wC1Base, wC2Base, wC3Base, rfl,
    ?_, ?_, ?_, by decide, by decide, by decide,
    wC1Prog_loaded, wC2Prog_loaded, wC3Prog_loaded, ?_, ?_, ?_⟩
  · unfold CallReach callImm; decide
  · unfold CallReach callImm; decide
  · unfold c1CallReach CallReach callImm; decide
  · intro addr hw hst; unfold Within at hw; unfold Contract.stack at hst
    change 0x2000 ≤ addr.toNat ∧ addr.toNat < 0x2000 + 24 at hw
    change 0x400000 - 64 ≤ addr.toNat ∧ addr.toNat < 0x400000 at hst; omega
  · intro addr hw hst; unfold Within at hw; unfold Contract.stack at hst
    change 0x3000 ≤ addr.toNat ∧ addr.toNat < 0x3000 + 28 at hw
    change 0x400000 - 64 ≤ addr.toNat ∧ addr.toNat < 0x400000 at hst; omega
  · intro addr hw hst; unfold Within at hw; unfold Contract.stack at hst
    change 0x4000 ≤ addr.toNat ∧ addr.toNat < 0x4000 + 20 at hw
    change 0x400000 - 64 ≤ addr.toNat ∧ addr.toNat < 0x400000 at hst; omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ⟨⟨⟨.minimal, wCalleePreset⟩, ?_⟩, wCalleePreset⟩⟩
  · show entry wMem.read8 wArgs
    unfold entry Fits Apart GetCurrentEpoch.beaconStateMinBytes wArgs
    decide
  · refine {
      loaded := wProg_loaded
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by simp [argsList]
      argRegs := fun i hi => by
        simp only [argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide +revert
      argFit := fun x hx => by
        simp only [argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hst => by
        unfold Contract.stack at hst; change 0x400000 - 64 ≤ p.toNat ∧ p.toNat < 0x400000 at hst
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 52); omega
        · intro hr
          change Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes wArgs.preset) p at hr
          unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes at hr; dsimp only at hr; omega
        · unfold spec writable Within; change ¬(0x200000 ≤ p.toNat ∧ p.toNat < 0x200000 + 8); omega
      dataApart := fun p hw him => by
        unfold spec writable Within at hw; change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200000 + 8 at hw
        unfold image Within at him; change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 52 at him; omega
      stackPerm := fun p hst => by
        unfold Contract.stack at hst; change 0x400000 - 64 ≤ p.toNat ∧ p.toNat < 0x400000 at hst
        have hc1 : ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes .minimal) p := by
          unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; omega
        have hc2 : ¬Within wArgs.out 8 p := by unfold Within wArgs; dsimp only; omega
        have hst' : Within (wSp.toNat - 64) 64 p := by
          unfold Within; change 0x400000 - 64 ≤ p.toNat ∧ p.toNat < 0x400000; exact hst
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

end Lantern.Proofs.ARM64.lantern_get_previous_epoch

namespace Lantern.ARM64.lantern_get_previous_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetPreviousEpoch.Args :=
  Lantern.Proofs.ARM64.lantern_get_previous_epoch.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetPreviousEpoch.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_previous_epoch.stepBound

theorem equal : Lantern.Reference.GetPreviousEpoch.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_previous_epoch.equal

theorem publicTrace : Lantern.Reference.GetPreviousEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_previous_epoch.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetPreviousEpoch.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_previous_epoch.nonVacuity

end Lantern.ARM64.lantern_get_previous_epoch
